"""Compare machine m7 (or a merged version) with reference ref6, event by event (sub100). By Claude under Alon Yuval's direction.

Events read off the machine's transitions; at every query start (state Xs at S.v) the tape is
decoded into (flag, C, P, fuel) and compared with the reference snapshot.
Usage: python harness6.py [rounds]       (full run from blank)
       python harness6.py custom         (custom query-start states: rename, quiet end)
"""
import sys
import importlib, os
MOD = importlib.import_module(os.environ.get('MACH', 'm7'))
m, START, BEEPQ = MOD.m, MOD.START, MOD.BEEP
START_HEAD = getattr(MOD, 'START_HEAD', 0)
PRE = getattr(MOD, 'PRE_ROUNDS', 0)   # machine rounds before round g = 0 (shortened round-0 layout)
import ref6

ORIG = lambda q, s: q      # merged machines: map (state, symbol) back to the m6 state

EV = {('PlRv', 0): 'beep', ('PlDv', 0): 'beep', ('Ea0', 0): 'rb', ('Ea1', 0): 'rb', ('Cf0', 1): 'merge',
      ('Cf0', 0): 'rename', ('Cf1', 0): 'end'}
if 'Gx' in m.M:                      # v23: the append-0 walk ends in Ga1v (on 0 = END: rollback)
    EV[('Ga1v', 0)] = 'rb'
if m.M['PlDv'][0][2] == 'Dn':       # v18: PlDv on 0 -> Dn -> PlRv (the beep event is PlRv on 0)
    del EV[('PlDv', 0)]


def pair(tape, k):
    return tape.get(2 * k - 1, 0), tape.get(2 * k, 0)


def decode(tape, head):
    """Query-start layout -> (flag, C, P, fuel). Raises on a malformed layout."""
    k0 = min(c for c in tape if tape[c] == 1 and c % 2 == 1) // 2 + 1    # first pair with f = 1 (C[0])
    assert all(tape.get(c, 0) == 0 for c in range(2 * k0 - 12, 2 * k0 - 3)), 'left of W not blank'
    f, w = pair(tape, k0 - 1)
    assert f == 0, 'W.f'
    k = k0; ones = []
    while pair(tape, k)[0] == 1:
        ones.append(pair(tape, k)[1]); k += 1
    zeros = []
    while pair(tape, k)[0] == 0:
        zeros.append(pair(tape, k)[1]); k += 1
    assert len(ones) >= 1 and len(zeros) >= 1 and zeros[-1] == 0, ('struct', ones, zeros)
    assert pair(tape, k) == (1, 1) and head == 2 * k, ('S', k, head)
    k += 1; fuel = 0
    while pair(tape, k) == (0, 1):
        fuel += 1; k += 1
    assert pair(tape, k) == (0, 0) and all(tape.get(c, 0) == 0 for c in range(2 * k - 1, 2 * k + 8))
    return (1 - w, tuple(ones[:-1]), tuple(zeros[:-1]), fuel)


def simulate(tape, head, q, maxsteps, maxrounds, skip0=False):
    """Run the machine; returns list of rounds, each a list of events."""
    rounds = [[]]; steps = 0; prevq = None; detour = 0
    beepvisits.clear(); beepvisits.append(0)
    M = m.M
    while steps < maxsteps:
        s = tape.get(head, 0)
        t = M[q][s]
        if t is None:
            raise RuntimeError('undefined %s on %d at %d' % (q, s, head))
        oq = ORIG(q, s)
        e = EV.get((oq, s))
        if (oq, s) == ('Dn', 0) and prevq == 'Dv':
            e = 'halt'
        # v22: the quiet end bounces Cf1 -> K2f -> Wc2f -> Cf1 over the C bits; only the first Cf1 on 0
        # (entered from the C decrement, not from Wc2f) is the end event
        if (oq, s) == ('Cf1', 0) and prevq == 'Wc2f':
            e = None
        # v21: F-walk phase 1 on a 00 pair detours Fv1 -> PlDf -> PlDv -> Dn -> PlRv -> Ff1;
        # the PlRv on 0 inside the detour is not a new fail event
        if (oq, s) == ('Fv1', 0):
            detour = 5
        if detour > 0:
            if (oq, s) == ('PlRv', 0):
                e = None
            detour -= 1
        prevq = oq
        if e:
            rounds[-1].append((e,))
        if (oq, s) == ('Ff4', 0):
            if len(rounds) == maxrounds:
                return rounds, steps
            rounds.append([]); beepvisits.append(0)
        w, d, nq = t
        tape[head] = w; head += d; q = nq; steps += 1
        if ORIG(q, s) == BEEPQ or q == BEEPQ:
            beepvisits[-1] += 1
        if q == 'Xs' and not (skip0 and len(rounds) <= 1 + PRE):
            rounds[-1].append(('qs',) + decode(tape, head))
    return rounds, steps


beepvisits = []


def check_beeps(rounds):
    """The beep state may only be visited in rounds that failed (ended with a beep event)."""
    for r, (evs, bv) in enumerate(zip(rounds, beepvisits)):
        failed = any(e[0] == 'beep' for e in evs)
        if bv and not failed:
            print('BEEP STATE VISITED IN QUIET ROUND', r, bv); return False
        if failed and not bv:
            print('FAILED ROUND WITHOUT BEEP-STATE VISIT', r); return False
    return True


def norm(evs):
    return [e if e[0] == 'qs' else (e[0],) for e in evs]


def compare(mrounds, refs, label):
    ok = True
    for r, (me, re_) in enumerate(zip(mrounds, refs)):
        if norm(me) != norm(re_):
            ok = False
            print(label, 'round', r, 'MISMATCH')
            for a, b in zip(norm(me), norm(re_)):
                print('   ', a, '|', b, '' if a == b else '  <<<')
            print('   lens', len(me), len(re_))
            break
    return ok


def full(nr):
    tape = {}
    rounds, steps = simulate(tape, START_HEAD, START, 10**9, nr + 1 + PRE, skip0=True)
    if not check_beeps(rounds):
        return False
    pre = rounds[:PRE]
    if any(r != [('beep',)] for r in pre):
        print('pre-rounds not a single beep:', pre); return False
    rounds = rounds[PRE:PRE + nr]
    refs = [ref6.round_(g, snap=True) for g in range(len(rounds))]
    refs[0] = [e for e in refs[0] if e[0] != 'qs']           # round 0: blank C0, not decoded
    rounds[0] = [e for e in rounds[0] if e[0] != 'qs']
    ok = compare(rounds, refs, 'full')
    print('full run: rounds', len(rounds), 'steps', steps, 'OK' if ok else 'FAIL')
    return ok


def encode(flag, C, P, fuel):
    pairs = [(0, 1 - flag)] + [(1, c) for c in C] + [(1, 1)] + [(0, p) for p in P] + [(0, 0), (1, 1)]
    pairs += [(0, 1)] * fuel
    tape = {}
    for k, (a, b) in enumerate(pairs):
        tape[2 * k - 1] = a; tape[2 * k] = b
    sk = 1 + len(C) + 1 + len(P) + 1
    return tape, 2 * sk


def custom(flag, C, P, fuel, nr=4, maxsteps=10**8):
    tape, head = encode(flag, C, P, fuel)
    rounds, steps = simulate(tape, head, 'Xs', maxsteps, nr)
    refs = [ref6.round_(fuel, state=(flag, C, P), snap=True)[1:]]   # machine starts in Xs
    g = len(C) + len(P) + fuel - 2
    for i in range(1, len(rounds)):
        refs.append(ref6.round_(g, snap=True)); g += 1
    ok = compare(rounds, refs, 'custom %s' % ((flag, C, P, fuel),)) and check_beeps(rounds)
    kinds = sorted({e[0] for r in rounds for e in r})
    print('custom', (flag, C, P, fuel), 'rounds', len(rounds), 'steps', steps, kinds, 'OK' if ok else 'FAIL')
    return ok


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'custom':
        cases = [(1, (), (), 3), (1, (), (), 9), (1, (0,), (), 12), (1, (0, 1), (1, 0, 1), 40),
                 (0, (), (), 6), (0, (), (), 25), (0, (), (), 60), (0, (0,), (1, 1), 30),
                 (1, (), (1, 1, 0, 1, 0, 1, 1), 300), (0, (1,), (), 200), (1, (1, 0, 0), (1, 0), 150)]
        res = [custom(*c) for c in cases]
        print('ALL OK' if all(res) else 'SOME FAILED')
    else:
        full(int(sys.argv[1]) if len(sys.argv) > 1 else 30)
