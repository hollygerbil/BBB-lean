"""Reference model v3 (sub100). Design by Claude under Alon Yuval's direction.

Round with gap g (pairs). State: K (pass counter bits), C (query counter bits), P (code bits u,
LSB left), acc (committed pairs, not yet merged). Per code:
  PLACE: needs 2 free pairs (RS + first data pair); if g - used < 2: BEEP, round ends.
  program = P from its first 1 (leftmost) onwards, then Z = 0.  u = 0 -> zero code: no run.
  run: BCT, data [1]; usage = 2 + #appends; exhausted -> rollback (frees everything);
       halts -> commit (usage added to acc, permanently consumed).
  DEC u (LSB left); no underflow -> next code.
  underflow (u was 0) -> QUERY END:
     DEC C (odometer K|C, LSB right, borrow leftwards). no C underflow -> MERGE.
     C underflow -> K borrow; K underflow -> round ends (no beep).
                    else RENAME: C := ones(len(P) + 1), P := [] ; then MERGE.
     MERGE: P := P + [z_old, s_old] + ones(acc)   (old Z = 0, old S = 1), acc := 0.
            Z and S move right: 2 more pairs permanently consumed.
Gap accounting: used = committed pairs + 2 per merge.
"""
from collections import deque


def run(prog, budget):
    """BCT run; returns usage, or None if it needs more than budget pairs."""
    D = deque([1]); used = 2
    if used > budget:
        return None
    while True:
        j = 0
        while j < len(prog):
            c = prog[j]; j += 1
            if c == 0:
                D.popleft()
                if not D:
                    return used
            else:
                x = prog[j]; j += 1
                if D[0] == 1:
                    if used == budget:
                        return None
                    D.append(x); used += 1


def dec(bits, lsb_left=True):
    """Binary decrement; returns (bits, underflow)."""
    b = bits[:] if lsb_left else bits[::-1]
    for i in range(len(b)):
        if b[i] == 0:
            b[i] = 1
        else:
            b[i] = 0
            return (b if lsb_left else b[::-1]), False
    return (b if lsb_left else b[::-1]), True


def round_(g, K0=(1, 1), P0=(), C0=(), ev=None, maxev=10**6):
    ev = [] if ev is None else ev
    K = list(K0); C = list(C0); P = list(P0); acc = 0; used = 0
    while True:
        # one code
        if g - used < 2:
            ev.append(('beep',)); return ev
        if 1 in P:
            prog = P[P.index(1):] + [0]
            r = run(prog, g - used)
            if r is None:
                ev.append(('rb',))
            else:
                acc += r; used += r; ev.append(('commit', r))
        else:
            ev.append(('zero',))
        P, under = dec(P)
        if not under:
            continue
        # query end
        C, cu = dec(C, lsb_left=False)
        if cu:
            K, ku = dec(K, lsb_left=False)
            if ku:
                ev.append(('end',)); return ev
            C = [1] * (len(P) + 1); P = []
            ev.append(('rename', len(C)))
        P = P + [0, 1] + [1] * acc; acc = 0; used += 2
        ev.append(('merge', len(P)))
        if len(ev) > maxev:
            ev.append(('cut',)); return ev


if __name__ == '__main__':
    for g in range(0, 40):
        e = round_(g)
        print(g, e[-1], [x for x in e if x[0] in ('rename', 'merge')][:8])
