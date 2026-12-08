"""Lockstep check: the merged machine (merged_<MACH>.pkl) is step-equivalent to the raw machine
<MACH>.py (state class, write, move at every step) on the full run, the custom cases and random
query-start states. The raw machine itself is checked against ref6 by harness7. Needed for
equal-row merges, where the harness cannot tell the members apart by the read symbol.
By Claude under Alon Yuval's direction.  Usage: MACH=m10 python lockstep.py [nrandom] [seed]"""
import os, sys, pickle, random, importlib
import harness7 as H
MACH = os.environ.get('MACH', 'm10')
MOD = importlib.import_module(MACH)
RAW = MOD.m.M
MM = pickle.load(open('merged_%s.pkl' % MACH, 'rb'))
cls = {o: q for q in MM for o in q.split('|')}
assert set(cls) == set(RAW), set(RAW) ^ set(cls)

def lock(tape, head, q, steps, label):
    t2 = dict(tape); h2 = head; q2 = cls[q]
    for i in range(steps):
        s = tape.get(head, 0)
        a = RAW[q][s]; b = MM[q2][s]
        if a is None:
            return i                         # raw machine undefined here: end of a custom test
        if cls[q] != q2 or (a[0], a[1], cls[a[2]]) != b:
            print('MISMATCH', label, 'step', i, q, q2, s, a, b); return -1
        tape[head] = a[0]; head += a[1]; q = a[2]
        t2[h2] = b[0]; h2 += b[1]; q2 = b[2]
    assert head == h2 and tape == t2
    return steps

ok = True
n = lock({}, getattr(MOD, 'START_HEAD', 0), MOD.START, 2_000_000, 'full')
ok &= n == 2_000_000
CASES = [(1, (), (), 3), (1, (), (), 9), (1, (0,), (), 12), (1, (0, 1), (1, 0, 1), 40),
         (0, (), (), 6), (0, (), (), 25), (0, (), (), 60), (0, (0,), (1, 1), 30),
         (0, (1,), (), 200), (1, (1, 0, 0), (1, 0), 150)]
NR = int(sys.argv[1]) if len(sys.argv) > 1 else 200
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 3)
for i in range(NR):
    CASES.append((random.randint(0, 1), tuple(random.randint(0, 1) for _ in range(random.randint(0, 4))),
                  tuple(random.randint(0, 1) for _ in range(random.randint(0, 9))), random.randint(0, 90)))
for c in CASES:
    tape, head = H.encode(*c)
    ok &= lock(tape, head, 'Xs', 300_000, c) >= 0
print('lockstep', MACH, len(MM), 'states vs raw', len(RAW), ':', 'ALL OK' if ok else 'FAIL',
      '(full 2e6 steps + %d query-start cases x 3e5 steps)' % len(CASES))
