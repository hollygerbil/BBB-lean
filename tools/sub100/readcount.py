"""Per (state, symbol) read counts of a raw machine module over the full run (rounds 0..nr) and
the custom cases; marks reads that happen only in round 0. By Claude under Alon Yuval's direction.
Usage: MACH=m8 python readcount.py"""
import os, importlib, collections
import harness7 as H
MACH = os.environ.get('MACH', 'm8')
MOD = importlib.import_module(MACH)
CASES = [(1, (), (), 3), (1, (), (), 9), (1, (0,), (), 12), (1, (0, 1), (1, 0, 1), 40),
         (0, (), (), 6), (0, (), (), 25), (0, (), (), 60), (0, (0,), (1, 1), 30),
         (0, (1,), (), 200), (1, (1, 0, 0), (1, 0), 150)]
cnt = collections.Counter(); r0 = collections.Counter(); rnd = [0]
orig = dict(MOD.m.M)
class Spy(dict):
    def __getitem__(self, q):
        tr = orig[q]
        class T:
            def __getitem__(_, s):
                cnt[(q, s)] += 1
                if rnd[0] == 0: r0[(q, s)] += 1
                if (q, s) == ('Ff4', 0): rnd[0] += 1
                return tr[s]
        return T()
H.m.M = Spy(orig)
H.full(40)
rnd[0] = 5
for c in CASES:
    H.custom(*c)
for q in sorted(orig):
    a, b = cnt[(q, 0)], cnt[(q, 1)]
    if a and b and min(a, b) < 2000:
        print('%-8s r0=%-8d r1=%-8d  (round0-only: %s)' % (q, a, b,
              [s for s in (0, 1) if cnt[(q, s)] and cnt[(q, s)] == r0[(q, s)]]))
