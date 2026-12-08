"""List (state, symbol) reads of a raw machine that happen only in the first PRE+1 rounds of the
full run (blank-tape start-up) and never in later rounds or query-start tests. Such rows may be
changed if the start-up still works. By Claude under Alon Yuval's direction.  MACH=m10 python dirty.py"""
import os, random, importlib, collections
import harness7 as H
MACH = os.environ.get('MACH', 'm10')
MOD = importlib.import_module(MACH)
orig = dict(MOD.m.M)
early = set(); late = set(); rnd = [0]
class Spy(dict):
    def __getitem__(self, q):
        tr = orig[q]
        class T:
            def __getitem__(_, s):
                (early if rnd[0] <= H.PRE else late).add((q, s))
                if (q, s) == ('Ff4', 0): rnd[0] += 1
                return tr[s]
        return T()
H.m.M = Spy(orig)
H.full(30)
rnd[0] = 99
random.seed(9)
cases = [(1, (), (), 3), (0, (), (), 6), (1, (0, 1), (1, 0, 1), 40), (0, (1,), (), 200)]
for i in range(60):
    cases.append((random.randint(0, 1), tuple(random.randint(0, 1) for _ in range(random.randint(0, 4))),
                  tuple(random.randint(0, 1) for _ in range(random.randint(0, 9))), random.randint(0, 90)))
for c in cases:
    H.custom(*c, nr=2)
H.m.M = orig
print('dirty reads:', sorted(early - late))
print('never read:', sorted((q, s) for q in orig for s in (0, 1) if (q, s) not in early | late))
