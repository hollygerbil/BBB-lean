"""Which symbols does each state of m6 read? (empirical, over the harness runs). By Claude under Alon Yuval's direction."""
import harness6 as H
from m6 import m, START

seen = {q: set() for q in m.M}
orig = dict(m.M)

class Spy(dict):
    def __getitem__(self, q):
        tr = orig[q]
        class T:
            def __getitem__(_, s):
                seen[q].add(s); return tr[s]
        return T()

m.M = Spy(orig)
H.full(40)
for c in [(1, (), (), 3), (1, (), (), 9), (1, (0,), (), 12), (1, (0, 1), (1, 0, 1), 40),
          (0, (), (), 6), (0, (), (), 25), (0, (), (), 60), (0, (0,), (1, 1), 30),
          (0, (1,), (), 200), (1, (1, 0, 0), (1, 0), 150)]:
    H.custom(*c)
m.M = orig
only0 = sorted(q for q in m.M if seen[q] == {0})
only1 = sorted(q for q in m.M if seen[q] == {1})
never = sorted(q for q in m.M if not seen[q])
print('only0', len(only0), only0)
print('only1', len(only1), only1)
print('never', never)
