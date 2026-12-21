"""m6 with half-state merges (sub100): 105 -> 97 states. By Claude under Alon Yuval's direction.

A merged state A|B runs A's row on 0 and B's row on 1, where A provably reads only 0 and B only 1
(arguments in notes/sub100.md; empirically checked by reads6.py). The beep state is not merged.
"""
from dsl import TM
import m6

PAIRS = [('Ef', 'Cur'), ('Zv', 'Xf'), ('PlDw', 'Nf'), ('PlRf', 'D1'), ('WL', 'W1'),
         ('RbA', 'Q1v'), ('RnB1', 'RnB2'), ('K3f', 'K1v')]
rep = {}
for a, b in PAIRS:
    rep[a] = rep[b] = a + '|' + b

def R_(q):
    return rep.get(q, q)

mm = TM()
done = set()
for q, tr in m6.m.M.items():
    nq = R_(q)
    if nq in done:
        continue
    done.add(nq)
    if q in rep:
        a, b = nq.split('|')
        rows = (m6.m.M[a][0], m6.m.M[b][1])
    else:
        rows = (tr[0], tr[1])
    rows = tuple(None if t is None else (t[0], t[1], R_(t[2])) for t in rows)
    mm.st(nq, rows[0], rows[1])

START = R_(m6.START)

def orig(q, s):
    """Original m6 state that a merged state is acting as when reading s."""
    if '|' in q:
        return q.split('|')[s]
    return q

if __name__ == '__main__':
    bad, unr = mm.check(START)
    print('states', len(mm.M), 'bad', bad, 'unreachable', unr)
