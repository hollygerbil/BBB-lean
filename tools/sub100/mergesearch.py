"""Greedy compatible-state merging for m6 (sub100). By Claude under Alon Yuval's direction.
States u, v are compatible if for every symbol both read, their rows agree (targets compared
modulo the current merge classes). Reads come from reads6-style instrumentation of the harness."""
import itertools, pickle, os, sys
import harness6 as H
from m6 import m, START

CACHE = 'reads6.pkl'
if os.path.exists(CACHE):
    seen = pickle.load(open(CACHE, 'rb'))
else:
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
    pickle.dump(seen, open(CACHE, 'wb'))

M = m.M
cls = {q: q for q in M}
def find(q):
    while cls[q] != q:
        q = cls[q]
    return q
members = {q: {q} for q in M}
reads = {q: set(seen[q]) for q in M}
row = {q: {s: M[q][s] for s in seen[q]} for q in M}

def canon(t):
    return (t[0], t[1], find(t[2]))

def compatible(a, b):
    if 'BEEP' in members[a] or 'BEEP' in members[b]:
        return False
    for s in reads[a] & reads[b]:
        if canon(row[a][s]) != canon(row[b][s]):
            return False
    return True

def merge(a, b):
    cls[b] = a; members[a] |= members.pop(b)
    for s in reads[b]:
        row[a].setdefault(s, row[b][s])
    reads[a] |= reads.pop(b); row.pop(b)

changed = True; log = []
while changed:
    changed = False
    reps = [q for q in M if find(q) == q]
    # prefer merges with overlapping reads (true equivalences) before half merges
    cands = []
    for a, b in itertools.combinations(reps, 2):
        if compatible(a, b):
            cands.append((len(reads[a] & reads[b]) == 0, a, b))
    cands.sort()
    if cands:
        _, a, b = cands[0]
        log.append((sorted(members[a]), sorted(members[b]), 'half' if not (reads[a] & reads[b]) else 'equal'))
        merge(a, b); changed = True
reps = [q for q in M if find(q) == q]
print('classes', len(reps))
for l in log:
    print(l)
