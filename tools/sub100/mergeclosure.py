"""For a raw machine, list merges of two states that are possible once their required target
identifications (closure) are made, and whether the closure is consistent. Helps to find merge
chains the greedy/random merger misses. By Claude under Alon Yuval's direction.
Usage: MACH=m11 python mergeclosure.py"""
import os, pickle, importlib, itertools
MACH = os.environ.get('MACH', 'm11')
MOD = importlib.import_module(MACH)
M = MOD.m.M
seen = pickle.load(open('reads_%s.pkl' % MACH, 'rb'))

def closure(a, b):
    """Union-find closure of a ~ b; returns (classes, ok)."""
    par = {}
    def f(x):
        while par.get(x, x) != x:
            x = par[x]
        return x
    reads = {}
    todo = [(a, b)]
    while todo:
        x, y = todo.pop()
        x, y = f(x), f(y)
        if x == y: continue
        if MOD.BEEP in (x, y): return None
        rx = reads.get(x, {s: M[x][s] for s in seen[x]})
        ry = reads.get(y, {s: M[y][s] for s in seen[y]})
        for s in set(rx) & set(ry):
            if rx[s][:2] != ry[s][:2]:
                return None
            todo.append((rx[s][2], ry[s][2]))
        par[y] = x
        rx = dict(rx); rx.update({s: t for s, t in ry.items() if s not in rx})
        reads[x] = rx
    cls = {}
    for q in par:
        cls.setdefault(f(q), set()).add(q)
    for q in list(cls):
        cls[q].add(q)
    return [c for c in cls.values() if len(c) > 1]

both = [q for q in M if seen[q] == {0, 1}]
res = []
for a, b in itertools.combinations(both, 2):
    c = closure(a, b)
    if c:
        size = sum(len(x) - 1 for x in c)
        res.append((size, a, b, c))
res.sort(key=lambda r: (r[0], r[1]))
for size, a, b, c in res:
    print(size, a, b, [sorted(x) for x in c])
