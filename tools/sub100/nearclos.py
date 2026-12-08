"""Pairs of states whose merge closure fails at exactly one (state, symbol) write/move mismatch
or one beep-state conflict: candidates for a small design change. By Claude under Alon Yuval's
direction.  Usage: MACH=m11 python nearclos.py"""
import os, pickle, importlib, itertools
MACH = os.environ.get('MACH', 'm11')
MOD = importlib.import_module(MACH)
M = MOD.m.M
seen = pickle.load(open('reads_%s.pkl' % MACH, 'rb'))

def closure(a, b):
    par = {}
    def f(x):
        while par.get(x, x) != x:
            x = par[x]
        return x
    rows = {}
    bad = []
    todo = [(a, b)]
    while todo:
        x, y = todo.pop()
        x, y = f(x), f(y)
        if x == y: continue
        rx = rows.get(x, {s: M[x][s] for s in seen[x]})
        ry = rows.get(y, {s: M[y][s] for s in seen[y]})
        for s in set(rx) & set(ry):
            if rx[s][:2] != ry[s][:2]:
                bad.append((x, y, s, rx[s][:2], ry[s][:2]))
                if len(bad) > 1: return None, bad
            else:
                todo.append((rx[s][2], ry[s][2]))
        par[y] = x
        rx = dict(rx); rx.update({s: t for s, t in ry.items() if s not in rx})
        rows[x] = rx
    cls = {}
    for q in par:
        cls.setdefault(f(q), {f(q)}).add(q)
    return list(cls.values()), bad

out = []
for a, b in itertools.combinations(M, 2):
    if seen[a] & seen[b] == set(): continue
    c, bad = closure(a, b)
    if c is not None and len(bad) == 1:
        gain = sum(len(x) - 1 for x in c)
        out.append((-gain, a, b, bad[0], [sorted(x) for x in c if len(x) > 1]))
out.sort()
for g, a, b, bad, c in out[:40]:
    print(-g, a, b, 'mismatch', bad, c)
