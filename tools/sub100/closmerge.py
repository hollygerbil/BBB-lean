"""Closure-based randomized merging: merging a ~ b also merges every pair of targets it forces
(on symbols both classes read). Writes merged_<MACH>.pkl in mergetool's format if it beats the
given bound. By Claude under Alon Yuval's direction.  Usage: MACH=m11 python closmerge.py trials [bound]"""
import os, sys, pickle, importlib, itertools, random
MACH = os.environ.get('MACH', 'm11')
MOD = importlib.import_module(MACH)
M = MOD.m.M
seen = pickle.load(open('reads_%s.pkl' % MACH, 'rb'))
Q = list(M)

class Part:
    def __init__(self):
        self.par = {q: q for q in Q}
        self.rows = {q: {s: M[q][s] for s in seen[q]} for q in Q}
        self.mem = {q: {q} for q in Q}
    def f(self, x):
        while self.par[x] != x:
            x = self.par[x]
        return x
    def copy(self):
        p = Part.__new__(Part)
        p.par = dict(self.par); p.rows = {k: dict(v) for k, v in self.rows.items()}
        p.mem = {k: set(v) for k, v in self.mem.items()}
        return p
    def merge(self, a, b):
        """Merge with closure; returns False (and leaves self broken) if inconsistent."""
        todo = [(a, b)]
        while todo:
            x, y = todo.pop()
            x, y = self.f(x), self.f(y)
            if x == y: continue
            if MOD.BEEP in self.mem[x] | self.mem[y]: return False
            rx, ry = self.rows[x], self.rows[y]
            for s in set(rx) & set(ry):
                if rx[s][:2] != ry[s][:2]: return False
                todo.append((rx[s][2], ry[s][2]))
            self.par[y] = x
            for s, t in ry.items():
                rx.setdefault(s, t)
            self.mem[x] |= self.mem.pop(y); self.rows.pop(y)
        return True
    def n(self):
        return len(self.mem)

def trial(rng):
    p = Part()
    pairs = list(itertools.combinations(Q, 2))
    rng.shuffle(pairs)
    changed = True
    while changed:
        changed = False
        for a, b in pairs:
            if p.f(a) == p.f(b): continue
            q = p.copy()
            if q.merge(a, b):
                p = q; changed = True
    return p

T = int(sys.argv[1]) if len(sys.argv) > 1 else 50
bound = int(sys.argv[2]) if len(sys.argv) > 2 else 999
best = None
for i in range(T):
    p = trial(random.Random(1000 + i))
    if best is None or p.n() < best.n():
        best = p; print('trial', i, '->', p.n(), flush=True)
print('best', best.n())
if best.n() < bound:
    from dsl import TM
    name = {q: '|'.join(sorted(best.mem[best.f(q)])) for q in Q}
    out = {}
    for r in best.mem:
        rows = []
        for s in (0, 1):
            t = best.rows[r].get(s) or best.rows[r].get(1 - s) or M[r][s] or M[r][1 - s]
            rows.append((t[0], t[1], name[t[2]]))
        out[name[r]] = {0: rows[0], 1: rows[1]}
    pickle.dump(out, open('merged_%s.pkl' % MACH, 'wb'))
    print('wrote merged_%s.pkl' % MACH, sorted(k for k in out if '|' in k))
