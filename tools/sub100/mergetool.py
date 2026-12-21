"""Measure read sets of a machine module, merge compatible states greedily, test the result.
By Claude under Alon Yuval's direction.  Usage: MACH=m7 python mergetool.py
Two states merge if, on every symbol both read, their rows agree (targets modulo merges).
The beep state is never merged. Output: <MACH>m.py-style table in merged_<MACH>.txt + test run."""
import os, sys, itertools, pickle, importlib
MACH = os.environ.get('MACH', 'm7')
import harness7 as H
from dsl import TM

MOD = importlib.import_module(MACH)
m = MOD.m
CASES = [(1, (), (), 3), (1, (), (), 9), (1, (0,), (), 12), (1, (0, 1), (1, 0, 1), 40),
         (0, (), (), 6), (0, (), (), 25), (0, (), (), 60), (0, (0,), (1, 1), 30),
         (0, (1,), (), 200), (1, (1, 0, 0), (1, 0), 150)]

def measure():
    cache = 'reads_%s.pkl' % MACH
    if os.path.exists(cache):
        return pickle.load(open(cache, 'rb'))
    seen = {q: set() for q in m.M}
    orig = dict(m.M)
    class Spy(dict):
        def __getitem__(self, q):
            tr = orig[q]
            class T:
                def __getitem__(_, s):
                    seen[q].add(s); return tr[s]
            return T()
    H.m.M = Spy(orig)
    H.full(40)
    for c in CASES:
        H.custom(*c)
    H.m.M = orig
    pickle.dump(seen, open(cache, 'wb'))
    return seen

def merge_all(seen, protect, rng=None):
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
        if members[a] & protect or members[b] & protect:
            return False
        return all(canon(row[a][s]) == canon(row[b][s]) for s in reads[a] & reads[b])
    log = []
    while True:
        reps = [q for q in M if find(q) == q]
        cands = sorted((len(reads[a] & reads[b]) == 0, a, b)
                       for a, b in itertools.combinations(reps, 2) if compatible(a, b))
        if not cands:
            break
        _, a, b = cands[0] if rng is None else rng.choice(cands)
        log.append((sorted(members[a]), sorted(members[b])))
        cls[b] = a; members[a] |= members.pop(b)
        for s in reads[b]:
            row[a].setdefault(s, row[b][s])
        reads[a] |= reads.pop(b); row.pop(b)
    return cls, find, members, row, log

def merge_part(seen, fname):
    # partition given by an exact merge (exactmerge.py merged.txt: first token = class 'A|B|C');
    # states not listed stay alone. Checks rows on common reads modulo the partition.
    M = m.M
    cls = {q: q for q in M}
    for line in open(fname):
        w = line.split()
        if not w:
            continue
        qs = [q for q in w[0].split('|') if q in M]
        for q in qs[1:]:
            cls[q] = qs[0]
    for q in M:   # states with no reads (unreachable) join the start state's class
        if not seen[q] and cls[q] == q and not any(cls[o] == q for o in M if o != q):
            cls[q] = cls[MOD.START]
    def find(q):
        return cls[q]
    members = {}
    for q in M:
        members.setdefault(find(q), set()).add(q)
    row, log = {}, []
    for r, ms in members.items():
        row[r] = {}
        for q in sorted(ms):
            for t in seen[q]:
                x = M[q][t]
                c = (x[0], x[1], find(x[2]))
                if t in row[r] and row[r][t] != c:
                    raise SystemExit('partition conflict in class %s on %d' % (sorted(ms), t))
                row[r].setdefault(t, c)
        if len(ms) > 1:
            log.append(sorted(ms))
    for r in row:
        for t in row[r]:
            w, d, x = row[r][t]
            row[r][t] = (w, d, x)
    if MOD.BEEP in members and len(members[find(MOD.BEEP)]) > 1:
        raise SystemExit('beep state merged')
    return cls, find, members, row, log

seen = measure()
if os.environ.get('PART'):
    cls, find, members, row, log = merge_part(seen, os.environ['PART'])
else:
    cls, find, members, row, log = merge_all(seen, {MOD.BEEP})
TRIALS = int(os.environ.get('TRIALS', '0'))
if TRIALS and not os.environ.get('PART'):
    import random
    best = len([q for q in m.M if find(q) == q])
    for i in range(TRIALS):
        r = merge_all(seen, {MOD.BEEP}, random.Random(i))
        n = len([q for q in m.M if r[1](q) == q])
        if n < best:
            best = n; cls, find, members, row, log = r
            print('trial', i, '->', n)
reps = [q for q in m.M if find(q) == q]
print(MACH, 'raw', len(m.M), '-> merged', len(reps))
for l in log:
    print('  merge', l)

# build merged machine; unused rows copy the other row (never executed)
mm = TM()
name = {q: '|'.join(sorted(members[find(q)])) for q in m.M}
for r in reps:
    rows = []
    for s in (0, 1):
        t = row[r].get(s) or row[r].get(1 - s) or m.M[r][s] or m.M[r][1 - s]
        rows.append((t[0], t[1], name[t[2]]))
    mm.st(name[r], rows[0], rows[1])
print('check', mm.check(name[MOD.START]))

def orig(q, s):
    for o in q.split('|'):
        if s in seen[o]:
            return o
    return q.split('|')[0]

class MergedMod:
    pass
pickle.dump({q: mm.M[q] for q in mm.M}, open('merged_%s.pkl' % MACH, 'wb'))
eq = [q for q in mm.M if len([o for o in q.split('|') if seen[o] & {0, 1} == {0, 1}]) > 1 or
      any(len([o for o in q.split('|') if s in seen[o]]) > 1 for s in (0, 1))]
if eq:
    print('equal-row merges', eq, '-> the name-based harness cannot test this; run lockstep.py')
    sys.exit(0)
H.m = mm; H.START = name[MOD.START]; H.START_HEAD = getattr(MOD, 'START_HEAD', 0); H.BEEPQ = name[MOD.BEEP]; H.ORIG = orig
ok = H.full(40)
ok = all([H.custom(*c) for c in CASES]) and ok
print('MERGED', MACH, len(mm.M), 'states:', 'ALL OK' if ok else 'FAIL')
pickle.dump({q: mm.M[q] for q in mm.M}, open('merged_%s.pkl' % MACH, 'wb'))
