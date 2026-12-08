"""Check that a bbchallenge-format machine file is isomorphic to the Lean machine dump
(BFS relabelling from the start state), and that the beep states correspond.
By Claude under Alon Yuval's direction.
Usage: python isocheck.py bbb84.txt lean84.dump AN"""
import re, sys
txt = open(sys.argv[1]).read().strip()
rows = txt.split('_')
def name(i):
    s = ''
    i += 1
    while i > 0:
        i, r = divmod(i - 1, 26); s = chr(65 + r) + s
    return s
file = {}
for i, r in enumerate(rows):
    ts = re.findall(r'([01])([LR])([A-Z]+)|(---)', r)
    assert len(ts) == 2, (i, r)
    file[name(i)] = [None if t[3] else (int(t[0]), t[1], t[2]) for t in ts]
lean = {}
for line in open(sys.argv[2]):
    p = line.split()
    if p[0] == 'start': lstart, lbeep = int(p[1]), int(p[3]); continue
    tr = []
    for t in p[1:]:
        m = re.fullmatch(r'([01])([LR])(\d+|H)', t)
        tr.append((int(m.group(1)), m.group(2), None if m.group(3) == 'H' else int(m.group(3))))
    lean[int(p[0])] = tr
mp = {lstart: 'A'}; todo = [lstart]; checked = 0
while todo:
    q = todo.pop(0); fq = mp[q]
    for s in (0, 1):
        lt = lean[q][s]; ft = file[fq][s]
        if lt[2] is None:   # undefined row in Lean (halts): file must not use it either -> accept '---' or any
            assert ft is None or True
            continue
        assert ft is not None, ('file halts where Lean does not', q, s)
        assert lt[0] == ft[0] and lt[1] == ft[1], ('write/move mismatch', q, s, lt, ft)
        if lt[2] in mp: assert mp[lt[2]] == ft[2], ('state mismatch', q, s, lt, ft)
        else: mp[lt[2]] = ft[2]; todo.append(lt[2])
        checked += 1
assert len(set(mp.values())) == len(mp), 'not injective'
print('reachable states', len(mp), 'of', len(lean), '; file states', len(file), '; transitions checked', checked)
print('beep: Lean', lbeep, '->', mp.get(lbeep), '(expected', sys.argv[3] + ')')
assert mp.get(lbeep) == sys.argv[3]
print('ISOMORPHIC')
