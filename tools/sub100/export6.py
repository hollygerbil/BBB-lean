"""Export m6m (97 states) in bbchallenge standard text format + independent re-simulation.
By Claude under Alon Yuval's direction. Output: bbb97.txt, bbb97.names (local, not in machine/)."""
import m6m

M = m6m.mm.M
order = [m6m.START] + [q for q in M if q != m6m.START]

def name(i):
    s = ''
    i += 1
    while i:
        i, r = divmod(i - 1, 26)
        s = chr(65 + r) + s
    return s

idx = {q: i for i, q in enumerate(order)}
parts = []; none_rows = []
for q in order:
    cell = ''
    for s in (0, 1):
        t = M[q][s]
        if t is None:                      # unreachable row: copy the other row (no halting)
            none_rows.append((q, s)); t = M[q][1 - s]
        cell += '%d%s%s' % (t[0], 'R' if t[1] == 1 else 'L', name(idx[t[2]]))
    parts.append(cell)
txt = '_'.join(parts)
open('bbb97.txt', 'w').write(txt + '\n')
open('bbb97.names', 'w').write('\n'.join('%s %s' % (name(i), q) for i, q in enumerate(order)) + '\n')
beep = name(idx['BEEP'])
print('states', len(order), 'beep state', beep, '(index %d)' % idx['BEEP'], 'filled rows', none_rows)

# independent simulation of the exported string: beep steps in the first rounds
def parse(t):
    rows = t.strip().split('_'); names = [name(i) for i in range(len(rows))]
    tab = {}
    for nm, r in zip(names, rows):
        k = 0; out = []
        for s in (0, 1):
            w = int(r[k]); d = 1 if r[k + 1] == 'R' else -1; k += 2
            j = k
            while j < len(r) and r[j].isalpha():
                j += 1
            out.append((w, d, r[k:j])); k = j
        tab[nm] = out
    return tab

tab = parse(open('bbb97.txt').read())
tape = {}; h = 0; q = 'A'; beeps = []
for step in range(400000):
    if q == beep:
        beeps.append(step)
    w, d, nq = tab[q][tape.get(h, 0)]
    tape[h] = w; h += d; q = nq
print('beep steps (first 400k steps):', len(beeps), beeps[:12], '...')
