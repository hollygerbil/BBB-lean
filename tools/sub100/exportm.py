"""Export merged_<MACH>.pkl in bbchallenge standard text format + independent re-simulation of the
string. By Claude under Alon Yuval's direction.  Usage: MACH=m9 python exportm.py
Output: bbb<N>.txt, bbb<N>.names (local)."""
import os, pickle, importlib
def name(i):
    s = ''; i += 1
    while i:
        i, r = divmod(i - 1, 26); s = chr(65 + r) + s
    return s

def parse(t):
    tab = {}
    for i, r in enumerate(t.strip().split('_')):
        k = 0; out = []
        for s in (0, 1):
            w = int(r[k]); d = 1 if r[k + 1] == 'R' else -1; k += 2
            j = k
            while j < len(r) and r[j].isalpha():
                j += 1
            out.append((w, d, r[k:j])); k = j
        tab[name(i)] = out
    return tab


if __name__ == '__main__':
    MACH = os.environ.get('MACH', 'm9')
    MOD = importlib.import_module(MACH)
    M = MOD.merge()[1] if hasattr(MOD, "merge") else pickle.load(open('merged_%s.pkl' % MACH, 'rb'))
    def find(o):
        return [q for q in M if o in q.split('|')][0]
    START, BEEP = find(MOD.START), find(MOD.BEEP)
    order = [START] + [q for q in M if q != START]

    idx = {q: i for i, q in enumerate(order)}
    parts = []
    for q in order:
        cell = ''
        for s in (0, 1):
            t = M[q][s]
            cell += '%d%s%s' % (t[0], 'R' if t[1] == 1 else 'L', name(idx[t[2]]))
        parts.append(cell)
    N = len(order)
    open('bbb%d.txt' % N, 'w').write('_'.join(parts) + '\n')
    open('bbb%d.names' % N, 'w').write('\n'.join('%s %s' % (name(i), q) for i, q in enumerate(order)) + '\n')
    beep = name(idx[BEEP])
    print('states', N, 'start A =', START, ' beep state', beep, '=', BEEP)

    tab = parse(open('bbb%d.txt' % N).read())
    assert len(tab) == N and all(t[2] in tab for v in tab.values() for t in v)
    tape = {}; h = 0; q = 'A'; beeps = []
    for step in range(400000):
        if q == beep:
            beeps.append(step)
        w, d, nq = tab[q][tape.get(h, 0)]
        tape[h] = w; h += d; q = nq
    print('beep-state visits (first 400k steps):', len(beeps), beeps[:12], '...')

