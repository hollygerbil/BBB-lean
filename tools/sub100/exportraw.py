"""Export a raw (unmerged) design module as text for rawls: one line per state
`name w0 d0 t0 w1 d1 t1` (d = R/L, t = state name, '-' = undefined). START first, then the
state named by FIRST8 (default Dv, the query start) at index 8 so that test letters A and I map to
START and Dv. By Claude under Alon Yuval's direction.  Usage: MACH=m19 python exportraw.py out.txt"""
import os, sys, importlib
MOD = importlib.import_module(os.environ.get('MACH', 'm19'))
M = MOD.m.M
first8 = os.environ.get('FIRST8', 'Dv')
order = [MOD.START] + [q for q in M if q not in (MOD.START, first8)]
order.insert(8, first8)
with open(sys.argv[1], 'w') as f:
    for q in order:
        row = [q]
        for s in (0, 1):
            t = M[q][s]
            row += ['0', 'R', '-'] if t is None else [str(t[0]), 'R' if t[1] > 0 else 'L', t[2]]
        f.write(' '.join(row) + '\n')
print('exported', len(order), 'states; A =', order[0], ' I =', order[8], ' beep =', MOD.BEEP)
