"""70-state design. Share the borrow walk with the program scan and
the final cleanup walk with rollback. Start in the rollback routine.
"""
from copy import deepcopy
from m26 import merge_rows
from m26 import m, BEEP, R, L

m = deepcopy(m)
M = m.M
START = 'RbF1'
START_HEAD = 0

for state in ('Wv', 'Wlf', 'Cf1', 'Fv4'):
    del M[state]

# The extra blank pair to the left supplies a new flag on rename.
M['Cv'][0] = (1, L, 'Q1f')
M['Q1v'][0] = (1, R, 'RnWf')

# Reuse the rollback scan to convert the counter into fuel.
M['Kq'][1] = (0, L, 'RbV')
M['Ga1'][0] = (1, R, 'Ea1')
M['Ef'][1] = (1, R, 'Dn')
M['RbF1'][0] = (1, R, 'RbV')
M['RbF0'][0] = (0, L, 'Ff4')
M['Ff4'] = {0: (1, L, 'Wt'), 1: (1, R, 'Dn')}
M['Wt'] = {0: (1, R, 'Wt'), 1: (1, R, 'Wc2f')}


def merge():
    return merge_rows(M, ('Dv|Ef|Xs', 'Bk1f|F1a1v', 'Bk2v|F1a1'), 70)
