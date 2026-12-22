"""60 states. The rollback walk also handles both forms of round cleanup."""
from copy import deepcopy
from m26 import merge_rows
from m35 import m, BEEP, R, L, START_HEAD

m = deepcopy(m)
M = m.M
START = 'Kq'

# Process each pair separately. A zero value with a zero flag is
# the end marker. Kq also handles the flag of a spent pair.
del M['RbF1'], M['Wc2f']
M['Kq'][0] = (1, R, 'RbV')
M['RbV'][1] = (1, L, 'Kq')
M['RbF0'][1] = (0, L, 'RbV')
M['K2v'][1] = (1, R, 'Cf0')
M['K2f'][1] = (0, L, 'RbV')

# A failed placement sweeps left to the program boundary.
# Reuse the append-zero scan on the way back.
M['PlRv'][0] = (1, L, 'Ff2')
M['PlDf'][1] = (1, R, 'PlDw')
M['PlDw'][1] = (1, R, 'Ga0v')
M['Ff1'][0] = (1, L, 'Fv2')
M['Fv2'][1] = (1, L, 'Ff1')
M['Ff2'][0] = (1, L, 'Fv2')
M['Ff2'][1] = (1, L, 'PlRv')

# Share the writer with the guest. Start each round with C = 4 and P = 2.
M['Pa1'][0] = (0, L, 'Ea1')
M['Ga1v'][0] = (0, L, 'Kq')
M['Ea1'][0] = (0, L, 'K2f')
M['Ea1'][1] = (1, L, 'Ff4')
M['Ff4'][0] = (0, R, 'RnWf')
M['RnWf'] = {0: (1, L, 'Pa1'), 1: (0, R, 'Cur')}


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 60)
