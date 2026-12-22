"""63 states. Reuse the old separator as the new program boundary."""
from copy import deepcopy
from m26 import merge_rows
from m32 import m, BEEP, R, L, START_HEAD

m = deepcopy(m)
M = m.M
START = 'Ff4'
del M['RnWv']

# Empty P leaves a run of zeros. On rename the same state can
# mark both cells of each pair, stopping at the old separator.
M['Q1v'][1] = (0, L, 'Q1f')
M['Cv'][0] = (1, R, 'Cv')
M['Cf0'][1] = (1, R, 'F1d')

# The two rows of RnWf are now available to the writer.
M['RnWf'][0] = (1, R, 'Kq')
M['RnWf'][1] = (0, R, 'Cur')
M['Ff4'][0] = (1, R, 'RnWf')
M['Cur'][0] = (0, R, 'RbF0')
M['PlDf'][1] = (1, R, 'Ff4')
M['N3v'][0] = (0, L, 'N3v')
M['RbF0'][1] = (0, R, 'Wc2f')


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 63)
