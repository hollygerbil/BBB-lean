"""62 states. Halting always leaves a zero just before the cursor."""
from copy import deepcopy
from m26 import merge_rows
from m33 import m, BEEP, R, L, START_HEAD, START

m = deepcopy(m)
M = m.M

# A zero deletes. A one conditionally appends. The last read
# program bit on halting now agrees with the initial marker.
M['Mv'][0] = (0, R, 'F1d')
M['Mv'][1] = (1, R, 'F1a0')

# Failure fills the suffix with ones, then reuses the append and
# rollback machinery to walk back to the left edge.
del M['Fv1']
M['Ff1'][0] = (0, L, 'Fv2')
M['Ff1'][1] = (1, L, 'Ff1')
M['Fv2'][1] = (1, R, 'PlRv')
M['Ff2'][0] = (0, R, 'Fv2')
M['Ff2'][1] = (1, R, 'Ga0')
M['Kq'][0] = (1, L, 'K2v')

# The quiet walk enters K2v directly, freeing Wc2f on zero
# for the writer. Initialize C = 5 and P = [].
M['Cf0'][0] = (1, R, 'K2v')
M['Wc2f'][0] = (0, R, 'RnWf')
M['RnWf'][1] = (1, R, 'B4f')
M['Cur'][0] = (1, R, 'Ff4')
M['PlDf'][1] = (0, R, 'Wc2f')


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 62)
