"""64 states. Start the binary decrement by borrowing the underflow path."""
from copy import deepcopy
from m26 import merge_rows
from m31 import m, BEEP, R, L, START_HEAD

m = deepcopy(m)
M = m.M
START = 'Ga1v'
del M['D1']
M['N3f'][1] = (0, R, 'Df')
M['Q1v'][0] = (1, R, 'Dv2')
M['Mv'][1] = (1, R, 'Cv')
M['N1v'][0] = (0, L, 'N1v')
M['Ff4'][0] = (1, R, 'Cur')
M['Cur'][0] = (1, L, 'Q1v')
M['PlDf'][1] = (1, R, 'N1f')
M['RnWf'][1] = (1, R, 'F2dv')
M['RbF0'][1] = (1, R, 'RbV')
M['Fv1'][0] = (0, L, 'RbF0')


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 64)
