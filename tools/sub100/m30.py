"""67-state design. Consume one unary counter pair per ordinary merge."""
from copy import deepcopy
from m26 import merge_rows
from m29 import m, BEEP, R, L

m = deepcopy(m)
M = m.M
START = 'Ff4'
START_HEAD = 0
del M['Xf']

# Recycle the old boundary as another low bit of P.
M['Q1f'][1] = (0, L, 'Cv')
M['Cv'][0] = (1, R, 'RnWf')
M['Cf0'][1] = (1, R, 'Bk2v')

# Initialize five counter pairs and a one-bit program counter.
M['Ff4'][0] = (1, L, 'Q1f')
M['Q1v'][0] = (1, R, 'Ff4')
M['RnWf'][1] = (0, R, 'Cur')
M['Cur'][0] = (1, R, 'Kq')
M['PlDf'][1] = (0, R, 'Q1v')
M['D1'][0] = (1, R, 'F1d')
M['Kq'][1] = (0, R, 'RbV')


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 67)
