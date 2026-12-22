"""61 states. Reuse the rollback and append paths to write the initial counter."""
from copy import deepcopy
from m26 import merge_rows
from m34 import m, BEEP, R, L, START_HEAD

m = deepcopy(m)
M = m.M
START = 'Cur'

# The rollback walk can pass through Wc2f on one. On zero, Wc2f
# and the other writer branches build C = 5 with an empty P.
del M['RnWf']
M['RbF1'][0] = (1, R, 'Wc2f')
M['Kq'][1] = (0, L, 'RbV')
M['Wc2f'][0] = (1, R, 'Q1f')
M['Ff4'][0] = (1, L, 'Ea1')
M['PlDf'][1] = (0, R, 'B4f')

# These detours also work on ordinary queries. At a query boundary
# Ff4 reads a one, with the same action as Xs on that symbol.
M['Bk2f'][1] = (1, R, 'Ff4')
M['Ea1'][1] = (1, R, 'PlDv')
M['PlDw'][1] = (1, L, 'Ff2')


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 61)
