"""68-state variant of m28. Write the counter using the rollback routine."""
from copy import deepcopy
from m26 import merge_rows
from m28 import m, BEEP, R, L, START, START_HEAD

m = deepcopy(m)
M = m.M
del M['Wt']
M['Ff4'][0] = (1, L, 'Wc2f')
M['Xf'][0] = (1, R, 'RbF0')
M['RbF0'][1] = (0, R, 'RbV')


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 68)
