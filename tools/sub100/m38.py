"""57 states. Set the seed flag as soon as placement reaches the second pair."""
from copy import deepcopy
from m26 import merge_rows
from m36 import L
from m37 import m, BEEP, R, START_HEAD, START

m = deepcopy(m)
M = m.M

# On success, enter normalization one cell early. If the second value
# was blank, fold the two newly written ones into the failure sweep.
del M['PlDw']
M['PlDf'][0] = (1, R, 'PlDv')
M['PlDf'][1] = (1, R, 'Ga0')
M['PlDv'][0] = (1, L, 'Ff2')
M['PlDv'][1] = (1, L, 'N1v')


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 57)
