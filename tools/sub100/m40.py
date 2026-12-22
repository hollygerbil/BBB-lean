"""55 states. Borrow the seed value from blank tape and grow on rollback."""
from copy import deepcopy
from m26 import merge_rows
from m39 import m, BEEP, L, R, START_HEAD, row

m = deepcopy(m)
M = m.M
START = 'Ga0v'

# Omit the second fuel check. At query end the new delimiter still needs a one.
del M['PlDv']
M['PlDf'][0] = (1, L, 'PlBack')
M['Bk2f'][1] = (1, R, 'Dv')

# Each rollback extends fuel by one pair and leaves one pair committed.
M['Ga1v'][0] = (0, L, 'RbF0')
M['Ea1'] = row((0, L, 'RbF0'), (1, L, 'B2v'))
M['RbF0'] = row((1, L, 'Ff4'), (1, R, 'RbV'))

# The first recovered pair is 11. The writer uses it to build the initial counter.
M['Ff4'] = row((0, L, 'RnWf'), (1, R, 'F2d'))
M['RnWf'] = row((1, R, 'RnWf'), (0, R, 'PlBack'))
M['PlBack'][1] = (0, R, 'B3f')
M['Mv'][1] = (1, R, 'Bk2v')


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 55)
