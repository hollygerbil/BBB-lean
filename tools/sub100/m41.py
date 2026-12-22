"""54 states. Alternate the polarity of the queue cells."""
from copy import deepcopy
from m26 import merge_rows
from m40 import m, BEEP, L, R, START_HEAD, row

m = deepcopy(m)
M = m.M
START = 'Kq'

# Deleting a cell changes the polarity of each remaining cell.
# Appending now writes a constant one, independent of length.
del M['Ga1v']
M['Dn'][1] = (1, R, 'Gx')
M['Ga0'][0] = (1, R, 'Ea1')
M['Ga0v'] = row((1, R, 'Ga0'), (0, R, 'Ga0'))
M['Ga1'][0] = (0, L, 'B2v')
M['Gx'] = row((1, R, 'Ga1'), (0, R, 'Ga1'))

# Recover the writer using the left scan and the quiet sweep.
M['Ea1'][0] = (1, L, 'K2f')
M['N1f'][1] = (1, L, 'N3v')
M['N3v'][0] = (0, L, 'N2f')
M['Cf0'][1] = (1, R, 'Ff4')
M['K2v'] = row((1, R, 'K2f'), (1, R, 'Cf0'))
M['K2f'][0] = (0, L, 'K2v')
M['Ff4'][0] = (0, R, 'PlBack')
M['RnWf'] = row((0, R, 'Ga0v'), (1, L, 'Ea1'))
M['PlBack'][1] = (0, R, 'RnWf')


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 54)
