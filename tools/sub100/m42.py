"""53 states. Dispatch the delete directly from its command value."""
from copy import deepcopy
from m26 import merge_rows
from m41 import m, BEEP, L, R, START_HEAD, START

m = deepcopy(m)
M = m.M

# The left boundary is 11. A zero value is always a command.
# At an unmarked one the next flag is set, so F1d also starts the append walk.
del M['Mv']
M['B3v'][0] = (0, R, 'F1d')
M['B3f'][0] = (0, R, 'F1d')


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 53)
