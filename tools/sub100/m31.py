"""65 states. The spent part of the queue records the number of deletes."""
from copy import deepcopy
from m26 import merge_rows
from m30 import m, BEEP, R, L, START, START_HEAD

m = deepcopy(m)
M = m.M
del M['F1a0v'], M['F1a1w']

# Skip the unread suffix without computing its parity.
M['WL'][1] = (1, R, 'F1a0')

# Zero ends a record. Each spent 01 pair after the final 00 toggles
# the output bit, starting with one.
M['F2a0v'] = {0: (0, R, 'F2a1'), 1: (1, R, 'F2a1')}
M['F2a1v'] = {0: (0, R, 'F2a1'), 1: (1, R, 'F2a0')}


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 65)
