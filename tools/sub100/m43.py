"""52 states. Share the return across the delimiter and use a temporary zero in C."""
from copy import deepcopy
from m26 import merge_rows
from m42 import m, BEEP, L, R, START_HEAD, START

m = deepcopy(m)
M = m.M

# PlBack reads zero during placement and one at the left program delimiter.
# This leaves Q1v on zero available to the writer.
M['N3f'][1] = (1, R, 'PlBack')
M['PlBack'][1] = (1, R, 'Df')
M['Dv2'][1] = (0, R, 'F2a1')

# Start the writer through the decrement and quiet cleanup paths.
del M['RnWf']
M['Ff4'][0] = (1, L, 'Dv2')
M['Q1v'][0] = (0, L, 'Cf0')
M['K2f'][0] = (1, R, 'K2v')
M['K2v'][1] = (0, R, 'Cf0')


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 52)
