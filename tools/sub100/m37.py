"""58 states. Append according to the parity of the live tail, flipping it on the way."""
from copy import deepcopy
from m26 import merge_rows
from m36 import m, BEEP, R, START_HEAD, START

m = deepcopy(m)
M = m.M

# Skip the committed and spent pairs without computing deletion parity.
del M['F2a0'], M['F2a1v']
M['F2a1'][0] = (0, R, 'F2a0v')

# Toggle the pending output at every live pair after the front. During an
# even run of appends the original tail is restored, and the newly appended
# bits all end up equal.
M['Pa1'][1] = (1, R, 'Ga0')
for value in (0, 1):
    M['Ga0v'][value] = (1 - value, R, 'Ga1')
    M['Gx'][value] = (1 - value, R, 'Ga0')


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 58)
