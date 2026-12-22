"""56 states. Read the decremented word from the high end and clear record boundaries."""
from copy import deepcopy
from m26 import merge_rows
from m36 import L
from m38 import m, BEEP, R, START_HEAD, START

m = deepcopy(m)
M = m.M
del M['Cur'], M['F2dv']


def row(zero, one):
    return {0: zero, 1: one}


# Turn the older records into a run of 01 pairs during placement.
M['PlDv'] = row((1, L, 'Ff2'), (1, L, 'PlBack'))
M['PlBack'] = row((0, L, 'N1f'), (1, L, 'PlBack'))
M['N1v'] = row((1, L, 'N1f'), (1, L, 'N1f'))

# Share the forward paths for queries, deletion and conditional append.
M['Cf0'] = row((1, R, 'K2v'), (1, R, 'Bk1f'))
M['Bk1f'] = row((0, R, 'Bk2f'), (1, R, 'F2d'))
M['Bk2v'] = row((0, R, 'F2d'), (1, R, 'F1d'))
M['Bk2f'] = row((0, R, 'Bk1f'), (1, R, 'Ff4'))
M['F1d'] = row((0, R, 'Bk2v'), (1, R, 'F1a0'))
M['F1a0'] = row((0, R, 'F2a0v'), (1, R, 'F1d'))
M['F2a0v'] = row((0, R, 'F2a1'), (1, R, 'F1a0'))
M['F2d'] = row((0, R, 'Bk1f'), (0, R, 'Dv'))
M['F2a1'] = row((0, R, 'WLv'), (1, R, 'Pa1'))

# Find the separator at the end of the program.
M['B2v'] = row((0, L, 'B1v'), (1, L, 'B2v'))
M['B1v'] = row((0, L, 'B1f'), (1, L, 'B2v'))
M['B1f'] = row((0, L, 'B1f'), (1, L, 'WL'))
M['WL'] = row((0, L, 'B1f'), (1, L, 'B4v'))

# Mark commands starting at the high end. Reset flags at wraparound.
M['B3f'] = row((0, R, 'Mv'), (1, R, 'WMv'))
M['B4f'] = row((1, L, 'B3v'), (1, L, 'B4v'))
M['Sk'] = row((0, L, 'B4v'), (0, R, 'WMv'))
M['WLv'] = row((0, R, 'WM'), (1, R, 'F2a1'))
M['WM'] = row((0, R, 'WLv'), (1, L, 'B4v'))
M['WMv'] = row((0, R, 'Sk'), (1, R, 'Sk'))

# Write five counter pairs and a two-bit program, and reuse the quiet sweep.
M['K2v'] = row((1, L, 'K2f'), (1, R, 'K2f'))
M['RnWf'] = row((1, R, 'Cf0'), (0, R, 'Bk2v'))


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 56)
