"""69-state parity guest. A delete toggles the parity used by earlier appends."""
from copy import deepcopy
from m26 import merge_rows
from m27 import m, BEEP, R, L, START, START_HEAD

m = deepcopy(m)
M = m.M
for q in ('F1a1', 'F1a1v', 'Xv'):
    del M[q]


def scan(q, zero, one):
    M[q] = {0: (0, R, zero), 1: (1, R, one)}


scan('F1a0', 'F2a0v', 'WL')
scan('WL', 'WLv', 'F1a1w')
scan('WLv', 'WM', 'WL')
scan('F1a1w', 'F2a1v', 'F1a0v')
scan('F1d', 'Bk2f', 'Bk1f')
scan('Bk1f', 'F1d', 'Bk2v')
scan('Bk2v', 'F2dv', 'Bk1f')
scan('F1a0v', 'F1a1w', 'F1a0')
scan('Bk2f', 'F1d', 'Xs')
scan('Mv', 'F1a0', 'F1d')
M['Xf'][1] = (0, R, 'Bk1f')


def merge():
    return merge_rows(M, ('Dv|Ef|Xs',), 69)
