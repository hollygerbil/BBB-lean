"""71-state design. Reuse a committed separator as the new left boundary.
Start each round one pair further left and use a blank pair as the initial flag.
"""
from copy import deepcopy
from m23 import m, BEEP, R, L

m = deepcopy(m)
M = m.M
START = 'Wlf'
START_HEAD = 0
for state in ('Wc0f', 'Wc1f', 'Wc1v', 'Wlv', 'Wzf', 'Wzv', 'RnSf', 'RnB1',
              'RnB2', 'Z1', 'Fv3', 'Ff3', 'Ea0', 'K1f'):
    del M[state]

M['Cf1'][0] = (0, R, 'RnWv')
M['RnWf'][1] = (1, R, 'RnWv')
M['RnWv'][0] = (1, R, 'Bk2f')
M['Cf0'][0] = (0, R, 'K2f')
M['Wc2f'][0] = (1, R, 'Cf0')
M['Ff4'][0] = (1, R, 'Wv')
M['Wv'] = {0: None, 1: (1, R, 'Wc2f')}
M['Xf'][0] = (1, R, 'PlDf')
M['Cur'][0] = (1, R, 'PlRv')
M['Wlf'][0] = (1, L, 'Xf')
M['D1'][0] = (1, R, 'N3v')
M['PlDf'][1] = (0, R, 'B4f')

# These three rows are not part of the raw simulation. Lean checks that
# every step in the proof uses a defined row, including during startup.
for q, s in [('Q1v', 0), ('Bk1f', 1), ('Ef', 1)]:
    M[q][s] = None


def merge_rows(M, groups, count):
    """Identify compatible raw states in first-name order, checking both symbols."""
    cls = {q: q for q in M}
    for group in groups:
        for q in group.split('|'):
            cls[q] = group
    merged = {cls[q]: {} for q in M if cls[q].split("|")[0] == q}
    reads = {}
    # Table order follows the first name of each group.
    for q, row in M.items():
        target = merged[cls[q]]
        reads[q] = {s for s in row if row[s] is not None}
        for s in reads[q]:
            w, d, nxt = row[s]
            action = w, d, cls[nxt]
            assert target.setdefault(s, action) == action
    assert len(merged) == count and all(len(row) == 2 for row in merged.values())
    return reads, merged


def merge():
    return merge_rows(M, ('Ff4|Wv', 'Q1v|Wlf', 'Dv|Ef|Xs', 'Bk1f|F1a1v', 'Bk2v|F1a1'), 71)
