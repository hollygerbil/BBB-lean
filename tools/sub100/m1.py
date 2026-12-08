"""Machine v1 (sub100): native beeping TM, pair encoding. Design by Claude under Alon Yuval's direction.

Pairs (f, v): f at even cell. Layout during a query (left to right):
  W=10 | markers 11* | C: 01 unit / 00 used | LB1=11 | LB2=00 | P bits | Z | S=11 | acc 01* |
  pre-dead 00 | dead 00* | D 1v* | gap 00* | END=01 | END2=11
P bits and Z: unread 1v, read 0v; read left to right; Z is a permanent 0 (last bit).
"""
from dsl import TM, R, L

m = TM()
st = m.st
def mv(q, d, nxt): st(q, (0, d, nxt), (1, d, nxt))
def wr(q, w, d, nxt): st(q, (w, d, nxt), (w, d, nxt))

# ---- microstep: head at the cursor's f cell (f = 1)
st('Cur', None, (0, R, 'Cv'))
st('Cv', (0, R, 'F1d'), (1, R, 'Xf'))
st('Xf', None, (0, R, 'Xv'))
st('Xv', (0, R, 'F1a0'), (1, R, 'F1a1'))
for T in ('d', 'a0', 'a1'):
    # ctx1: skip f=1 (unread bits, Z, S); ctx2: skip f=0 (acc, dead); stop at D front f
    st('F1' + T, (0, R, 'F2' + T + 'v'), (1, R, 'F1' + T + 'v'))
    mv('F1' + T + 'v', R, 'F1' + T)
    mv('F2' + T + 'v', R, 'F2' + T)
st('F2d', (0, R, 'F2dv'), (0, R, 'Dv'))           # delete front
wr('Dv', 0, R, 'Dn')
st('Dn', (0, L, 'Cmv'), (1, L, 'B1v'))            # next f: 0 -> D empty -> commit
for x in (0, 1):
    a = 'a%d' % x
    st('F2' + a, (0, R, 'F2' + a + 'v'), (1, R, 'P' + a))
    st('P' + a, (0, L, 'Nf'), (1, R, 'G' + a))    # front bit 0: no append
    st('G' + a, (0, R, 'E' + a), (1, R, 'G' + a + 'v'))
    mv('G' + a + 'v', R, 'G' + a)
    st('E' + a, (x, L, 'Ef'), (1, L, 'Rb0'))      # gap: write v=x; END: rollback
wr('Ef', 1, L, 'B2v')
mv('Nf', L, 'B1v')
mv('B2v', L, 'B2f')
st('B2f', (0, L, 'B1v'), (1, L, 'B2v'))
mv('B1v', L, 'B1f')
st('B1f', (0, L, 'B1v'), (1, L, 'Zv'))            # stop at S
mv('Zv', L, 'Zf')
st('Zf', (0, L, 'B3v'), (1, L, 'B4v'))            # Z read -> cycle end
mv('B3v', L, 'B3f')
st('B3f', (0, L, 'B3v'), (1, R, 'W1'))            # LB1 -> wrap
mv('B4v', L, 'B4f')
st('B4f', (0, R, 'Sk'), (1, L, 'B4v'))
mv('Sk', R, 'Cur')

# ---- wrap: from LB1 v; leading zeros stay read, then all unread up to S
mv('W1', R, 'W2'); mv('W2', R, 'W3'); mv('W3', R, 'WL')
st('WL', (0, R, 'WLv'), (1, L, 'N2v'))            # S in leading phase: zero code
st('WLv', (0, R, 'WL'), (1, L, 'WSet'))
wr('WSet', 1, R, 'WMv')
mv('WMv', R, 'WM')
st('WM', (1, R, 'WMv'), (1, L, 'B4v'))

# ---- commit (head at deleted pair v): 00 -> 01 leftwards until v = 1
st('Cmv', (1, L, 'Cmf'), (1, R, 'Pl'))
mv('Cmf', L, 'Cmv')
# ---- rollback (from END f)
mv('Rb0', L, 'Rbv')
wr('Rbv', 0, L, 'Rbf')
st('Rbf', (0, L, 'Rcv'), (0, L, 'Rbv'))
st('Rcv', (0, L, 'Rcf'), (1, R, 'Pl'))
mv('Rcf', L, 'Rcv')
# ---- place pre-dead + D (start at f of the pair after acc/S)
st('Pl', (0, R, 'Plv'), (1, L, 'BEEP'))
st('Plv', (0, R, 'Pd'), (1, R, 'Pl'))
st('Pd', (0, R, 'Pdv'), None)
st('Pdv', (1, L, 'Pw'), (1, R, 'Pl'))
wr('Pw', 1, L, 'N1v')
# ---- fail: beep, normalise P, reset
mv('BEEP', L, 'F1f')
st('F1f', (0, L, 'F1v'), (1, L, 'F2v'))
mv('F1v', L, 'F1f')
mv('F2v', L, 'F2f')
st('F2f', (0, L, 'F3v'), (0, L, 'F2v'))
mv('F3v', L, 'F3f')
st('F3f', (0, L, 'F3v'), (1, R, 'X1'))           # at LB1 -> reset
# ---- normalise: to S, unread -> read, to LB1
mv('N1v', L, 'N1f')
st('N1f', (0, L, 'N1v'), (1, L, 'N2v'))
mv('N2v', L, 'N2f')
st('N2f', (0, L, 'N3v'), (0, L, 'N2v'))
mv('N3v', L, 'N3f')
st('N3f', (0, L, 'N3v'), (1, R, 'D1'))
# ---- decrement (LSB left), underflow at S
mv('D1', R, 'D2'); mv('D2', R, 'D3'); mv('D3', R, 'Df')
st('Df', (0, R, 'Dv2'), (0, R, 'M1'))             # S: underflow, merge (S.f := 0)
st('Dv2', (1, R, 'Df'), (0, L, 'B3f'))
