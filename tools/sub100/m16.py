"""Machine v16 (sub100, EXPERIMENT): v15 with Z written by one state over a fuel pair 01
(Wzf on 0: stay, on 1: write 0, next); Wzv deleted. Needs a start-up that never shows Wzf a blank Z.
Machine v15 (sub100): v14 without Wc0v, Wc1v, Wc2v: the C-bit writer runs over fuel pairs 01 one
STATE per pair (Wc_i f on 0: write 1, R, stay; on 1: write 1, R, next), found by ls84 mode 3 on raw14.
Machine v14 (sub100): v13 without Bk1v and RnSv: the Bk1 and RnS walks skip cells that are all 1
(C bits right of the stop bit / all C bits after the borrow, and LB1, are 11), so Bk1f and RnSf walk
one cell at a time (alignment-free), as K1f in v13.
Machine v13 (sub100): v12 without Zv and K1v (found by ls/ls84.cpp, mode 3 on bbb84).
- B1f at S goes straight to B3v (at Z.v): B3v/B3f do what Zv/Zf did (cycle end on Z.f = 0, bounce on 1).
- K1f skips the 1-cells after the second C underflow one CELL at a time (W.v was set to 1 by Cv, C bits
  and LB1 are 11), so K1v is not needed: Cf1 -> K1f, K1f on 1 -> K1f. First 0 cell = first P pair's f.
Machine v12 (sub100): v11 without Zf: Zv goes to B3f. At Z.f, B3f on 0 = Zf on 0 (cycle end);
on 1 (Z unread) B3f bounces right (WLv at Z.v = 0, WM at S.f = 1) and comes back to B4v at Z.v,
which continues exactly like Zf on 1. Found by ls/ls84.cpp (N1: delete Zf, redirect to B3f).
Machine v11 (sub100): v10 with a shorter quiet end: Cf1 sets W.f := 1, the K-walk turns at new S
(no walk to END); the F-walk then overshoots the old W by one pair, so the next layout starts one
pair further left (fuel + 1 as before, END unchanged). K3v, K3f removed.
Machine v10 (sub100): v9 with Xs writing 1 (S.v is 1 anyway except on blank in rounds 0-1),
so Xs has the same rows as Dv (equal-row merge).
Machine v9 (sub100): v8 started at Wlf (round 0 writes only LB1, Z, S, fails, F-walk puts W
at pair 3), so the C-bit writer states Wc0v..Wc2v never read a blank cell (read only 1).
Machine v8 (sub100): v7 + C-dec stop bit written by Y / flag by Z1 (Bk1v, RnSv read only 1),
start at C0[0].f (Wv reads only 1).
Machine v7 (sub100): v6 + quiet end enters the F-walk at phase 3, beep state = Ff1,
equal-row merges built in (Nf, PlRf -> Dn; RbA -> RbF1; W1 -> WLv).
Machine v6 (sub100): native beeping TM, 2 symbols. Design by Claude under Alon Yuval's direction.

Pairs (f, v); pair k occupies cells (2k-1, 2k); W = pair 0. Layout at a query start:
  W = 0w (w = 1: rename not yet done) | C bits 1c (LSB right) | LB1 = 11 |
  P bits (unread 1p / read 0p, LSB left) | Z (unread 10 / read 00) | S = 11 |
  committed (RS 00, dead 01) | current run (RS 00, dead 01, data 1d) | fuel 01* | END = blank
Start: state Wv at cell 0 (W.v) on a blank tape. Reference semantics: ref6.py.
"""
from dsl import TM, R, L

m = TM()
st = m.st
def mv(q, d, nxt): st(q, (0, d, nxt), (1, d, nxt))
def wr(q, w, d, nxt): st(q, (w, d, nxt), (w, d, nxt))

# ---- writer (round 0 from blank; later rounds after the F-walk, region = 01 pairs)
mv('Wv', R, 'Wc0f')
for i in range(3):   # v15: one state per fuel pair 01 (f = 0 -> stay, v = 1 -> next)
    st('Wc%df' % i, (1, R, 'Wc%df' % i), (1, R, 'Wc%df' % (i + 1) if i < 2 else 'Wlf'))
wr('Wlf', 1, R, 'Wlv')
mv('Wlv', R, 'Wzf')
st('Wzf', (0, R, 'Wzf'), (0, R, 'Wsf'))   # v16: Z over a fuel pair 01 in one state
wr('Wsf', 1, R, 'Xs')
wr('Xs', 1, R, 'Dn')                                 # S.v := 1 (only matters in rounds 0-1, blank); row = Dv's                                    # S.v -> Dn (= PlRf on 0) -> PlRv

# ---- placement: RS (00) + D (11)
st('PlRv', (1, L, 'Ff1'), (0, R, 'PlDf'))            # END: fail (END -> fuel), beep
mv('PlDf', R, 'PlDv')
st('PlDv', (1, L, 'Ff1'), (1, L, 'PlDw'))
wr('PlDw', 1, L, 'N1v')

# ---- normalise: to S, unread -> read, to LB1
mv('N1v', L, 'N1f')
st('N1f', (0, L, 'N1v'), (1, L, 'N2v'))
mv('N2v', L, 'N2f')
st('N2f', (0, L, 'N3v'), (0, L, 'N2v'))
mv('N3v', L, 'N3f')
st('N3f', (0, L, 'N3v'), (1, R, 'D1'))

# ---- dec P (LSB left); program starts after the stop bit
mv('D1', R, 'Df')
st('Df', (0, R, 'Dv2'), (0, L, 'Q1v'))              # S: underflow (S.f := 0, merge)
st('Dv2', (1, R, 'Df'), (0, R, 'WM'))

# ---- query end: to LB1, dec C (LSB right), W detection
mv('Q1v', L, 'Q1f')
st('Q1f', (0, L, 'Q1v'), (1, L, 'Cv'))
st('Cv', (1, L, 'Cf1'), (1, L, 'Cf0'))              # v=1: stop bit, 0 written later by Y
st('Cf0', (0, R, 'Z1'), (1, R, 'Y'))                # W: first underflow -> rename
wr('Y', 0, R, 'Bk1f')                                # stop bit := 0
wr('Z1', 0, R, 'RnSf')                               # W.v := 0 (rename done)
st('Cf1', (1, R, 'K1f'), (1, L, 'Cv'))              # W: second underflow -> quiet end; W.f := 1 (F-walk overshoots W: fuel + 1)              # W: second underflow -> round end
st('Bk1f', (0, R, 'Bk2v'), (1, R, 'Bk1f'))         # v14: alignment-free
mv('Bk2v', R, 'Bk2f')
st('Bk2f', (0, R, 'Bk2v'), (1, R, 'Xs'))

# ---- rename: everything up to new Z gets f := 1 (C absorbs it; last pair = new LB1)
st('RnSf', (1, R, 'RnWv'), (1, R, 'RnSf'))         # v14: alignment-free
mv('RnWv', R, 'RnWf')
st('RnWf', (1, R, 'RnWv'), (1, L, 'RnB1'))
mv('RnB1', L, 'RnB2')
wr('RnB2', 0, R, 'Bk2v')

# ---- round end (quiet): walk to END, END -> fuel, F-walk
st('K1f', (0, R, 'K2v'), (1, R, 'K1f'))         # v13: alignment-free over 1-cells
mv('K2v', R, 'K2f')
st('K2f', (0, R, 'K2v'), (0, L, 'Fv3'))          # new S -> 01, turn: F-walk phases 3-4 from new Z.v

# ---- fail: beep state = Ff1 (only failing rounds reach phases 1-2), F-walk leftwards turning every pair into fuel 01, to W
wr('Fv1', 1, L, 'Ff1')
st('Ff1', (0, L, 'Fv1'), (0, L, 'Fv2'))             # f=1: S
wr('Fv2', 1, L, 'Ff2')
st('Ff2', (0, L, 'Fv3'), (0, L, 'Fv2'))             # unread bits / Z
wr('Fv3', 1, L, 'Ff3')
st('Ff3', (0, L, 'Fv3'), (0, L, 'Fv4'))             # f=1: LB1
wr('Fv4', 1, L, 'Ff4')
st('Ff4', (0, R, 'Wv'), (0, L, 'Fv4'))              # C bits; f=0: W

# ---- microstep: head at the cursor's f cell (f = 1)
st('Cur', None, (0, R, 'Mv'))
st('Mv', (0, R, 'F1d'), (1, R, 'Xf'))
st('Xf', None, (0, R, 'Xv'))
st('Xv', (0, R, 'F1a0'), (1, R, 'F1a1'))
for T in ('d', 'a0', 'a1'):
    st('F1' + T, (0, R, 'F2' + T + 'v'), (1, R, 'F1' + T + 'v'))
    mv('F1' + T + 'v', R, 'F1' + T)
    mv('F2' + T + 'v', R, 'F2' + T)
st('F2d', (0, R, 'F2dv'), (0, R, 'Dv'))             # delete the front
wr('Dv', 1, R, 'Dn')                                 # dead = 01
st('Dn', (0, R, 'PlRv'), (1, L, 'B1v'))             # data empty: halt -> placement
for x in (0, 1):
    a = 'a%d' % x
    st('F2' + a, (0, R, 'F2' + a + 'v'), (1, R, 'P' + a))
    st('P' + a, (0, L, 'Dn'), (1, R, 'G' + a))      # front bit 0: Dn (= Nf on 1)
    st('G' + a, (0, R, 'E' + a), (1, R, 'G' + a + 'v'))
    mv('G' + a + 'v', R, 'G' + a)
    st('E' + a, (0, L, 'RbF1'), (x, L, 'Ef'))       # END: rollback (RbF1 = RbA on 0)
wr('Ef', 1, L, 'B2v')
mv('B2v', L, 'B2f')
st('B2f', (0, L, 'B1v'), (1, L, 'B2v'))
mv('B1v', L, 'B1f')
st('B1f', (0, L, 'B1v'), (1, L, 'B3v'))              # S
mv('B3v', L, 'B3f')
st('B3f', (0, L, 'B3v'), (1, R, 'WLv'))             # LB1 -> wrap (WLv = W1 on 1)
mv('B4v', L, 'B4f')
st('B4f', (0, R, 'Sk'), (1, L, 'B4v'))
mv('Sk', R, 'Cur')

# ---- wrap at cycle end: marker = first 0-bit of P; mark the rest + Z unread
st('WL', (0, R, 'WLv'), None)
st('WLv', (0, R, 'WM'), (1, R, 'WL'))
st('WM', (1, R, 'WMv'), (1, L, 'B4v'))
mv('WMv', R, 'WM')

# ---- rollback (from END f): data/dead -> fuel, stop at RS, re-place
st('RbV', (1, L, 'RbF0'), (1, L, 'RbF1'))
wr('RbF1', 0, L, 'RbV')
st('RbF0', (0, R, 'PlRv'), (0, L, 'RbV'))

START = 'Wlf'
START_HEAD = 7
PRE_ROUNDS = 1   # round 0: LB1, Z, S only; Wc0v..Wc2v never read a blank cell
BEEP = 'Ff1'

if __name__ == '__main__':
    bad, unr = m.check(START)
    print('states', len(m.M), 'bad', bad, 'unreachable', unr)
