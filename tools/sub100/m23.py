"""Machine v21 (sub100): v20 with two row edits found by the raw-level search (ls/rawls.cpp, EXK = 76,
seed 6), minimised by ls/rawmin.py:
- Cf0 on 1 (merge case: C bit 1 left of the stop bit) -> (1, R, Xf) instead of RnWv: Xf on the stop
  bit's v (1) writes 0 and goes to Xv on the next f, which the old path reached via RnWv, RnWf
  (bounce on f = 1) and RnB1 (stop bit := 0). RnB1 now reads only 0 (rename).
- Fv1 on 0 -> (0, L, PlDf) instead of (1, L, Ff1).
Raw 89, exact merge (SAT) 76; clique bound 76.
Machine v23 (sub100): m22 + GUI raw-search 74 (Dn, Ef, Ff4, Ga0, Ga1, Ga1v, new Gx). Machine v22: m21 + 75 (Cf1, K2f, Wc2f, new Kq). Machine v20 (sub100): v19 with the Bk walk after a rename entering the microstep's append-1 walk,
found by raw-level drift (ls/rawls.cpp, in-loop exact merge EXK = 77, checkpoints Dv, Xs), minimised
by ls/rawmin.py to three row edits and one new state:
- RnB1 on 1 (stop bit written, from Cf0 via RnWv/RnWf) -> (0, R, Xv) instead of Bk2v.
- F1a1 on 0 -> (0, R, Bk2f) instead of F2a1v; F1a1 on 1 -> (1, R, F1a1v) as before.
- F1a1v: on 0 -> F1a1 (as before), on 1 -> F1a1w (new); F1a1w = old F1a1 at an f cell reached after
  a pair with v = 1: on 0 -> F2a1v, on 1 -> F1a1v.
Raw 89, exact merge (SAT, ls/exactmerge.py) 77; clique bound 77.
Machine v19 (sub100): v18 with Wc2v and Wsf deleted (merged together in the 79), found by drift with a
duplicated state (ls84 EXTRA=1), minimised:
- Wc2v: Wc2f -> Cf1 (at C2.v = 1); Cf1 on 1 -> (1, R, Wlf); Wlf on 1 -> (1, L, Q1f). Writer: Wlf at
  LB1.f (0) as before. Borrow: Cf1 at C_i.f -> Wlf at C_i.v (1) -> Q1f at C_i.f (1) -> Cv, i.e. the old
  Cf1 on 1 -> Cv with two extra steps.
- Wsf: Wzv -> Fv3; Fv3 on 0 -> (1, R, Xs) (S.f := 1). Fv3 now reads only 1 in the F-walk: Ff2/Ff3
  on 0 -> (1, L, K2v); K2v writes 1 (also on 0) and goes to K2f, which on 1 -> (0, L, Fv3): the f
  cell is restored to 0 and the v cell left of it is 1, as Fv3 would have written. In the quiet end
  K2v sets Z.v := 1 (the F-walk would set it anyway), so Fv3 after K2f reads 1.
Machine v18 (sub100): v17 with four edits found by neutral drift (ls84 mode 6, minimised):
- Y deleted: Cf0 on the stop bit goes to RnWv; RnWf (next pair's f = 1: C bit or LB1) turns back,
  RnB2 writes the stop bit 0 and goes to Bk2v; Bk2v on 1 goes to Bk1f (skips 1-cells; on the
  P/Z region the f cells are 0, so Bk1f -> Bk2v alternate exactly like Bk2v -> Bk2f).
- F1dv deleted: F1d on 1 -> WL (WL reads only 0 in the wrap; its row on 1 is free): WL on 1 ->
  F1d, on 0 -> WLv which on 1 -> WL. So F1d skips pairs with f = 1 whatever v is, as long as
  every v = 0 is followed by f = 1 (the walk ends after S = 11).
- Wc0v deleted: Wc0f -> Mv (Mv on 1 = Wc0v's move; Xf on 0 = Wc1f's row).
- Pa0 deleted: F2a0 on 1 -> PlDv; PlDv on 0 = Pa0's row (0, L, Dn); on 1 -> PlDw, which on 1
  (the cell F2a0 read) -> Ga0v -> Ga0 two cells right. PlDv on 0 at END: Dn (D.f = 0) -> PlRv
  (blank) -> fail, as before.
Machine v17 (sub100): v14 with a cell-level walk-back (B2f deleted), found by neutral drift.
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
wr('Wc0f', 1, R, 'Mv')                               # v18: Mv on 1 = Wc0v (C0.v = 1)
wr('Wc1f', 1, R, 'Wc1v')
mv('Wc1v', R, 'Wc2f')
st('Wc2f', (1, R, 'Cf1'), (1, L, 'Kq'))   # v22: on 1 (from K2f) -> Kq
st('Kq', (0, R, 'Fv2'), (0, L, 'Fv4'))    # v22 (GUI raw search, X99)                              # v19: Cf1 on 1 = Wc2v (-> Wlf)
st('Wlf', (1, R, 'Wlv'), (1, L, 'Q1f'))             # v19: on 1 (from Cf1, borrow) -> Q1f
mv('Wlv', R, 'Wzf')
mv('Wzf', R, 'Wzv')
wr('Wzv', 0, R, 'Fv3')                              # v19: Fv3 on 0 = Wsf
wr('Xs', 1, R, 'Dn')                                 # S.v := 1 (only matters in rounds 0-1, blank); row = Dv's                                    # S.v -> Dn (= PlRf on 0) -> PlRv

# ---- placement: RS (00) + D (11)
st('PlRv', (1, L, 'Ff1'), (0, R, 'PlDf'))            # END: fail (END -> fuel), beep
mv('PlDf', R, 'PlDv')
st('PlDv', (0, L, 'Dn'), (1, L, 'PlDw'))            # v18: END -> Dn -> PlRv -> fail; also Pa0
st('PlDw', (1, L, 'N1v'), (1, L, 'Ga0v'))            # v18: on 1 = Pa0's front bit 1 path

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
st('Cf0', (0, R, 'Z1'), (1, R, 'Xf'))               # W: first underflow -> rename; v21: stop bit := 0 by Xf
wr('Z1', 0, R, 'RnSf')                               # W.v := 0 (rename done)
st('Cf1', (0, R, 'K2f'), (1, R, 'Wlf'))   # v22: second underflow -> W.f := 0, K2f              # W: second underflow -> quiet end; W.f := 1 (F-walk overshoots W: fuel + 1)              # W: second underflow -> round end
st('Bk1f', (0, R, 'Bk2v'), (1, R, 'Bk1f'))         # v14: alignment-free
st('Bk2v', (0, R, 'Bk2f'), (1, R, 'Bk1f'))         # v18
st('Bk2f', (0, R, 'Bk2v'), (1, R, 'Xs'))

# ---- rename: everything up to new Z gets f := 1 (C absorbs it; last pair = new LB1)
st('RnSf', (1, R, 'RnWv'), (1, R, 'RnSf'))         # v14: alignment-free
mv('RnWv', R, 'RnWf')
st('RnWf', (1, R, 'RnWv'), (1, L, 'RnB1'))
st('RnB1', (0, L, 'RnB2'), (0, R, 'Xv'))           # v20: on 1 (stop bit) -> Xv (was Bk2v)
wr('RnB2', 0, R, 'Bk2v')

# ---- round end (quiet): walk to END, END -> fuel, F-walk
st('K1f', (0, R, 'K2v'), (1, R, 'K1f'))         # v13: alignment-free over 1-cells
wr('K2v', 1, R, 'K2f')                              # v19: Z.v := 1 / F-walk detour
st('K2f', (0, R, 'K2v'), (0, L, 'Wc2f'))   # v22: on 1 -> Wc2f -> Kq          # new S -> 01, turn: F-walk phases 3-4 from new Z.v

# ---- fail: beep state = Ff1 (only failing rounds reach phases 1-2), F-walk leftwards turning every pair into fuel 01, to W
st('Fv1', (0, L, 'PlDf'), (1, L, 'Ff1'))           # v21: on 0 -> PlDf
st('Ff1', (0, L, 'Fv1'), (0, L, 'Fv2'))             # f=1: S
wr('Fv2', 1, L, 'Ff2')
st('Ff2', (1, L, 'K2v'), (0, L, 'Fv2'))             # v19: via K2v/K2f to Fv3             # unread bits / Z
st('Fv3', (1, R, 'Xs'), (1, L, 'Ff3'))              # v19: on 0 = Wsf (S.f := 1)
st('Ff3', (1, L, 'K2v'), (0, L, 'Fv4'))             # v19             # f=1: LB1
wr('Fv4', 1, L, 'Ff4')
st('Ff4', (0, R, 'Wv'), (1, R, 'Wc2f'))   # v23: on 1 detour Wc2f -> Kq -> Fv4              # C bits; f=0: W

# ---- microstep: head at the cursor's f cell (f = 1)
st('Cur', None, (0, R, 'Mv'))
st('Mv', (0, R, 'F1d'), (1, R, 'Xf'))
st('Xf', (1, R, 'Wc1v'), (0, R, 'Xv'))           # v18: on 0 = Wc1f (writer via Mv)
st('Xv', (0, R, 'F1a0'), (1, R, 'F1a1'))
for T in ('d', 'a0', 'a1'):
    if T != 'a1':   # v20: F1a1, F1a1v below
        st('F1' + T, (0, R, 'F2' + T + 'v'), (1, R, 'WL' if T == 'd' else 'F1' + T + 'v'))   # v18: F1dv -> WL
    if T == 'a0':
        mv('F1' + T + 'v', R, 'F1' + T)
    mv('F2' + T + 'v', R, 'F2' + T)
# v20: F1a1 on 0 joins the Bk walk (after a rename); F1a1w = old F1a1 after a pair with v = 1
st('F1a1', (0, R, 'Bk2f'), (1, R, 'F1a1v'))
st('F1a1v', (0, R, 'F1a1'), (1, R, 'F1a1w'))
st('F1a1w', (0, R, 'F2a1v'), (1, R, 'F1a1v'))
st('F2d', (0, R, 'F2dv'), (0, R, 'Dv'))             # delete the front
wr('Dv', 1, R, 'Dn')                                 # dead = 01
st('Dn', (0, R, 'PlRv'), (1, L, 'B2v'))   # v23: on 1 -> B2v             # data empty: halt -> placement
for x in (0, 1):
    a = 'a%d' % x
    st('F2' + a, (0, R, 'F2' + a + 'v'), (1, R, 'P' + a if x else 'PlDv'))   # v18: Pa0 -> PlDv
    if x:
        st('P' + a, (0, L, 'Dn'), (1, R, 'G' + a))  # front bit 0: Dn (= Nf on 1)
    if x:   # v23: Ga1 on 1 -> Gx (= old Ga1v); Ga1v is the append-0 end
        st('Ga1', (0, R, 'Ea1'), (1, R, 'Gx'))
        mv('Gx', R, 'Ga1')
        st('Ga1v', (0, L, 'RbF1'), (0, L, 'Dn'))
    else:   # v23: Ga0 on 0 (END pair f) -> f := 1, Ga1v on its v
        st('Ga0', (1, R, 'Ga1v'), (1, R, 'Ga0v'))
        mv('Ga0v', R, 'Ga0')
    st('E' + a, (0, L, 'RbF1'), (x, L, 'Ef'))       # END: rollback (RbF1 = RbA on 0)
st('Ef', (1, R, 'Dn'), (1, L, 'B2v'))   # v23: on 0 -> Dn (-> B2v)
# v17 (found by neutral drift, ls84 mode 6): cell-level walk-back, no B2f.
# B2v skips 1-cells; on a 0 it steps right and B1v looks back; B1v skips 0-cells; B1f decides.
st('B2v', (0, R, 'B1v'), (1, L, 'B2v'))
st('B1v', (0, L, 'B1v'), (1, L, 'B1f'))
st('B1f', (0, L, 'B2v'), (1, L, 'B3v'))              # S
mv('B3v', L, 'B3f')
st('B3f', (0, L, 'B3v'), (1, R, 'WLv'))             # LB1 -> wrap (WLv = W1 on 1)
mv('B4v', L, 'B4f')
st('B4f', (0, R, 'Sk'), (1, L, 'B4v'))
mv('Sk', R, 'Cur')

# ---- wrap at cycle end: marker = first 0-bit of P; mark the rest + Z unread
st('WL', (0, R, 'WLv'), (1, R, 'F1d'))              # v18: on 1 = F1dv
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
