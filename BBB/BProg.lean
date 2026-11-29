import BBB.SLMacro
import BBB.Gh

/-!
# The specialised beeper as a structured counter program

Registers (user registers `< 30`):
`N 0, t 1, prev 2, f 3, x 4, c 5, ph 6, w 7, y 8, B 9, Mc 10, m 11, q 12, L 13, a 14,
R 15, cnt 16, tc 17, idx 18, dv 19, rr 20, dq 21, e 22, h1 23, wb 24, mvb 25, tmp 26,
lc 27, d1 28, ZR 29` (`ZR` is only used by `skip`).
-/

namespace BBB
namespace BP

open Stmt Function

local notation "rN" => (0 : ℕ)
local notation "rt" => (1 : ℕ)
local notation "rprev" => (2 : ℕ)
local notation "rf" => (3 : ℕ)
local notation "rx" => (4 : ℕ)
local notation "rc" => (5 : ℕ)
local notation "rph" => (6 : ℕ)
local notation "rw" => (7 : ℕ)
local notation "ry" => (8 : ℕ)
local notation "rB" => (9 : ℕ)
local notation "rMc" => (10 : ℕ)
local notation "rm" => (11 : ℕ)
local notation "rq" => (12 : ℕ)
local notation "rL" => (13 : ℕ)
local notation "ra" => (14 : ℕ)
local notation "rR" => (15 : ℕ)
local notation "rcnt" => (16 : ℕ)
local notation "rtc" => (17 : ℕ)
local notation "ridx" => (18 : ℕ)
local notation "rdv" => (19 : ℕ)
local notation "rrr" => (20 : ℕ)
local notation "rdq" => (21 : ℕ)
local notation "re" => (22 : ℕ)
local notation "rh1" => (23 : ℕ)
local notation "rwb" => (24 : ℕ)
local notation "rmvb" => (25 : ℕ)
local notation "rtmp" => (26 : ℕ)
local notation "rlc" => (27 : ℕ)
local notation "rd1" => (28 : ℕ)
local notation "rZ" => (29 : ℕ)

def SK : Stmt := skip rZ

/-! ## Digit extraction -/

/-- `rr := dv % B`, `dv := dv / B`, repeated `idx` times. -/
def DIG : Stmt :=
  .rep ridx (.seq (.clr rrr) (.seq (divmod rdv rB rdq re rrr rtmp rZ) (.seq (mov rdv rdq) (.clr rdq))))

def digF (B : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 / B, p.1 % B)

theorem digF_iter (B m x : ℕ) : ∀ n, (digF B)^[n + 1] (m, x) = (m / B ^ (n + 1), m / B ^ n % B)
  | 0 => by simp [digF]
  | n + 1 => by
    rw [Function.iterate_succ_apply', digF_iter B m x n]
    simp only [digF, Nat.div_div_eq_div_mul, ← pow_succ]

theorem sem_DIG (r : Regs) (hB : 0 < r rB) (hdq : r rdq = 0) (he : r re = 0)
    (htmp : r rtmp = 0) (n : ℕ) :
    sem DIG (update r ridx (n + 1)) =
      update (update (update r ridx 0) rdv (r rdv / r rB ^ (n + 1)))
        rrr (r rdv / r rB ^ n % r rB) := by
  have := sem_rep_eq (x := ridx)
    (b := .seq (.clr rrr) (.seq (divmod rdv rB rdq re rrr rtmp rZ) (.seq (mov rdv rdq) (.clr rdq))))
    (fun n (p : ℕ × ℕ) => update (update (update r ridx n) rdv p.1) rrr p.2) (digF (r rB))
    (fun n a => by simp)
    (fun n p => by
      simp only [sem_seq, sem_clr]
      rw [sem_divmod (by decide) _ (by simp [update_apply, hB]) (by simp [update_apply, hdq])
        (by simp [update_apply, he]) (by simp [update_apply]) (by simp [update_apply, htmp]),
        sem_mov (by decide)]
      simp only [digF]
      regs)
    (n + 1) (r rdv, r rrr)
  unfold DIG
  rw [show update r ridx (n + 1) = (fun n (p : ℕ × ℕ) =>
      update (update (update r ridx n) rdv p.1) rrr p.2) (n + 1) (r rdv, r rrr) by regs,
    this, digF_iter]

/-! ## One simulation step -/

def LEFT : Stmt :=
  .seq (dbl rR rtmp) (.seq (.add rR rwb) (.seq (.clr ra) (.seq (half rL rh1 ra)
    (.seq (mov rL rh1) (.clr rh1)))))

def RIGHT : Stmt :=
  .seq (dbl rL rtmp) (.seq (.add rL rwb) (.seq (.clr ra) (.seq (half rR rh1 ra)
    (.seq (mov rR rh1) (.clr rh1)))))

theorem sem_LEFT (r : Regs) (htmp : r rtmp = 0) (hh : r rh1 = 0) :
    sem LEFT r = update (update (update r rR (2 * r rR + r rwb)) rL (r rL / 2)) ra (r rL % 2) := by
  simp only [LEFT, sem_seq, sem_add, sem_clr]
  rw [sem_dbl (by decide) _ htmp, sem_half (by decide) (by decide) (by decide) _
    (by simp [update_apply, hh]) (by simp [update_apply]), sem_mov (by decide)]
  regs

theorem sem_RIGHT (r : Regs) (htmp : r rtmp = 0) (hh : r rh1 = 0) :
    sem RIGHT r = update (update (update r rL (2 * r rL + r rwb)) rR (r rR / 2)) ra (r rR % 2) := by
  simp only [RIGHT, sem_seq, sem_add, sem_clr]
  rw [sem_dbl (by decide) _ htmp, sem_half (by decide) (by decide) (by decide) _
    (by simp [update_apply, hh]) (by simp [update_apply]), sem_mov (by decide)]
  regs

def PRE : Stmt :=
  .seq (.inc rcnt) (.seq (mov rdv rm) (.seq (mov ridx rq) (.seq (.dec ridx)
  (.seq (dbl ridx rtmp) (.seq (.add ridx ra) (.inc ridx))))))

theorem sem_PRE (r : Regs) (htmp : r rtmp = 0) :
    sem PRE r = update (update (update r rcnt (r rcnt + 1)) rdv (r rm)) ridx
      (2 * (r rq - 1) + r ra + 1) := by
  simp only [PRE, sem_seq, sem_inc, sem_dec, sem_add]
  rw [sem_mov (by decide), sem_mov (by decide), sem_dbl (by decide) _ (by simp [update_apply, htmp])]
  regs

def DEC : Stmt :=
  .seq (.clr rdv) (.seq (half rrr rh1 rwb) (.seq (.clr rq) (half rh1 rq rmvb)))

theorem sem_DEC (r : Regs) (hh : r rh1 = 0) (hw : r rwb = 0) (hm : r rmvb = 0) :
    sem DEC r = update (update (update (update (update (update r rdv 0) rrr 0) rh1 0) rwb
      (r rrr % 2)) rq (r rrr / 2 / 2)) rmvb (r rrr / 2 % 2) := by
  simp only [DEC, sem_seq, sem_clr]
  rw [sem_half (u := rrr) (h := rh1) (b := rwb) (by decide) (by decide) (by decide) _
    (by simp [update_apply, hh]) (by simp [update_apply, hw])]
  rw [sem_half (u := rh1) (h := rq) (b := rmvb) (by decide) (by decide) (by decide) _
    (by simp [update_apply]) (by simp [update_apply, hm])]
  regs

def STEP : Stmt :=
  .seq PRE (.seq DIG (.seq DEC (.seq (.ifz rmvb LEFT RIGHT) (.seq (.clr rwb) (.clr rmvb)))))

/-- Write a simulation state into the registers. -/
def setSS (r : Regs) (s : Gh.SS) : Regs :=
  update (update (update (update (update r rq s.q) rL s.L) ra s.a) rR s.R) rcnt s.cnt

def getSS (r : Regs) : Gh.SS := ⟨r rq, r rL, r ra, r rR, r rcnt⟩

/-- Scratch registers of `STEP` are zero. -/
def StepClear (r : Regs) : Prop :=
  r ridx = 0 ∧ r rdv = 0 ∧ r rrr = 0 ∧ r rdq = 0 ∧ r re = 0 ∧ r rh1 = 0 ∧ r rwb = 0 ∧
    r rmvb = 0 ∧ r rtmp = 0

/-- `STEP` up to the move, with the digit `d` abstracted. -/
theorem sem_STEP_pre (r : Regs) (hc : StepClear r) (hB0 : 0 < r rB) :
    sem DEC (sem DIG (sem PRE r)) =
      (fun d => update (update (update (update (update (update (update (update r
        rcnt (r rcnt + 1)) ridx 0) rdv 0) rrr 0) rh1 0) rwb (d % 2)) rq (d / 2 / 2)) rmvb
        (d / 2 % 2)) (r rm / r rB ^ (2 * (r rq - 1) + r ra) % r rB) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  rw [sem_PRE r h9, sem_DIG _ (by simp [update_apply, hB0]) (by simp [update_apply, h4])
    (by simp [update_apply, h5]) (by simp [update_apply, h9])]
  rw [sem_DEC _ (by simp [update_apply, h6]) (by simp [update_apply, h7])
    (by simp [update_apply, h8])]
  have e1 : (update (update (update r rcnt (r rcnt + 1)) rdv (r rm)) ridx 0) rdv = r rm := by
    simp [update_apply]
  have e2 : (update (update (update r rcnt (r rcnt + 1)) rdv (r rm)) ridx 0) rB = r rB := by
    simp [update_apply]
  simp only [e1, e2]
  regs

set_option maxHeartbeats 2000000 in
theorem sem_STEP (k : ℕ) (r : Regs) (hc : StepClear r) (hB : r rB = Bk k) (hq : r rq ≠ 0) :
    sem STEP r = setSS r (Gh.sstep k (r rm) (getSS r)) := by
  have hB0 : 0 < r rB := by rw [hB]; simp [Bk]
  have hdig : r rm / r rB ^ (2 * (r rq - 1) + r ra) % r rB =
      digit k (r rm) (2 * (r rq - 1) + r ra) := by rw [hB]; rfl
  have hp := sem_STEP_pre r hc hB0
  rw [hdig] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  have hs : Gh.sstep k (r rm) (getSS r) =
      if digit k (r rm) (2 * (r rq - 1) + r ra) / 2 % 2 = 1 then
      ⟨digit k (r rm) (2 * (r rq - 1) + r ra) / 4,
        2 * r rL + digit k (r rm) (2 * (r rq - 1) + r ra) % 2, r rR % 2, r rR / 2, r rcnt + 1⟩
      else ⟨digit k (r rm) (2 * (r rq - 1) + r ra) / 4, r rL / 2, r rL % 2,
        2 * r rR + digit k (r rm) (2 * (r rq - 1) + r ra) % 2, r rcnt + 1⟩ := by
    simp only [Gh.sstep, getSS, hq, ite_false]; rfl
  simp only [STEP, sem_seq]
  rw [hp, hs]
  clear hp hs hdig
  generalize digit k (r rm) (2 * (r rq - 1) + r ra) = d
  simp only [sem_ifz, sem_clr, update_self]
  have e4 : d / 4 = d / 2 / 2 := by omega
  by_cases hm : d / 2 % 2 = 0
  · rw [ite_eq_left hm, sem_LEFT _ (by simp [update_apply, h9]) (by simp [update_apply])]
    rw [ite_eq_right (show ¬ (d / 2 % 2 = 1) by omega)]
    simp only [setSS]
    try dsimp only
    regs
  · rw [ite_eq_right hm, sem_RIGHT _ (by simp [update_apply, h9]) (by simp [update_apply])]
    rw [ite_eq_left (show d / 2 % 2 = 1 by omega)]
    simp only [setSS]
    try dsimp only
    regs

/-! ## Simulating one machine for `t` steps -/

def SIMLOOP : Stmt := .rep rtc (.ifz rq SK STEP)

theorem StepClear.setSS {r : Regs} (h : StepClear r) (s : Gh.SS) (n : ℕ) :
    StepClear (update (setSS r s) rtc n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only [StepClear, setSS, update_apply, reduceIte, Nat.reduceEqDiff]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

set_option maxHeartbeats 1000000 in
theorem sem_SIMLOOP (k : ℕ) (r : Regs) (hc : StepClear r) (hB : r rB = Bk k) (n : ℕ)
    (s : Gh.SS) : sem SIMLOOP (update (setSS r s) rtc n) =
      update (setSS r ((Gh.sstep k (r rm))^[n] s)) rtc 0 := by
  have := sem_rep_eq (x := rtc) (b := .ifz rq SK STEP)
    (fun n s => update (setSS r s) rtc n) (Gh.sstep k (r rm)) (fun n a => by simp)
    (fun n s => by
      have hF : update (update (setSS r s) rtc (n + 1)) rtc n = update (setSS r s) rtc n := by
        simp
      rw [hF]
      simp only [sem_ifz]
      have hq : update (setSS r s) rtc n rq = s.q := by simp [setSS, update_apply]
      rw [hq]
      by_cases h0 : s.q = 0
      · rw [ite_eq_left h0]
        simp only [SK, sem_skip, Gh.sstep, h0, ite_true]
      · rw [ite_eq_right h0, sem_STEP k _ (hc.setSS s n) (by simp [setSS, update_apply, hB])
          (by rw [hq]; exact h0)]
        have hg : getSS (update (setSS r s) rtc n) = s := by
          simp only [getSS, setSS, update_apply, reduceIte, Nat.reduceEqDiff]
        have hm : update (setSS r s) rtc n rm = r rm := by simp [setSS, update_apply]
        rw [hg, hm]
        simp only [setSS]
        regs)
    n s
  exact this

def SIM : Stmt := .seq (.ifz rx SK (.inc rq)) (.seq (mov rtc rt) SIMLOOP)

/-- Simulation registers are zero. -/
def SimClear (r : Regs) : Prop :=
  r rq = 0 ∧ r rL = 0 ∧ r ra = 0 ∧ r rR = 0 ∧ r rcnt = 0 ∧ r rtc = 0

set_option maxHeartbeats 1000000 in
theorem sem_SIM (r : Regs) (hc : StepClear r) (hs : SimClear r) (hB : r rB = Bk (r rx)) :
    sem SIM r = setSS r ((Gh.sstep (r rx) (r rm))^[r rt] (Gh.sinit (r rx))) := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
  have e1 : sem (.ifz rx SK (.inc rq)) r = setSS r (Gh.sinit (r rx)) := by
    simp only [sem_ifz, SK, sem_skip, sem_inc, setSS, Gh.sinit]
    by_cases h : r rx = 0
    · rw [ite_eq_left h]; simp only [h, lt_irrefl, ite_false]; regs
    · rw [ite_eq_right h]; simp only [show 0 < r rx by omega, ite_true]; regs
  simp only [SIM, sem_seq]
  rw [e1, sem_mov (by decide)]
  have e2 : setSS r (Gh.sinit (r rx)) rt = r rt := by simp [setSS, update_apply]
  rw [e2, sem_SIMLOOP (r rx) r hc hB]
  simp only [setSS]
  regs

def UPD : Stmt :=
  .seq (mov rd1 rcnt) (.seq (sub rd1 ry rtmp) (.seq (.ifz rd1 SK (mov ry rcnt)) (.clr rd1)))

theorem sem_UPD (r : Regs) (hd : r rd1 = 0) (ht : r rtmp = 0) :
    sem UPD r = update r ry (max (r ry) (r rcnt)) := by
  simp only [UPD, sem_seq, sem_ifz, sem_clr, SK, sem_skip]
  rw [sem_mov (by decide), sem_sub (by decide) (by decide) (by decide) _ (by simp [update_apply, ht])]
  simp only [update_apply, reduceIte, Nat.reduceEqDiff]
  split_ifs with h
  · regs
  · rw [sem_mov (by decide)]; regs

def CLRS : Stmt := .seq (.clr rq) (.seq (.clr rL) (.seq (.clr ra) (.seq (.clr rR) (.clr rcnt))))

def BODYM : Stmt := .seq SIM (.seq (.ifz rq UPD SK) (.seq (.inc rm) CLRS))

set_option maxHeartbeats 1000000 in
theorem sem_BODYM (r : Regs) (hc : StepClear r) (hs : SimClear r) (hB : r rB = Bk (r rx))
    (hd : r rd1 = 0) : sem BODYM r =
      update (update r ry (max (r ry) (Gh.val (r rx) (r rm) (r rt)))) rm (r rm + 1) := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
  have h9 := hc.2.2.2.2.2.2.2.2
  simp only [BODYM, sem_seq, Gh.val]
  rw [sem_SIM r hc ⟨s1, s2, s3, s4, s5, s6⟩ hB]
  generalize (Gh.sstep (r rx) (r rm))^[r rt] (Gh.sinit (r rx)) = s
  simp only [sem_ifz]
  have hq : setSS r s rq = s.q := by simp [setSS, update_apply]
  rw [hq]
  by_cases h0 : s.q = 0
  · rw [ite_eq_left h0, ite_eq_left h0, sem_UPD _ (by simp [setSS, update_apply, hd])
      (by simp [setSS, update_apply, h9])]
    simp only [CLRS, sem_seq, sem_clr, sem_inc, setSS]
    regs
  · rw [ite_eq_right h0, ite_eq_right h0]
    simp only [SK, sem_skip, CLRS, sem_seq, sem_clr, sem_inc, setSS, Nat.max_zero]
    regs

/-! ## The approximation `gh` -/

def MLOOP : Stmt := .rep rMc BODYM

def mF (k t : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1, max p.2 (Gh.val k p.1 t))

theorem mF_iter (k t : ℕ) : ∀ n,
    (mF k t)^[n] (0, 0) = (n, (List.range n).foldl (fun b m => max b (Gh.val k m t)) 0)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', mF_iter k t n]
    simp [mF, List.range_succ, List.foldl_append]

theorem sem_MLOOP (r : Regs) (hc : StepClear r) (hs : SimClear r) (hB : r rB = Bk (r rx))
    (hd : r rd1 = 0) (n : ℕ) :
    sem MLOOP (update (update (update r rMc n) rm 0) ry 0) =
      update (update (update r rMc 0) rm n)
        ry ((List.range n).foldl (fun b m => max b (Gh.val (r rx) m (r rt))) 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
  have := sem_rep_eq (x := rMc) (b := BODYM)
    (fun n (p : ℕ × ℕ) => update (update (update r rMc n) rm p.1) ry p.2) (mF (r rx) (r rt))
    (fun n a => by simp)
    (fun n p => by
      rw [show update (update (update (update r rMc (n + 1)) rm p.1) ry p.2) rMc n =
        update (update (update r rMc n) rm p.1) ry p.2 by regs]
      rw [sem_BODYM _ (by simp only [StepClear, update_apply, reduceIte, Nat.reduceEqDiff]; tauto)
        (by simp only [SimClear, update_apply, reduceIte, Nat.reduceEqDiff]; tauto)
        (by simp only [update_apply, reduceIte, Nat.reduceEqDiff]; exact hB)
        (by simp only [update_apply, reduceIte, Nat.reduceEqDiff]; exact hd)]
      simp only [mF, update_apply, reduceIte, Nat.reduceEqDiff]
      regs)
    n (0, 0)
  unfold MLOOP
  rw [show update (update (update r rMc n) rm 0) ry 0 = (fun n (p : ℕ × ℕ) =>
    update (update (update r rMc n) rm p.1) ry p.2) n (0, 0) from rfl, this, mF_iter]

/-- `Mc := Mc * B` (temporary `tmp`). -/
def MULB : Stmt := .seq (mov rtmp rMc) (.seq (.clr rMc) (.rep rtmp (.add rMc rB)))

theorem sem_MULB (r : Regs) (ht : r rtmp = 0) : sem MULB r = update r rMc (r rMc * r rB) := by
  simp only [MULB, sem_seq, sem_clr]
  rw [sem_mov (by decide)]
  have := sem_rep_eq (x := rtmp) (b := .add rMc rB)
    (fun n v => update (update r rtmp n) rMc v) (fun v => v + r rB) (fun n a => by simp)
    (fun n v => by simp only [sem_add]; regs) (r rMc) 0
  rw [show update (update r rtmp (r rMc)) rMc 0 = update (update r rtmp (r rMc)) rMc 0 from rfl]
  rw [show update (update r rtmp (r rMc)) rMc 0 =
    (fun n v => update (update r rtmp n) rMc v) (r rMc) 0 from rfl, this]
  have hit : ∀ n v, (fun v => v + r rB)^[n] v = v + n * r rB := by
    intro n; induction n with
    | zero => simp
    | succ n ih => intro v; rw [Function.iterate_succ_apply', ih]; ring
  rw [hit]
  regs

/-- `Mc := Mc * B ^ d1`, `d1 := 0`. -/
def POW : Stmt := .rep rd1 MULB

theorem sem_POW (r : Regs) (ht : r rtmp = 0) (n v : ℕ) :
    sem POW (update (update r rd1 n) rMc v) = update (update r rd1 0) rMc (v * r rB ^ n) := by
  have := sem_rep_eq (x := rd1) (b := MULB)
    (fun n v => update (update r rd1 n) rMc v) (fun v => v * r rB) (fun n a => by simp)
    (fun n v => by
      rw [sem_MULB _ (by simp [update_apply, ht])]
      regs)
    n v
  unfold POW
  rw [this]
  have hit : ∀ n v, (fun v => v * r rB)^[n] v = v * r rB ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => intro v; rw [Function.iterate_succ_apply', ih, pow_succ]; ring
  rw [hit]

def GHA : Stmt :=
  .seq (mov rB rx) (.seq (.inc rB) (.seq (mov rtmp rB) (.seq (.add rB rtmp) (.seq (.add rB rtmp)
  (.seq (.add rB rtmp) (.clr rtmp))))))

def GHB : Stmt := .seq (.clr rMc) (.seq (.inc rMc) (.seq (mov rd1 rx) (.add rd1 rx)))

def GH : Stmt := .seq GHA (.seq GHB (.seq POW (.seq MLOOP (.seq (.clr rm) (.clr rB)))))

/-- Scratch registers of `GH` are zero. -/
def GClear (r : Regs) : Prop :=
  StepClear r ∧ SimClear r ∧ r rB = 0 ∧ r rMc = 0 ∧ r rm = 0 ∧ r ry = 0 ∧ r rd1 = 0

set_option maxHeartbeats 1000000 in
theorem sem_GH (r : Regs) (hg : GClear r) : sem GH r = update r ry (Gh.gh (r rt) (r rx)) := by
  obtain ⟨hc, hs, hB, hMc, hm, hy, hd⟩ := hg
  have h9 := hc.2.2.2.2.2.2.2.2
  set r1 := update r rB (Bk (r rx)) with hr1
  have e1 : sem GHA r = r1 := by
    simp only [GHA, sem_seq, sem_inc, sem_add, sem_clr]
    rw [sem_mov (by decide), sem_mov (by decide)]
    simp only [hr1, Bk]
    regs
  have e2 : sem GHB r1 = update (update r1 rd1 (2 * r rx)) rMc 1 := by
    simp only [GHB, sem_seq, sem_inc, sem_add, sem_clr]
    rw [sem_mov (by decide)]
    simp only [hr1]
    regs
  have hc1 : StepClear r1 := by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hc
    simp only [StepClear, hr1, update_apply, reduceIte, Nat.reduceEqDiff]
    exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  have hs1 : SimClear r1 := by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hs
    simp only [SimClear, hr1, update_apply, reduceIte, Nat.reduceEqDiff]
    exact ⟨g1, g2, g3, g4, g5, g6⟩
  have hB1 : r1 rB = Bk (r1 rx) := by simp [hr1, update_apply]
  have hx1 : r1 rx = r rx := by simp [hr1, update_apply]
  have ht1 : r1 rt = r rt := by simp [hr1, update_apply]
  have e3 : sem POW (update (update r1 rd1 (2 * r rx)) rMc 1) =
      update (update (update r1 rMc (Bk (r rx) ^ (2 * r rx))) rm 0) ry 0 := by
    rw [sem_POW r1 (by simp [hr1, update_apply, h9])]
    rw [show r1 rB = Bk (r rx) by simp [hr1, update_apply]]
    simp only [hr1, one_mul]
    regs
  have e4 := sem_MLOOP r1 hc1 hs1 hB1 (by simp [hr1, update_apply, hd]) (Bk (r rx) ^ (2 * r rx))
  rw [hx1, ht1] at e4
  simp only [GH, sem_seq]
  rw [e1, e2, e3, e4]
  simp only [sem_clr, Gh.gh, hr1]
  regs

/-! ## The chain loop -/

def BODY : Stmt :=
  .seq GH (.seq (.ifz rph (.seq (mov rx ry) (.seq (.dec rc) (.ifz rc (.clr rw) SK)))
    (.seq (.clr rph) (.seq (mov rc ry) (.ifz ry (.seq (.clr rx) (.clr rw)) SK)))) (.clr ry))

def setCS (r : Regs) (s : Gh.CS) : Regs :=
  update (update (update (update r rx s.x) rc s.c) rph s.ph) rw s.w

theorem GClear.setCS {r : Regs} (h : GClear r) (s : Gh.CS) (n : ℕ) :
    GClear (update (setCS r s) rlc n) := by
  obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩, ⟨s1, s2, s3, s4, s5, s6⟩, a1, a2, a3, a4, a5⟩ := h
  simp only [GClear, StepClear, SimClear, setCS, update_apply, reduceIte, Nat.reduceEqDiff]
  exact ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩, ⟨s1, s2, s3, s4, s5, s6⟩, a1, a2, a3, a4, a5⟩

set_option maxHeartbeats 1000000 in
theorem sem_CBODY (r : Regs) (hg : GClear r) (s : Gh.CS) (n : ℕ) :
    sem (.ifz rw SK BODY) (update (setCS r s) rlc n) =
      update (setCS r (Gh.cstep (r rt) s)) rlc n := by
  have hy : r ry = 0 := hg.2.2.2.2.2.1
  simp only [sem_ifz]
  have hw : update (setCS r s) rlc n rw = s.w := by simp [setCS, update_apply]
  rw [hw]
  by_cases h0 : s.w = 0
  · rw [ite_eq_left h0]; simp only [SK, sem_skip, Gh.cstep, h0, ite_true]
  · rw [ite_eq_right h0]
    simp only [BODY, sem_seq]
    rw [sem_GH _ (hg.setCS s n)]
    have hx : update (setCS r s) rlc n rx = s.x := by simp [setCS, update_apply]
    have ht : update (setCS r s) rlc n rt = r rt := by simp [setCS, update_apply]
    rw [hx, ht]
    simp only [Gh.cstep, h0, ite_false]
    generalize Gh.gh (r rt) s.x = g
    simp only [sem_ifz, sem_seq, sem_clr, sem_dec, SK, sem_skip]
    have hph : update (update (setCS r s) rlc n) ry g rph = s.ph := by
      simp [setCS, update_apply]
    rw [hph]
    by_cases hp : s.ph = 0
    · simp only [hp, ite_true, ne_eq, not_true_eq_false, ite_false]
      rw [sem_mov (by decide)]
      simp only [update_apply, reduceIte, Nat.reduceEqDiff, setCS]
      split_ifs <;> regs
    · simp only [hp, ite_false, ne_eq, not_false_eq_true, ite_true]
      rw [sem_mov (by decide)]
      simp only [update_apply, reduceIte, Nat.reduceEqDiff, setCS]
      split_ifs <;> regs

def CLOOP : Stmt := .rep rlc (.ifz rw SK BODY)

theorem sem_CLOOP (r : Regs) (hg : GClear r) (n : ℕ) (s : Gh.CS) :
    sem CLOOP (update (setCS r s) rlc n) = update (setCS r ((Gh.cstep (r rt))^[n] s)) rlc 0 := by
  have := sem_rep_eq (x := rlc) (b := .ifz rw SK BODY)
    (fun n s => update (setCS r s) rlc n) (Gh.cstep (r rt)) (fun n a => by simp)
    (fun n s => by
      rw [show update (update (setCS r s) rlc (n + 1)) rlc n = update (setCS r s) rlc n by simp]
      exact sem_CBODY r hg s n)
    n s
  exact this

/-! ## One round -/

def CHAIN : Stmt :=
  .seq (mov rx rN) (.seq (.clr rc) (.seq (.clr rph) (.seq (.inc rph) (.seq (.clr rw) (.seq (.inc rw)
  (.seq (mov rlc rt) (.seq (.inc rlc) CLOOP)))))))

def FLAG : Stmt :=
  .seq (mov rd1 rx) (.seq (sub rd1 rprev rtmp) (.seq (mov rh1 rprev) (.seq (sub rh1 rx rtmp)
  (.seq (.add rd1 rh1) (.seq (.clr rh1) (.seq (.ifz rd1 SK (.inc rf)) (.clr rd1)))))))

def TAIL : Stmt :=
  .seq (mov rprev rx) (.seq (.inc rt) (.seq (.clr rx) (.seq (.clr rc) (.seq (.clr rph) (.clr rw)))))

def ROUND : Stmt := .seq CHAIN (.seq FLAG TAIL)

/-- Register file at the start of a round. -/
def canon (N t p : ℕ) : Regs := update (update (update (fun _ => 0) rN N) rt t) rprev p

theorem GClear_canon (N t p : ℕ) : GClear (canon N t p) := by
  simp only [GClear, StepClear, SimClear, canon, update_apply, reduceIte, Nat.reduceEqDiff]
  tauto

set_option maxHeartbeats 2000000 in
theorem sem_ROUND (N t p : ℕ) :
    sem ROUND (canon N t p) =
      update (canon N (t + 1) (Gh.V t N)) rf (if Gh.V t N = p then 0 else 1) := by
  have e1 : sem (.seq (mov rx rN) (.seq (.clr rc) (.seq (.clr rph) (.seq (.inc rph)
      (.seq (.clr rw) (.seq (.inc rw) (.seq (mov rlc rt) (.inc rlc)))))))) (canon N t p) =
      update (setCS (canon N t p) ⟨N, 0, 1, 1⟩) rlc (t + 1) := by
    simp only [sem_seq, sem_inc, sem_clr]
    rw [sem_mov (by decide), sem_mov (by decide)]
    simp only [setCS, canon]
    regs
  have hc : CHAIN = .seq (mov rx rN) (.seq (.clr rc) (.seq (.clr rph) (.seq (.inc rph)
      (.seq (.clr rw) (.seq (.inc rw) (.seq (mov rlc rt) (.seq (.inc rlc) CLOOP))))))) := rfl
  have e2 : sem CHAIN (canon N t p) =
      update (setCS (canon N t p) ((Gh.cstep t)^[t + 1] ⟨N, 0, 1, 1⟩)) rlc 0 := by
    have : sem CHAIN (canon N t p) = sem CLOOP (update (setCS (canon N t p) ⟨N, 0, 1, 1⟩) rlc (t + 1)) := by
      rw [← e1]; rfl
    rw [this, sem_CLOOP _ (GClear_canon N t p)]
    simp [canon, update_apply]
  simp only [ROUND, sem_seq]
  rw [e2]
  have hV : ((Gh.cstep t)^[t + 1] ⟨N, 0, 1, 1⟩).x = Gh.V t N := rfl
  generalize (Gh.cstep t)^[t + 1] ⟨N, 0, 1, 1⟩ = S at hV
  rw [← hV]
  clear hV e1 e2 hc
  simp only [FLAG, TAIL, sem_seq, sem_add, sem_clr, sem_ifz, sem_inc, SK, sem_skip]
  rw [sem_mov (x := rd1) (y := rx) (by decide)]
  rw [sem_sub (x := rd1) (y := rprev) (t := rtmp) (by decide) (by decide) (by decide) _
    (by simp [setCS, canon, update_apply])]
  rw [sem_mov (x := rh1) (y := rprev) (by decide)]
  rw [sem_sub (x := rh1) (y := rx) (t := rtmp) (by decide) (by decide) (by decide) _
    (by simp [setCS, canon, update_apply])]
  simp only [setCS, canon, update_apply, reduceIte, Nat.reduceEqDiff]
  by_cases h : S.x = p
  · subst h
    simp only [Nat.sub_self, add_zero, ite_true]
    rw [sem_mov (by decide)]
    regs
  · rw [ite_eq_right (by omega), ite_eq_right h, sem_mov (by decide)]
    regs

end BP
end BBB
