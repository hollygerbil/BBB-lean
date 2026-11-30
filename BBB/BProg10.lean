import BBB.SLMacro2
import BBB.Gh
import BBB.BProg

/-!
# The specialised beeper, version 10 (= version 9 without register `tmp`, shorter `FT`)

Changes against `BP5`: `divmod` without `skip` (a `nop` instead), one tape move `LEFT` plus a
conditional swap of `L` and `R` instead of the mirrored `LEFT`/`RIGHT`, no redundant `clr L`
after `half`, and `PRE` computes `2 q + a - 1` with one operation less.
Version 9: `PRE` moves `q` and `a` into `idx` (`mv` instead of `add`), so `DEC` needs no
`clr q` and `LEFT` no `clr a`.
Version 10: the temporary `tmp` is register `dq` (21), which is zero whenever `tmp` was
used, so register 23 is gone; `FT` computes the flag by `mv tc prev; ifzD tc SK (inc f)`.
`INIT` with this `POW` is `IPS.INIT` in `IPSmall.lean`.

Registers: `N 0, t 1, prev 2, f 3, x 4, c 5, ph 6, w 7, y 8, B 9, Mc 10, m 11, q 12, L 13,
a 14, R 15, cnt 16, tc 17 (= d1), idx 18 (= mvb), dv 19, rr 20, dq 21 (= h1), e 22 (= wb),
tmp 23, lc 24`. `skip` uses register `N`.
-/

namespace BBB
namespace BP10

open St Function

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
local notation "rtmp" => (21 : ℕ)
local notation "rlc" => (24 : ℕ)

def SK : St := .nop

/-! ## Digit extraction -/

/-- `divmod` with `nop` in place of `skip`. -/
def divmodN (u B q e w : ℕ) : St :=
  .seq (.add e B) (.seq (.rep u (.seq (.dec e) (.seq (.inc w)
    (.ifz e (.seq (.inc q) (.seq (.clr w) (.add e B))) .nop)))) (.clr e))

set_option maxHeartbeats 4000000 in
theorem sem_divmodN {u B q e w : ℕ} (h : [u, B, q, e, w].Nodup) (r : Regs)
    (hB : 0 < r B) (hq : r q = 0) (he : r e = 0) (hw : r w = 0) :
    sem (divmodN u B q e w) r =
      update (update (update r u 0) q (r u / r B)) w (r u % r B) := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at h
  obtain ⟨⟨huB, huq, hue, huw⟩, ⟨hBq, hBe, hBw⟩, ⟨hqe, hqw⟩, hew⟩ := h
  have e1 : sem (.add e B) r = (fun n (p : ℕ × ℕ × ℕ) =>
      update (update (update (update r u n) q p.1) e p.2.1) w p.2.2) (r u) (0, r B, 0) := by
    simp only [sem_add]; regs
  have hloop := sem_rep_eq (x := u)
    (b := .seq (.dec e) (.seq (.inc w)
      (.ifz e (.seq (.inc q) (.seq (.clr w) (.add e B))) .nop)))
    (fun n (p : ℕ × ℕ × ℕ) => update (update (update (update r u n) q p.1) e p.2.1) w p.2.2)
    (dmF (r B))
    (fun n a => by simp [update_of_ne hue, update_of_ne huq, update_of_ne huw])
    (fun n p => by
      simp only [sem_seq, sem_dec, sem_inc, sem_ifz, sem_nop, sem_clr, sem_add, dmF]
      by_cases hp : p.2.1 - 1 = 0
      · simp only [update_apply, ite_true, hp, ite_eq_right (Ne.symm hqe), ite_eq_right hqw,
          ite_eq_right (Ne.symm hew)]
        regs
      · simp only [update_apply, hp, ite_false, ite_eq_right hew]; regs)
    (r u) (0, r B, 0)
  show sem (.clr e) (sem (.rep u _) (sem (.add e B) r)) = _
  rw [e1, hloop, dmF_iter hB]
  simp only [sem_clr]
  have := Nat.mod_lt (r u) hB
  regs

def DIG : St := .rep ridx (.seq (.clr rrr) (.seq (divmodN rdv rB rdq re rrr) (.mv rdv rdq)))

theorem sem_DIG (r : Regs) (hB : 0 < r rB) (hdq : r rdq = 0) (he : r re = 0) (n : ℕ) :
    sem DIG (update r ridx (n + 1)) =
      update (update (update r ridx 0) rdv (r rdv / r rB ^ (n + 1)))
        rrr (r rdv / r rB ^ n % r rB) := by
  have := sem_rep_eq (x := ridx)
    (b := .seq (.clr rrr) (.seq (divmodN rdv rB rdq re rrr) (.mv rdv rdq)))
    (fun n (p : ℕ × ℕ) => update (update (update r ridx n) rdv p.1) rrr p.2) (BP.digF (r rB))
    (fun n a => by simp)
    (fun n p => by
      simp only [sem_seq, sem_clr, sem_mv]
      rw [sem_divmodN (by decide) _ (by simp [hB])
        (by simp [hdq]) (by simp [he]) (by simp [update_apply])]
      simp only [BP.digF]
      regs)
    (n + 1) (r rdv, r rrr)
  unfold DIG
  rw [show update r ridx (n + 1) = (fun n (p : ℕ × ℕ) =>
      update (update (update r ridx n) rdv p.1) rrr p.2) (n + 1) (r rdv, r rrr) by regs,
    this, BP.digF_iter]

/-! ## One simulation step -/

/-- Move: push `e` onto `R`, pop `a` from `L` (`half` leaves `L = 0`). -/
def LEFT : St :=
  .seq (dbl rR rtmp) (.seq (.mv rR re) (.seq (half rL rdq ra) (.mv rL rdq)))

/-- Swap `L` and `R` (temporary `tmp`, zero on entry). -/
def SWAP : St := .seq (.mv rtmp rL) (.seq (.mv rL rR) (.mv rR rtmp))

theorem sem_LEFT (r : Regs) (htmp : r rtmp = 0) (hh : r rdq = 0) (ha : r ra = 0) :
    sem LEFT r = update (update (update (update r rR (2 * r rR + r re)) re 0) rL (r rL / 2))
      ra (r rL % 2) := by
  simp only [LEFT, sem_seq, sem_mv]
  rw [sem_dbl (by decide) _ htmp, sem_half (by decide) (by decide) (by decide) _
    (by simp [hh]) (by simp [update_apply, ha])]
  regs

theorem sem_SWAP (r : Regs) (htmp : r rtmp = 0) :
    sem SWAP r = update (update r rL (r rR)) rR (r rL) := by
  simp only [SWAP, sem_seq, sem_mv]
  regs

/-- The move in either direction: `idx = 0` left, otherwise right (by swapping around `LEFT`). -/
def MOVE : St := .seq (.ifz ridx SK SWAP) (.seq LEFT (.ifzD ridx SK SWAP))

def PRE : St :=
  .seq (.inc rcnt) (.seq (.add rdv rm) (.seq (.mv ridx rq)
  (.seq (dbl ridx rtmp) (.seq (.mv ridx ra) (.dec ridx)))))

theorem sem_PRE (r : Regs) (htmp : r rtmp = 0) (hdv : r rdv = 0) (hidx : r ridx = 0)
    (hq : r rq ≠ 0) :
    sem PRE r = update (update (update (update (update r rcnt (r rcnt + 1)) rdv (r rm)) rq 0)
      ra 0) ridx (2 * (r rq - 1) + r ra + 1) := by
  simp only [PRE, sem_seq, sem_inc, sem_dec, sem_add, sem_mv]
  rw [sem_dbl (by decide) _ (by simp [htmp])]
  have : 2 * r rq + r ra - 1 = 2 * (r rq - 1) + r ra + 1 := by omega
  regs

def DEC : St :=
  .seq (.clr rdv) (.seq (half rrr rdq re) (half rdq rq ridx))

theorem sem_DEC (r : Regs) (hh : r rdq = 0) (hw : r re = 0) (hm : r ridx = 0) (hq : r rq = 0) :
    sem DEC r = update (update (update (update (update (update r rdv 0) rrr 0) rdq 0) re
      (r rrr % 2)) rq (r rrr / 2 / 2)) ridx (r rrr / 2 % 2) := by
  simp only [DEC, sem_seq, sem_clr]
  rw [sem_half (u := rrr) (h := rdq) (b := re) (by decide) (by decide) (by decide) _
    (by simp [hh]) (by simp [hw])]
  rw [sem_half (u := rdq) (h := rq) (b := ridx) (by decide) (by decide) (by decide) _
    (by simp [update_apply, hq]) (by simp [hm])]
  regs

def STEP : St := .seq PRE (.seq DIG (.seq DEC MOVE))

def setSS (r : Regs) (s : Gh.SS) : Regs :=
  update (update (update (update (update r rq s.q) rL s.L) ra s.a) rR s.R) rcnt s.cnt

def getSS (r : Regs) : Gh.SS := ⟨r rq, r rL, r ra, r rR, r rcnt⟩

def StepClear (r : Regs) : Prop :=
  r ridx = 0 ∧ r rdv = 0 ∧ r rrr = 0 ∧ r rdq = 0 ∧ r re = 0 ∧ r rtmp = 0

theorem sem_STEP_pre (r : Regs) (hc : StepClear r) (hB0 : 0 < r rB) (hq : r rq ≠ 0) :
    sem DEC (sem DIG (sem PRE r)) =
      (fun d => update (update (update (update (update (update (update (update
        r rcnt (r rcnt + 1)) ra 0) rdv 0) rrr 0) rdq 0) re (d % 2)) rq (d / 2 / 2)) ridx
        (d / 2 % 2)) (r rm / r rB ^ (2 * (r rq - 1) + r ra) % r rB) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  rw [sem_PRE r h6 h2 h1 hq, sem_DIG _ (by simp [hB0]) (by simp [h4])
    (by simp [h5])]
  rw [sem_DEC _ (by simp [h4]) (by simp [h5])
    (by simp [update_apply]) (by simp [update_apply])]
  simp only [update_apply]
  regs

set_option maxHeartbeats 2000000 in
theorem sem_STEP (k : ℕ) (r : Regs) (hc : StepClear r) (hB : r rB = Bk k) (hq : r rq ≠ 0) :
    sem STEP r = setSS r (Gh.sstep k (r rm) (getSS r)) := by
  have hB0 : 0 < r rB := by rw [hB]; simp [Bk]
  have hdig : r rm / r rB ^ (2 * (r rq - 1) + r ra) % r rB =
      digit k (r rm) (2 * (r rq - 1) + r ra) := by rw [hB]; rfl
  have hp := sem_STEP_pre r hc hB0 hq
  rw [hdig] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  have hs : Gh.sstep k (r rm) (getSS r) =
      if digit k (r rm) (2 * (r rq - 1) + r ra) / 2 % 2 = 1 then
      ⟨digit k (r rm) (2 * (r rq - 1) + r ra) / 4,
        2 * r rL + digit k (r rm) (2 * (r rq - 1) + r ra) % 2, r rR % 2, r rR / 2, r rcnt + 1⟩
      else ⟨digit k (r rm) (2 * (r rq - 1) + r ra) / 4, r rL / 2, r rL % 2,
        2 * r rR + digit k (r rm) (2 * (r rq - 1) + r ra) % 2, r rcnt + 1⟩ := by
    simp only [Gh.sstep, getSS, hq, ite_false]; rfl
  simp only [STEP, MOVE, sem_seq]
  rw [hp, hs]
  clear hp hs hdig
  generalize digit k (r rm) (2 * (r rq - 1) + r ra) = d
  simp only [sem_ifzD, sem_ifz, SK, sem_nop, update_self]
  have e4 : d / 4 = d / 2 / 2 := by omega
  by_cases hm : d / 2 % 2 = 0
  · rw [ite_eq_left hm, sem_LEFT _ (by simp [h6]) (by simp [update_apply]) (by simp [update_apply])]
    rw [if_pos (by simp [update_apply]; omega)]
    rw [ite_eq_right (show ¬ (d / 2 % 2 = 1) by omega)]
    simp only [setSS]
    regs
  · rw [ite_eq_right hm, sem_SWAP _ (by simp [h6])]
    rw [sem_LEFT _ (by simp [update_apply, h6]) (by simp [update_apply])
      (by simp [update_apply])]
    rw [if_neg (by simp [update_apply]; omega)]
    rw [sem_SWAP _ (by simp [update_apply, h6])]
    rw [ite_eq_left (show d / 2 % 2 = 1 by omega)]
    simp only [setSS]
    regs

/-! ## Simulating one machine -/

def SIMLOOP : St := .rep rtc (.ifz rq SK STEP)

theorem StepClear.setSS {r : Regs} (h : StepClear r) (s : Gh.SS) (n : ℕ) :
    StepClear (update (setSS r s) rtc n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [StepClear, update_apply, reduceIte, Nat.reduceEqDiff]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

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
      have hq : update (setSS r s) rtc n rq = s.q := by simp [setSS]
      rw [hq]
      by_cases h0 : s.q = 0
      · rw [ite_eq_left h0]
        simp only [SK, sem_nop, Gh.sstep, h0, ite_true]
      · rw [ite_eq_right h0, sem_STEP k _ (hc.setSS s n) (by simp [setSS, hB])
          (by rw [hq]; exact h0)]
        have hg : getSS (update (setSS r s) rtc n) = s := by
          simp only [getSS, setSS, update_apply, reduceIte, Nat.reduceEqDiff]
        have hm : update (setSS r s) rtc n rm = r rm := by simp [setSS]
        rw [hg, hm]
        simp only [setSS]
        regs)
    n s
  exact this

def SIM : St := .seq (.ifz rx SK (.inc rq)) (.seq (.add rtc rt) SIMLOOP)

def SimClear (r : Regs) : Prop :=
  r rq = 0 ∧ r rL = 0 ∧ r ra = 0 ∧ r rR = 0 ∧ r rcnt = 0 ∧ r rtc = 0

set_option maxHeartbeats 1000000 in
theorem sem_SIM (r : Regs) (hc : StepClear r) (hs : SimClear r) (hB : r rB = Bk (r rx)) :
    sem SIM r = setSS r ((Gh.sstep (r rx) (r rm))^[r rt] (Gh.sinit (r rx))) := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
  have e1 : sem (.ifz rx SK (.inc rq)) r = setSS r (Gh.sinit (r rx)) := by
    simp only [sem_ifz, SK, sem_nop, sem_inc, setSS, Gh.sinit]
    by_cases h : r rx = 0
    · rw [ite_eq_left h]; simp only [h, lt_irrefl, ite_false]; regs
    · rw [ite_eq_right h]; simp only [show 0 < r rx by omega, ite_true]; regs
  simp only [SIM, sem_seq, sem_add]
  rw [e1]
  have e2 : setSS r (Gh.sinit (r rx)) rt = r rt := by simp [setSS]
  have e3 : setSS r (Gh.sinit (r rx)) rtc = 0 := by simp [setSS, s6]
  rw [e2, e3, zero_add, sem_SIMLOOP (r rx) r hc hB]
  simp only [setSS]
  regs

/-- `y := max y cnt`, `cnt := 0` (`tc` zero on entry). -/
def UPD : St := .seq (.add rtc ry) (.seq (.rep rcnt (.ifz rtc (.inc ry) (.dec rtc))) (.clr rtc))

def updF (p : ℕ × ℕ) : ℕ × ℕ := if p.2 = 0 then (p.1 + 1, 0) else (p.1, p.2 - 1)

theorem updF_iter : ∀ n y c, updF^[n] (y, c) = (y + (n - c), c - n)
  | 0, y, c => by simp
  | n + 1, y, c => by
    rw [Function.iterate_succ_apply', updF_iter n y c]
    simp only [updF]
    split_ifs with h <;> (ext <;> simp) <;> omega

theorem sem_UPD (r : Regs) (hd : r rtc = 0) :
    sem UPD r = update (update r ry (max (r ry) (r rcnt))) rcnt 0 := by
  have := sem_rep_eq (x := rcnt) (b := .ifz rtc (.inc ry) (.dec rtc))
    (fun n (p : ℕ × ℕ) => update (update (update r rcnt n) ry p.1) rtc p.2) updF
    (fun n a => by simp)
    (fun n p => by
      simp only [sem_ifz, sem_inc, sem_dec, updF]
      by_cases hp : p.2 = 0
      · simp only [update_apply, reduceIte, Nat.reduceEqDiff, hp, ite_true]; regs
      · simp only [update_apply, reduceIte, Nat.reduceEqDiff, hp, ite_false]; regs)
    (r rcnt) (r ry, r ry)
  simp only [UPD, sem_seq, sem_add, sem_clr]
  rw [show update r rtc (r rtc + r ry) = (fun n (p : ℕ × ℕ) =>
      update (update (update r rcnt n) ry p.1) rtc p.2) (r rcnt) (r ry, r ry) by regs, this,
    updF_iter]
  simp only
  have h1 : r ry + (r rcnt - r ry) = max (r ry) (r rcnt) := by omega
  rw [h1]
  regs

def CLRS : St := .seq (.clr rq) (.seq (.clr rL) (.seq (.clr ra) (.seq (.clr rR) (.clr rcnt))))

def BODYM : St := .seq SIM (.seq (.ifz rq UPD SK) (.seq (.inc rm) CLRS))

set_option maxHeartbeats 1000000 in
theorem sem_BODYM (r : Regs) (hc : StepClear r) (hs : SimClear r) (hB : r rB = Bk (r rx)) :
    sem BODYM r =
      update (update r ry (max (r ry) (Gh.val (r rx) (r rm) (r rt)))) rm (r rm + 1) := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
  have h6 := hc.2.2.2.2.2
  simp only [BODYM, sem_seq, Gh.val]
  rw [sem_SIM r hc ⟨s1, s2, s3, s4, s5, s6⟩ hB]
  generalize (Gh.sstep (r rx) (r rm))^[r rt] (Gh.sinit (r rx)) = s
  simp only [sem_ifz]
  have hq : setSS r s rq = s.q := by simp [setSS]
  rw [hq]
  by_cases h0 : s.q = 0
  · rw [ite_eq_left h0, ite_eq_left h0, sem_UPD _ (by simp [setSS, s6])]
    simp only [CLRS, sem_seq, sem_clr, sem_inc, setSS]
    regs
  · rw [ite_eq_right h0, ite_eq_right h0]
    simp only [SK, sem_nop, CLRS, sem_seq, sem_clr, sem_inc, setSS, Nat.max_zero]
    regs

/-! ## The approximation `gh` -/

def MLOOP : St := .rep rMc BODYM

theorem sem_MLOOP (r : Regs) (hc : StepClear r) (hs : SimClear r) (hB : r rB = Bk (r rx))
    (n : ℕ) :
    sem MLOOP (update (update (update r rMc n) rm 0) ry 0) =
      update (update (update r rMc 0) rm n)
        ry ((List.range n).foldl (fun b m => max b (Gh.val (r rx) m (r rt))) 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
  have := sem_rep_eq (x := rMc) (b := BODYM)
    (fun n (p : ℕ × ℕ) => update (update (update r rMc n) rm p.1) ry p.2) (BP.mF (r rx) (r rt))
    (fun n a => by simp)
    (fun n p => by
      rw [show update (update (update (update r rMc (n + 1)) rm p.1) ry p.2) rMc n =
        update (update (update r rMc n) rm p.1) ry p.2 by regs]
      rw [sem_BODYM _ (by simp only [StepClear, update_apply, reduceIte, Nat.reduceEqDiff]; tauto)
        (by simp only [SimClear, update_apply, reduceIte, Nat.reduceEqDiff]; tauto)
        (by simp only [update_apply, reduceIte, Nat.reduceEqDiff]; exact hB)]
      simp only [BP.mF, update_apply, reduceIte, Nat.reduceEqDiff]
      regs)
    n (0, 0)
  unfold MLOOP
  rw [show update (update (update r rMc n) rm 0) ry 0 = (fun n (p : ℕ × ℕ) =>
    update (update (update r rMc n) rm p.1) ry p.2) n (0, 0) from rfl, this, BP.mF_iter]

/-- `Mc := Mc * B` (temporary `tmp`). -/
def MULB : St := .seq (.mv rtmp rMc) (.rep rtmp (.add rMc rB))

theorem sem_MULB (r : Regs) (ht : r rtmp = 0) : sem MULB r = update r rMc (r rMc * r rB) := by
  simp only [MULB, sem_seq, sem_mv]
  have := sem_rep_eq (x := rtmp) (b := .add rMc rB)
    (fun n v => update (update r rtmp n) rMc v) (fun v => v + r rB) (fun n a => by simp)
    (fun n v => by simp only [sem_add]; regs) (r rMc) 0
  rw [show update (update r rMc 0) rtmp (r rtmp + r rMc) =
    (fun n v => update (update r rtmp n) rMc v) (r rMc) 0 by regs, this]
  have hit : ∀ n v, (fun v => v + r rB)^[n] v = v + n * r rB := by
    intro n; induction n with
    | zero => simp
    | succ n ih => intro v; rw [Function.iterate_succ_apply', ih]; ring
  rw [hit]
  regs

def POW : St := .rep rtc MULB

theorem sem_POW (r : Regs) (ht : r rtmp = 0) (n v : ℕ) :
    sem POW (update (update r rtc n) rMc v) = update (update r rtc 0) rMc (v * r rB ^ n) := by
  have := sem_rep_eq (x := rtc) (b := MULB)
    (fun n v => update (update r rtc n) rMc v) (fun v => v * r rB) (fun n a => by simp)
    (fun n v => by
      rw [sem_MULB _ (by simp [ht])]
      regs)
    n v
  unfold POW
  rw [this]
  have hit : ∀ n v, (fun v => v * r rB)^[n] v = v * r rB ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => intro v; rw [Function.iterate_succ_apply', ih, pow_succ]; ring
  rw [hit]

def GHA : St := .seq (.add rB rx) (.seq (.inc rB) (.seq (dbl rB rtmp) (dbl rB rtmp)))

def GHB : St := .seq (.inc rMc) (.seq (.add rtc rx) (.add rtc rx))

def GH : St := .seq GHA (.seq GHB (.seq POW (.seq MLOOP (.seq (.clr rm) (.clr rB)))))

def GClear (r : Regs) : Prop :=
  StepClear r ∧ SimClear r ∧ r rB = 0 ∧ r rMc = 0 ∧ r rm = 0 ∧ r ry = 0

set_option maxHeartbeats 1000000 in
theorem sem_GH (r : Regs) (hg : GClear r) : sem GH r = update r ry (Gh.gh (r rt) (r rx)) := by
  obtain ⟨hc, hs, hB, hMc, hm, hy⟩ := hg
  have h6 := hc.2.2.2.2.2
  have hd := hs.2.2.2.2.2
  set r1 := update r rB (Bk (r rx)) with hr1
  have e1 : sem GHA r = r1 := by
    simp only [GHA, sem_seq, sem_inc, sem_add]
    rw [sem_dbl (x := rB) (t := rtmp) (by decide)
      (update (update r rB (r rB + r rx)) rB (update r rB (r rB + r rx) rB + 1))
      (by simp [h6])]
    rw [sem_dbl (by decide) _ (by simp [h6])]
    simp only [hr1, Bk]
    regs
  have e2 : sem GHB r1 = update (update r1 rtc (2 * r rx)) rMc 1 := by
    simp only [GHB, sem_seq, sem_inc, sem_add]
    simp only [hr1]
    regs
  have hc1 : StepClear r1 := by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hc
    simp only [StepClear, hr1, update_apply, reduceIte, Nat.reduceEqDiff]
    exact ⟨g1, g2, g3, g4, g5, g6⟩
  have hs1 : SimClear r1 := by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hs
    simp only [SimClear, hr1, update_apply, reduceIte, Nat.reduceEqDiff]
    exact ⟨g1, g2, g3, g4, g5, g6⟩
  have hB1 : r1 rB = Bk (r1 rx) := by simp [hr1]
  have hx1 : r1 rx = r rx := by simp [hr1]
  have ht1 : r1 rt = r rt := by simp [hr1]
  have e3 : sem POW (update (update r1 rtc (2 * r rx)) rMc 1) =
      update (update (update r1 rMc (Bk (r rx) ^ (2 * r rx))) rm 0) ry 0 := by
    rw [sem_POW r1 (by simp [hr1, h6])]
    rw [show r1 rB = Bk (r rx) by simp [hr1]]
    simp only [hr1, one_mul]
    regs
  have e4 := sem_MLOOP r1 hc1 hs1 hB1 (Bk (r rx) ^ (2 * r rx))
  rw [hx1, ht1] at e4
  simp only [GH, sem_seq]
  rw [e1, e2, e3, e4]
  simp only [sem_clr, Gh.gh, hr1]
  regs

/-! ## The chain loop -/

def BODY : St :=
  .seq GH (.ifzD rph (.seq (.clr rx) (.seq (.mv rx ry) (.seq (.dec rc) (.ifz rc (.clr rw) SK))))
    (.seq (mov rc ry) (.ifzD ry (.seq (.clr rx) (.clr rw)) SK)))

def setCS (r : Regs) (s : Gh.CS) : Regs :=
  update (update (update (update r rx s.x) rc s.c) rph s.ph) rw s.w

theorem GClear.setCS {r : Regs} (h : GClear r) (s : Gh.CS) (n : ℕ) :
    GClear (update (setCS r s) rlc n) := by
  obtain ⟨⟨g1, g2, g3, g4, g5, g6⟩, ⟨s1, s2, s3, s4, s5, s6⟩, a1, a2, a3, a4⟩ := h
  simp only [GClear, StepClear, SimClear, update_apply, reduceIte, Nat.reduceEqDiff]
  exact ⟨⟨g1, g2, g3, g4, g5, g6⟩, ⟨s1, s2, s3, s4, s5, s6⟩, a1, a2, a3, a4⟩

set_option maxHeartbeats 1000000 in
theorem sem_CBODY (r : Regs) (hg : GClear r) (s : Gh.CS) (n : ℕ) :
    sem (.ifz rw SK BODY) (update (setCS r s) rlc n) =
      update (setCS r (Gh.cstep (r rt) s)) rlc n := by
  have hy : r ry = 0 := hg.2.2.2.2.2
  simp only [sem_ifz]
  have hw : update (setCS r s) rlc n rw = s.w := by simp [setCS]
  rw [hw]
  by_cases h0 : s.w = 0
  · rw [ite_eq_left h0]; simp only [SK, sem_nop, Gh.cstep, h0, ite_true]
  · rw [ite_eq_right h0]
    simp only [BODY, sem_seq]
    rw [sem_GH _ (hg.setCS s n)]
    have hx : update (setCS r s) rlc n rx = s.x := by simp [setCS]
    have ht : update (setCS r s) rlc n rt = r rt := by simp [setCS]
    rw [hx, ht]
    simp only [Gh.cstep, h0, ite_false]
    generalize Gh.gh (r rt) s.x = g
    simp only [sem_ifz, sem_ifzD, sem_seq, sem_clr, sem_dec, sem_mv, SK, sem_nop]
    have hph : update (update (setCS r s) rlc n) ry g rph = s.ph := by
      simp [setCS]
    rw [hph]
    by_cases hp : s.ph = 0
    · simp only [hp, ite_true, ne_eq, not_true_eq_false, ite_false]
      simp only [update_apply, reduceIte, Nat.reduceEqDiff, setCS]
      split_ifs <;> regs
    · simp only [hp, ite_false, ne_eq, not_false_eq_true, ite_true]
      rw [sem_mov (by decide)]
      simp only [update_apply, reduceIte, Nat.reduceEqDiff, setCS]
      split_ifs <;> regs

def CLOOP : St := .rep rlc (.ifz rw SK BODY)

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

def CHAINI : St :=
  .seq (.add rx rN) (.seq (.inc rph) (.seq (.inc rw) (.seq (.add rlc rt) (.inc rlc))))

def CHAIN : St := .seq CHAINI CLOOP

/-- Flag and tail in one pass: move `x` into `prev`, recording whether they differ. -/
def FT : St :=
  .seq (.rep rx (.seq (.inc rdq) (.ifz rprev (.inc rtc) (.dec rprev))))
  (.seq (.mv rtc rprev) (.seq (.ifzD rtc SK (.inc rf)) (.seq (.mv rprev rdq) (.seq (.inc rt)
  (.seq (.clr rc) (.seq (.clr rph) (.clr rw)))))))

def ftF (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (p.1 + 1, p.2.1 - 1, if p.2.1 = 0 then p.2.2 + 1 else p.2.2)

theorem ftF_iter : ∀ n d q c, ftF^[n] (d, q, c) = (d + n, q - n, c + (n - q))
  | 0, d, q, c => by simp
  | n + 1, d, q, c => by
    rw [Function.iterate_succ_apply', ftF_iter n d q c]
    simp only [ftF]
    split_ifs with h <;> (ext <;> simp) <;> omega

def ROUND : St := .seq CHAIN FT

def canon (N t p : ℕ) : Regs := update (update (update (fun _ => 0) rN N) rt t) rprev p

theorem GClear_canon (N t p : ℕ) : GClear (canon N t p) := by
  simp only [GClear, StepClear, SimClear, canon, update_apply, reduceIte, Nat.reduceEqDiff]
  tauto

set_option maxHeartbeats 2000000 in
theorem sem_ROUND (N t p : ℕ) :
    sem ROUND (canon N t p) =
      update (canon N (t + 1) (Gh.V t N)) rf (if Gh.V t N = p then 0 else 1) := by
  have e1 : sem CHAINI (canon N t p) =
      update (setCS (canon N t p) ⟨N, 0, 1, 1⟩) rlc (t + 1) := by
    simp only [CHAINI, sem_seq, sem_inc, sem_add, setCS, canon]
    regs
  have e2 : sem CHAIN (canon N t p) =
      update (setCS (canon N t p) ((Gh.cstep t)^[t + 1] ⟨N, 0, 1, 1⟩)) rlc 0 := by
    simp only [CHAIN, sem_seq]
    rw [e1, sem_CLOOP _ (GClear_canon N t p)]
    simp [canon]
  simp only [ROUND, sem_seq]
  rw [e2]
  have hV : ((Gh.cstep t)^[t + 1] ⟨N, 0, 1, 1⟩).x = Gh.V t N := rfl
  generalize (Gh.cstep t)^[t + 1] ⟨N, 0, 1, 1⟩ = S at hV
  rw [← hV]
  clear hV e1 e2
  set R0 := update (setCS (canon N t p) S) rlc 0 with hR0
  have := sem_rep_eq (x := rx) (b := .seq (.inc rdq) (.ifz rprev (.inc rtc) (.dec rprev)))
    (fun n (q : ℕ × ℕ × ℕ) => update (update (update (update R0 rx n) rdq q.1) rprev q.2.1)
      rtc q.2.2) ftF (fun n a => by simp)
    (fun n q => by
      simp only [sem_seq, sem_inc, sem_ifz, sem_dec, ftF]
      by_cases hq : q.2.1 = 0
      · simp only [update_apply, reduceIte, Nat.reduceEqDiff, hq, ite_true]; regs
      · simp only [update_apply, reduceIte, Nat.reduceEqDiff, hq, ite_false]; regs)
    S.x (0, p, 0)
  simp only [FT, sem_seq]
  rw [show R0 = (fun n (q : ℕ × ℕ × ℕ) => update (update (update (update R0 rx n) rdq q.1)
      rprev q.2.1) rtc q.2.2) S.x (0, p, 0) by
    simp only [hR0, setCS, canon]; regs, this, ftF_iter]
  simp only [sem_ifzD, sem_clr, sem_mv, sem_inc, SK, sem_nop, hR0, setCS, canon, update_apply,
    reduceIte, Nat.reduceEqDiff, zero_add]
  by_cases h : S.x = p
  · subst h
    simp only [Nat.sub_self, add_zero, ite_true]
    regs
  · have h' : S.x - p + (p - S.x) ≠ 0 := by omega
    simp only [h', h, ite_false]
    regs

end BP10
end BBB
