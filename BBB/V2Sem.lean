import BBB.V2Prog

/-!
# V2: semantics of the round program, bottom-up

Designed by Claude (Anthropic) under Alon Yuval's direction.

Numeric guest model (mirrors the registers): `A` = rest of the code stream (bits, low first),
`D` = data word (front = lowest bit), `P = 2 ^ |D|`, `b` = current decision bit.
-/

namespace BBB
namespace V2

open St Function

/-! ## Pieces -/

theorem sem_HALFA (r : Regs) (h16 : r 16 = 0) (h17 : r 17 = 0) :
    sem HALFA r = update (update r 6 (r 6 / 2)) 17 (r 6 % 2) := by
  simp only [HALFA, sem_ifz, h16, ite_true]
  exact sem_half' (by decide) (by decide) r h16 h17

/-- A symbol token `0 c`: read `c`; if `b = 1` append `c` (`D := D + c·P`, `P := 2P`). -/
theorem sem_SYM (r : Regs) (h16 : r 16 = 0) (h17 : r 17 = 0) (hb : r 10 ≤ 1) :
    sem SYM r = if r 10 = 0 then update r 6 (r 6 / 2)
      else update (update (update r 6 (r 6 / 2)) 8 (r 8 + r 6 % 2 * r 9)) 9 (2 * r 9) := by
  simp only [SYM, sem_seq]
  rw [sem_HALFA r h16 h17]
  by_cases h0 : r 10 = 0
  · simp only [sem_ifz, sem_clr, update_apply, reduceIte, Nat.reduceEqDiff, h0]; regs
  · simp only [sem_ifz, update_apply, reduceIte, Nat.reduceEqDiff, h0, ite_false, sem_seq,
      sem_ifzD, SK, sem_nop]
    have hc : r 6 % 2 = 0 ∨ r 6 % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases hc with hc | hc
    · simp only [hc, ite_true]
      rw [sem_dbl (x := 9) (t := 16) (by decide) _ (by simp [update_apply, h16])]
      regs
    · simp only [hc, one_ne_zero, ite_false]
      rw [sem_addh (x := 8) (y := 9) (by decide) (by decide) (by decide) _
        (by simp [update_apply, h16])]
      rw [sem_dbl (x := 9) (t := 16) (by decide) _ (by simp [update_apply, h16])]
      regs

/-- HALT: `x := max x cnt` (consuming `cnt`), `A := 0`, `b := 0`. -/
theorem sem_HALT (r : Regs) (h16 : r 16 = 0) :
    sem HALT r = update (update (update (update r 0 (max (r 0) (r 12))) 12 0) 6 0) 10 0 := by
  simp only [HALT, sem_seq, sem_mv, sem_clr]
  set r1 := update (update r 0 0) 16 0 with hr1
  have hloop := sem_rep_eq (x := 12) (b := .seq (.ifz 16 SK (.dec 16)) (.inc 0))
    (fun n (p : ℕ × ℕ) => update (update (update r1 12 n) 16 p.1) 0 p.2)
    (fun p => (p.1 - 1, p.2 + 1)) (fun n a => by simp)
    (fun n p => by
      simp only [sem_seq, sem_ifz, sem_dec, sem_inc, SK, sem_nop]
      by_cases hp : p.1 = 0
      · simp only [update_apply, reduceIte, Nat.reduceEqDiff, hp, ite_true]; regs
      · simp only [update_apply, reduceIte, Nat.reduceEqDiff, hp, ite_false]; regs)
    (r 12) (r 0, 0)
  have hit : ∀ n (a b : ℕ), (fun p : ℕ × ℕ => (p.1 - 1, p.2 + 1))^[n] (a, b) = (a - n, b + n) := by
    intro n; induction n with
    | zero => intro a b; rfl
    | succ n ih => intro a b; rw [Function.iterate_succ_apply', ih]; ext <;> simp <;> omega
  rw [show update (update r 0 0) 16 (r 16 + r 0) =
      (fun n (p : ℕ × ℕ) => update (update (update r1 12 n) 16 p.1) 0 p.2) (r 12) (r 0, 0) by
    simp only [hr1, h16, zero_add]; regs, hloop, hit]
  simp only [hr1]
  have : 0 + r 12 + (r 0 - r 12) = max (r 0) (r 12) := by omega
  regs

/-- START (at an end mark): `P = 1` (empty data) -> HALT; else pop the front bit into `b`
(`P := P/2`, `D := D/2`) and wrap `A := Mc` if `A = 0`. -/
theorem sem_START (r : Regs) (h16 : r 16 = 0) (hP : 1 ≤ r 9) (hPe : r 9 ≠ 1 → r 9 % 2 = 0) :
    sem START r = if r 9 = 1 then sem HALT (update r 9 0)
      else update (update (update (update r 9 (r 9 / 2)) 8 (r 8 / 2)) 10 (r 8 % 2)) 6
          (if r 6 = 0 then r 5 else r 6) := by
  simp only [START, sem_seq, sem_dec, sem_ifz, update_apply, reduceIte]
  by_cases h1 : r 9 = 1
  · simp only [h1, Nat.sub_self, ite_true]
  · have h1' : r 9 - 1 ≠ 0 := by omega
    have hPe' := hPe h1
    simp only [h1', h1, ite_false, sem_seq, sem_inc, sem_clr]
    -- after `dec 9; inc 9; clr 10`
    have s0 : update (update (update r 9 (r 9 - 1)) 9 (update r 9 (r 9 - 1) 9 + 1)) 10 0 =
        update r 10 0 := by
      funext z; simp only [update_apply]; split_ifs <;> subst_vars <;> omega
    rw [s0, sem_half (u := 9) (h := 16) (b := 10) (by decide) (by decide) (by decide) _
      (by simp [h16]) (by simp)]
    rw [sem_half (u := 8) (h := 16) (b := 10) (by decide) (by decide) (by decide) _
      (by simp [update_apply]) (by simp [update_apply, hPe'])]
    simp only [WRAP, sem_seq, sem_mv, sem_ifz, SK, sem_nop, update_apply, reduceIte,
      Nat.reduceEqDiff]
    by_cases hA : r 6 = 0
    · simp only [hA, ite_true]
      rw [sem_addh (x := 6) (y := 5) (by decide) (by decide) (by decide) _ (by simp)]
      funext z; simp only [update_apply]; split_ifs <;> subst_vars <;> omega
    · simp only [hA, ite_false]
      funext z; simp only [update_apply]; split_ifs <;> subst_vars <;> omega

/-- One microstep body: read the token flag `f = A % 2`; `f = 0` -> SYM, `f = 1` -> START. -/
theorem sem_APP (r : Regs) (h16 : r 16 = 0) (h17 : r 17 = 0) :
    sem APP r = if r 6 % 2 = 0 then sem SYM (update r 6 (r 6 / 2))
      else sem START (update r 6 (r 6 / 2)) := by
  simp only [APP, sem_seq]
  rw [sem_HALFA r h16 h17]
  simp only [sem_ifzD, update_apply, reduceIte]
  have hc : r 6 % 2 = 0 ∨ r 6 % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rcases hc with hc | hc
  · simp only [hc, ite_true]
    congr 1; funext z; simp only [update_apply]; split_ifs <;> subst_vars <;> omega
  · simp only [hc, one_ne_zero, ite_false, STARTs, sem_ifz, update_apply, reduceIte,
      Nat.reduceEqDiff, h16, ite_true]
    congr 1; funext z; simp only [update_apply]; split_ifs <;> subst_vars <;> omega

/-! ## The numeric guest model and one microstep -/

/-- Guest registers: stream `A`, data `D`, `P = 2 ^ |D|` (`0` once halted), bit `b`, microstep
counter `cnt`, running maximum `x`. -/
structure GS where
  A : ℕ
  D : ℕ
  P : ℕ
  b : ℕ
  cnt : ℕ
  x : ℕ

def put (r : Regs) (g : GS) : Regs :=
  update (update (update (update (update (update r 0 g.x) 6 g.A) 8 g.D) 9 g.P) 10 g.b) 12 g.cnt

/-- One microstep of the guest with code `m`. -/
def mu (m : ℕ) (g : GS) : GS :=
  if g.A % 2 = 0 then
    -- symbol token `0 c'`
    if g.b = 0 then ⟨g.A / 2 / 2, g.D, g.P, g.b, g.cnt + 1, g.x⟩
    else ⟨g.A / 2 / 2, g.D + g.A / 2 % 2 * g.P, 2 * g.P, g.b, g.cnt + 1, g.x⟩
  else
    -- end of appendant
    if g.P = 1 then ⟨0, g.D, 0, 0, 0, max g.x (g.cnt + 1)⟩
    else ⟨if g.A / 2 = 0 then m else g.A / 2, g.D / 2, g.P / 2, g.D % 2, g.cnt + 1, g.x⟩

/-- Invariant: `b ≤ 1`; `P` is a power of two, or `0` once halted (then `A = b = 0`). -/
def Inv (g : GS) : Prop :=
  g.b ≤ 1 ∧ ((∃ k, g.P = 2 ^ k) ∨ (g.P = 0 ∧ g.A = 0 ∧ g.b = 0))

theorem sem_micro (m : ℕ) (r : Regs) (g : GS) (h16 : r 16 = 0) (h17 : r 17 = 0) (h5 : r 5 = m)
    (hg : Inv g) : sem (.seq (.inc 12) APP) (put r g) = put r (mu m g) := by
  obtain ⟨hb, hP⟩ := hg
  have e0 : sem (.inc 12) (put r g) = put r ⟨g.A, g.D, g.P, g.b, g.cnt + 1, g.x⟩ := by
    simp only [sem_inc, put]; funext z; simp only [update_apply]; split_ifs <;> simp_all
  simp only [sem_seq]
  rw [e0, sem_APP _ (by simp [put, update_apply, h16]) (by simp [put, update_apply, h17])]
  have hA : (put r ⟨g.A, g.D, g.P, g.b, g.cnt + 1, g.x⟩) 6 = g.A := by simp [put]
  rw [hA]
  unfold mu
  by_cases ha : g.A % 2 = 0
  · simp only [ha, ite_true]
    rw [sem_SYM _ (by simp [put, update_apply, h16]) (by simp [put, update_apply, h17])
      (by simp [put, update_apply]; omega)]
    simp only [put, update_apply, reduceIte, Nat.reduceEqDiff]
    by_cases hb0 : g.b = 0
    · simp only [hb0, ite_true]
      funext z; simp only [update_apply]; split_ifs <;> simp_all
    · simp only [hb0, ite_false]
      funext z; simp only [update_apply]; split_ifs <;> simp_all
  · simp only [ha, ite_false]
    have hP1 : 1 ≤ g.P := by
      rcases hP with ⟨k, hk⟩ | ⟨_, h0, _⟩
      · rw [hk]; exact Nat.one_le_two_pow
      · omega
    have hPe : g.P ≠ 1 → g.P % 2 = 0 := by
      intro h1
      rcases hP with ⟨k, hk⟩ | ⟨h0, _, _⟩
      · rcases k with _ | k
        · simp at hk; omega
        · rw [hk, pow_succ]; simp
      · omega
    rw [sem_START _ (by simp [put, update_apply, h16]) (by simp [put, update_apply]; omega)
      (by simp [put, update_apply]; exact hPe)]
    simp only [put, update_apply, reduceIte, Nat.reduceEqDiff]
    by_cases h1 : g.P = 1
    · simp only [h1, ite_true]
      rw [sem_HALT _ (by simp [update_apply, h16])]
      funext z; simp only [update_apply]; split_ifs <;> simp_all
    · simp only [h1, ite_false]
      funext z; simp only [update_apply]; split_ifs <;> simp_all

theorem inv_mu (m : ℕ) {g : GS} (hg : Inv g) : Inv (mu m g) := by
  obtain ⟨hb, hP⟩ := hg
  unfold mu
  by_cases ha : g.A % 2 = 0
  · simp only [ha, ite_true]
    by_cases hb0 : g.b = 0
    · simp only [hb0, ite_true]
      refine ⟨by simp, ?_⟩
      rcases hP with ⟨k, hk⟩ | ⟨h0, hA, _⟩
      · exact .inl ⟨k, hk⟩
      · exact .inr ⟨h0, by simp [hA], by simp [hb0]⟩
    · simp only [hb0, ite_false]
      refine ⟨hb, ?_⟩
      rcases hP with ⟨k, hk⟩ | ⟨_, _, hb'⟩
      · exact .inl ⟨k + 1, by simp [hk, pow_succ, mul_comm]⟩
      · exact absurd hb' hb0
  · simp only [ha, ite_false]
    by_cases h1 : g.P = 1
    · simp only [h1, ite_true]; exact ⟨by simp, .inr ⟨rfl, rfl, rfl⟩⟩
    · simp only [h1, ite_false]
      refine ⟨by simp; omega, ?_⟩
      rcases hP with ⟨k, hk⟩ | ⟨_, hA, _⟩
      · rcases k with _ | k
        · simp at hk; exact absurd hk h1
        · exact .inl ⟨k, by simp [hk, pow_succ]⟩
      · simp [hA] at ha

/-- The guest run of code `m` for `t` microsteps, starting with running maximum `x`. -/
def runN (m t x : ℕ) : GS := (mu m)^[t] ⟨m, 0, 1, 1, 0, x⟩

theorem inv_runN (m t x : ℕ) : Inv (runN m t x) := by
  unfold runN
  induction t with
  | zero => exact ⟨by simp, .inl ⟨0, rfl⟩⟩
  | succ t ih => rw [Function.iterate_succ_apply']; exact inv_mu m ih

/-- Clean registers at the start of a guest run. -/
def CleanRun (r : Regs) : Prop :=
  r 6 = 0 ∧ r 8 = 0 ∧ r 9 = 0 ∧ r 10 = 0 ∧ r 12 = 0 ∧ r 15 = 0 ∧ r 16 = 0 ∧ r 17 = 0

set_option maxHeartbeats 1000000 in
/-- RUN: run the guest with code `r 5` for `t = r 1` microsteps; the running maximum is in
register 0; the flag (register 3) is raised iff the guest halted exactly at the last microstep
(then the spin counter is 0). All guest registers are cleared again. -/
theorem sem_RUN (r : Regs) (hc : CleanRun r) :
    sem RUN r = update (update r 0 (runN (r 5) (r 1) (r 0)).x) 3
      (if (runN (r 5) (r 1) (r 0)).cnt = 0 ∧ r 3 = 0 then 1 else r 3) := by
  obtain ⟨h6, h8, h9, h10, h12, h15, h16, h17⟩ := hc
  set m := r 5 with hm
  -- initialisation: D = [1], P = 2, then START pops the dummy bit and loads the code
  have e1 : sem (.seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9) STARTs))) r =
      put r ⟨m, 0, 1, 1, 0, r 0⟩ := by
    simp only [sem_seq, sem_inc, STARTs, sem_ifz, update_apply, reduceIte, Nat.reduceEqDiff, h16,
      ite_true]
    rw [sem_START _ (by simp [update_apply, h16]) (by simp [update_apply, h9])
      (by simp [update_apply, h9])]
    simp only [update_apply, reduceIte, Nat.reduceEqDiff, h9, h8, h6]
    funext z; simp only [put, update_apply]; split_ifs <;> subst_vars <;> simp_all
  have e2 : sem (addh 15 1) (put r ⟨m, 0, 1, 1, 0, r 0⟩) =
      update (put r ⟨m, 0, 1, 1, 0, r 0⟩) 15 (r 1) := by
    rw [sem_addh (by decide) (by decide) (by decide) _ (by simp [put, update_apply, h16])]
    simp [put, update_apply, h15]
  have e3 := sem_rep_eq (x := 15) (b := .seq (.inc 12) APP)
    (fun n (g : {g : GS // Inv g}) => update (put r g.1) 15 n)
    (fun g => ⟨mu m g.1, inv_mu m g.2⟩) (fun n a => by simp)
    (fun n g => by
      simp only
      rw [show update (update (put r g.1) 15 (n + 1)) 15 n = put (update r 15 n) g.1 by
        funext z; simp only [put, update_apply]; split_ifs <;> simp_all]
      rw [sem_micro m _ g.1 (by simp [h16]) (by simp [h17]) (by simp [hm]) g.2]
      funext z; simp only [put, update_apply]; split_ifs <;> simp_all)
    (r 1) ⟨⟨m, 0, 1, 1, 0, r 0⟩, ⟨by simp, .inl ⟨0, rfl⟩⟩⟩
  have hiter : ∀ n (g : {g : GS // Inv g}),
      ((fun g : {g : GS // Inv g} => (⟨mu m g.1, inv_mu m g.2⟩ : {g : GS // Inv g}))^[n] g).1 =
        (mu m)^[n] g.1 := by
    intro n; induction n with
    | zero => intro g; rfl
    | succ n ih =>
      intro g
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      show mu m _ = mu m _
      rw [ih]
  have e1' : sem STARTs (sem (.inc 9) (sem (.inc 9) (sem (.inc 8) r))) =
      put r ⟨m, 0, 1, 1, 0, r 0⟩ := by simpa only [sem_seq] using e1
  simp only [RUN, sem_seq]
  rw [e1', e2]
  rw [show update (put r ⟨m, 0, 1, 1, 0, r 0⟩) 15 (r 1) =
      (fun n (g : {g : GS // Inv g}) => update (put r g.1) 15 n) (r 1)
        ⟨⟨m, 0, 1, 1, 0, r 0⟩, ⟨by simp, .inl ⟨0, rfl⟩⟩⟩ from rfl, e3]
  simp only [hiter]
  rw [show (mu m)^[r 1] ⟨m, 0, 1, 1, 0, r 0⟩ = runN (r 5) (r 1) (r 0) from rfl]
  generalize runN (r 5) (r 1) (r 0) = g
  simp only [sem_ifz, sem_inc, sem_clr, SK, sem_nop, put, update_apply, reduceIte,
    Nat.reduceEqDiff]
  by_cases hcnt : g.cnt = 0
  · by_cases hf : r 3 = 0
    · simp only [hcnt, hf, ite_true, and_self]
      funext z; simp only [update_apply]; split_ifs <;> first | rfl | omega | simp_all
    · simp only [hcnt, hf, ite_true, ite_false, and_false]
      funext z; simp only [update_apply]; split_ifs <;> first | rfl | omega | simp_all
  · simp only [hcnt, ite_false, false_and]
    funext z; simp only [update_apply]; split_ifs <;> first | rfl | omega | simp_all

/-! ## Loops whose body depends on the counter value -/

/-- `down F n a`: apply `F (n-1), ..., F 0` in this order. -/
def down {α : Type} (F : ℕ → α → α) : ℕ → α → α
  | 0, a => a
  | n + 1, a => down F n (F n a)

theorem sem_rep_eqN {α : Type} {x : ℕ} {b : St} (E : ℕ → α → Regs) (F : ℕ → α → α)
    (hx : ∀ n a, E n a x = n)
    (hstep : ∀ n a, sem b (update (E (n + 1) a) x n) = E n (F n a)) :
    ∀ n a, sem (.rep x b) (E n a) = E 0 (down F n a)
  | 0, a => by simp only [sem, hx]; rfl
  | n + 1, a => by
    have h2 := sem_rep_eqN E F hx hstep n (F n a)
    simp only [sem, hx] at h2 ⊢
    rw [Function.iterate_succ_apply]
    have : sem b (update (E (n + 1) a) x (E (n + 1) a x - 1)) = E n (F n a) := by
      rw [hx]; exact hstep n a
    rw [this, h2]
    rfl

/-- `rep 15 (dbl 5 16)`: `Mc := Mc · 2 ^ tc`. -/
theorem sem_pow (r : Regs) (h16 : r 16 = 0) :
    sem (.rep 15 (dbl 5 16)) r = update (update r 5 (r 5 * 2 ^ r 15)) 15 0 := by
  have := sem_rep_eq (x := 15) (b := dbl 5 16)
    (fun n (v : ℕ) => update (update r 5 v) 15 n) (fun v => 2 * v) (fun n a => by simp)
    (fun n v => by
      rw [show update (update (update r 5 v) 15 (n + 1)) 15 n = update (update r 5 v) 15 n by
        simp]
      rw [sem_dbl (by decide) _ (by simp [h16])]
      funext z; simp only [update_apply]; split_ifs <;> simp_all)
    (r 15) (r 5)
  have hit : ∀ n v, (fun v : ℕ => 2 * v)^[n] v = v * 2 ^ n := by
    intro n; induction n with
    | zero => intro v; simp
    | succ n ih => intro v; rw [Function.iterate_succ_apply', ih, pow_succ]; ring
  have e : update (update r 5 (r 5)) 15 (r 15) = r := by simp
  rw [e] at this
  rw [this, hit]

/-! ## One query GH -/

/-- One code of the query loop: run code `n` for `t` microsteps, threading max and flag. -/
def ghStep (t : ℕ) (n : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  ((runN n t a.1).x, if (runN n t a.1).cnt = 0 ∧ a.2 = 0 then 1 else a.2)

/-- Result of a query with value `x` at round `t`, previous flag `f`. -/
def ghRes (t x f : ℕ) : ℕ × ℕ := down (ghStep t) (2 ^ 2 ^ x) (0, f)

def CleanGH (r : Regs) : Prop :=
  r 5 = 0 ∧ r 6 = 0 ∧ r 8 = 0 ∧ r 9 = 0 ∧ r 10 = 0 ∧ r 12 = 0 ∧ r 15 = 0 ∧ r 16 = 0 ∧ r 17 = 0

set_option maxHeartbeats 1000000 in
theorem sem_GH (r : Regs) (hc : CleanGH r) :
    sem GH r = update (update r 0 (ghRes (r 1) (r 0) (r 3)).1) 3 (ghRes (r 1) (r 0) (r 3)).2 := by
  obtain ⟨h5, h6, h8, h9, h10, h12, h15, h16, h17⟩ := hc
  have a1 : sem (.mv 15 0) (sem (.inc 5) r) = update (update (update r 5 1) 0 0) 15 (r 0) := by
    simp only [sem_mv, sem_inc]; funext z; simp only [update_apply]; split_ifs <;> simp_all
  have a2 : sem (.rep 15 (dbl 5 16)) (update (update (update r 5 1) 0 0) 15 (r 0)) =
      update (update (update r 5 (2 ^ r 0)) 0 0) 15 0 := by
    rw [sem_pow _ (by simp [update_apply, h16])]
    funext z; simp only [update_apply]; split_ifs <;> simp_all
  have a3 : sem (.inc 5) (sem (.mv 15 5) (update (update (update r 5 (2 ^ r 0)) 0 0) 15 0)) =
      update (update (update r 5 1) 0 0) 15 (2 ^ r 0) := by
    simp only [sem_mv, sem_inc]; funext z; simp only [update_apply]; split_ifs <;> simp_all
  have a4 : sem (.rep 15 (dbl 5 16)) (update (update (update r 5 1) 0 0) 15 (2 ^ r 0)) =
      update (update (update r 5 (2 ^ 2 ^ r 0)) 0 0) 15 0 := by
    rw [sem_pow _ (by simp [update_apply, h16])]
    funext z; simp only [update_apply]; split_ifs <;> simp_all
  simp only [GH, sem_seq]
  rw [a1, a2, a3, a4]
  -- the loop over the codes
  set r0 := update (update r 0 0) 15 0 with hr0
  have hloop := sem_rep_eqN (x := 5) (b := RUN)
    (fun n (a : ℕ × ℕ) => update (update (update r0 5 n) 0 a.1) 3 a.2) (ghStep (r 1))
    (fun n a => by simp)
    (fun n a => by
      rw [show update (update (update (update r0 5 (n + 1)) 0 a.1) 3 a.2) 5 n =
          update (update (update r0 5 n) 0 a.1) 3 a.2 by
        funext z; simp only [update_apply]; split_ifs <;> simp_all]
      rw [sem_RUN _ ⟨by simp [hr0, h6], by simp [hr0, h8], by simp [hr0, h9], by simp [hr0, h10],
        by simp [hr0, h12], by simp [hr0], by simp [hr0, h16], by simp [hr0, h17]⟩]
      simp only [ghStep, update_apply, reduceIte, Nat.reduceEqDiff, hr0]
      funext z; simp only [update_apply]; split_ifs <;> simp_all)
    (2 ^ 2 ^ r 0) (0, r 3)
  rw [show update (update (update r 5 (2 ^ 2 ^ r 0)) 0 0) 15 0 =
      update (update (update r0 5 (2 ^ 2 ^ r 0)) 0 (0, r 3).1) 3 (0, r 3).2 by
    rw [hr0]; funext z; simp only [update_apply]; split_ifs <;> simp_all, hloop]
  simp only [ghRes, hr0]
  funext z; simp only [update_apply]; split_ifs <;> simp_all

/-! ## PASS and ROUND -/

/-- One chain step: `x := g(x)` with the flag threaded. -/
def qStep (t : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := ghRes t p.1 p.2

/-- A pass: `c := x`, then `c` chain steps. -/
def pass (t : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (qStep t)^[p.1] p

/-- The round: `x := 3`, two passes. Result `(x, flag)`. -/
def roundRes (t f : ℕ) : ℕ × ℕ := pass t (pass t (3, f))

def CleanR (r : Regs) : Prop :=
  r 0 = 0 ∧ r 5 = 0 ∧ r 6 = 0 ∧ r 8 = 0 ∧ r 9 = 0 ∧ r 10 = 0 ∧ r 12 = 0 ∧ r 15 = 0 ∧
    r 16 = 0 ∧ r 17 = 0 ∧ r 20 = 0

set_option maxHeartbeats 1000000 in
theorem sem_PASS (r : Regs) (hc : CleanGH r) (h20 : r 20 = 0) :
    sem PASS r = update (update r 0 (pass (r 1) (r 0, r 3)).1) 3 (pass (r 1) (r 0, r 3)).2 := by
  obtain ⟨h5, h6, h8, h9, h10, h12, h15, h16, h17⟩ := hc
  simp only [PASS, sem_ifz, h20, ite_true, sem_seq]
  rw [sem_addh (by decide) (by decide) (by decide) _ h16]
  have hloop := sem_rep_eq (x := 20) (b := GH)
    (fun n (p : ℕ × ℕ) => update (update (update r 20 n) 0 p.1) 3 p.2) (qStep (r 1))
    (fun n a => by simp)
    (fun n p => by
      rw [show update (update (update (update r 20 (n + 1)) 0 p.1) 3 p.2) 20 n =
          update (update (update r 20 n) 0 p.1) 3 p.2 by
        funext z; simp only [update_apply]; split_ifs <;> simp_all]
      rw [sem_GH _ ⟨by simp [h5], by simp [h6], by simp [h8], by simp [h9], by simp [h10],
        by simp [h12], by simp [h15], by simp [h16], by simp [h17]⟩]
      simp only [qStep, update_apply, reduceIte, Nat.reduceEqDiff]
      funext z; simp only [update_apply]; split_ifs <;> simp_all)
    (r 0) (r 0, r 3)
  rw [show update r 20 (r 20 + r 0) = update (update (update r 20 (r 0)) 0 (r 0, r 3).1) 3
      (r 0, r 3).2 by funext z; simp only [update_apply]; split_ifs <;> simp_all, hloop]
  simp only [pass]
  funext z; simp only [update_apply]; split_ifs <;> simp_all

set_option maxHeartbeats 1000000 in
/-- **The round**: from clean registers with `t = r 1` and flag `r 3`: the flag becomes
`(roundRes t f).2`, `t := t + 1`, everything else (incl. `x`) is clean again. -/
theorem sem_ROUND (r : Regs) (hc : CleanR r) :
    sem ROUND r = update (update r 3 (roundRes (r 1) (r 3)).2) 1 (r 1 + 1) := by
  obtain ⟨h0, h5, h6, h8, h9, h10, h12, h15, h16, h17, h20⟩ := hc
  simp only [ROUND, sem_seq]
  have s3 : sem (.inc 0) (sem (.inc 0) (sem (.inc 0) r)) = update r 0 3 := by
    simp only [sem_inc]; funext z; simp only [update_apply]; split_ifs <;> simp_all
  rw [s3, sem_PASS (update r 0 3) ⟨by simp [h5], by simp [h6], by simp [h8], by simp [h9],
    by simp [h10], by simp [h12], by simp [h15], by simp [h16], by simp [h17]⟩ (by simp [h20])]
  rw [sem_PASS _ ⟨by simp [update_apply, h5], by simp [update_apply, h6],
    by simp [update_apply, h8], by simp [update_apply, h9], by simp [update_apply, h10],
    by simp [update_apply, h12], by simp [update_apply, h15], by simp [update_apply, h16],
    by simp [update_apply, h17]⟩ (by simp [update_apply, h20])]
  simp only [sem_clr, sem_inc, roundRes, update_apply, reduceIte, Nat.reduceEqDiff]
  funext z; simp only [update_apply]; split_ifs <;> simp_all

end V2
end BBB
