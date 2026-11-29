import Mathlib
import BBB.Oracle

/-!
# Real Turing machines, BB, BBB, and the final reduction

* `TM n`: 2-symbol, single (bi-infinite) tape, `n` states, blank start in state 0.
  A transition gives (symbol to write, move right?, next state or `none` = halt).
  The halting transition counts as a step (so BB(2) = 6).
* `BB k` = max runtime of halting `k`-state machines.
* A beeping machine is a `TM n` with a designated beep state; it beeps at time `τ`
  if it is in that state at time `τ`. `BBB n` = max last beep over quasihalting ones.

`BBB_ge`: if, for every `n`, some `(n + c)`-state beeping TM beeps exactly at the
rounds where the abstract `B` (BBB/Oracle.lean) beeps, at strictly increasing times,
then `BBB (n + c) ≥` runtime of `S^BB` on input `n`.
The hypothesis `hB` is the *compilation obligation* (proof.md §3), not yet proved.
-/

set_option linter.dupNamespace false

namespace BBB

open Classical

abbrev TM (n : ℕ) := Fin n → Bool → Bool × Bool × Option (Fin n)

structure Cfg (n : ℕ) where
  state : Option (Fin n)
  tape : ℤ → Bool
  head : ℤ

def Cfg.init (n : ℕ) : Cfg n :=
  ⟨if h : 0 < n then some ⟨0, h⟩ else none, fun _ => false, 0⟩

/-- One step; a halted configuration stays put. -/
def TM.step {n : ℕ} (M : TM n) (c : Cfg n) : Cfg n :=
  match c.state with
  | none => c
  | some q =>
    let a := M q (c.tape c.head)
    ⟨a.2.2, Function.update c.tape c.head a.1, if a.2.1 then c.head + 1 else c.head - 1⟩

def TM.cfgAt {n : ℕ} (M : TM n) (t : ℕ) : Cfg n := (M.step)^[t] (Cfg.init n)

def TM.HaltsBy {n : ℕ} (M : TM n) (t : ℕ) : Prop := (M.cfgAt t).state = none

def TM.Halts {n : ℕ} (M : TM n) : Prop := ∃ t, M.HaltsBy t

/-- Runtime: the first time the machine is halted (0 if it never halts). -/
noncomputable def TM.rt {n : ℕ} (M : TM n) : ℕ := if h : M.Halts then Nat.find h else 0

/-- Runtimes of the halting `k`-state machines. -/
noncomputable def rtsTM (k : ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (TM k)).filter TM.Halts).image TM.rt

/-- The machine that halts on its first step. -/
def haltM (k : ℕ) : TM k := fun _ _ => (true, true, none)

theorem haltM_halts (k : ℕ) : (haltM k).Halts := by
  refine ⟨1, ?_⟩
  unfold TM.HaltsBy TM.cfgAt
  simp only [Function.iterate_one, TM.step, Cfg.init]
  by_cases h : 0 < k <;> simp [h, haltM]

theorem rtsTM_nonempty (k : ℕ) : (rtsTM k).Nonempty :=
  ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haltM_halts k⟩)⟩

/-- The Busy Beaver function (max runtime of halting `k`-state machines). -/
noncomputable def BB (k : ℕ) : ℕ := bb rtsTM rtsTM_nonempty k

theorem rt_le_BB {k : ℕ} (M : TM k) (h : M.Halts) : M.rt ≤ BB k :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

/-! ## Beeping machines and BBB -/

/-- A beeping machine: a TM together with its beep state. -/
abbrev BeepTM (n : ℕ) := TM n × Fin n

def BeepTM.beepSet {n : ℕ} (B : BeepTM n) : Set ℕ := {τ | (B.1.cfgAt τ).state = some B.2}

def BeepTM.QuasiHalts {n : ℕ} (B : BeepTM n) : Prop := B.beepSet.Finite ∧ B.beepSet.Nonempty

noncomputable def BeepTM.lastBeep {n : ℕ} (B : BeepTM n) : ℕ := sSup B.beepSet

/-- Beeping Busy Beaver. -/
noncomputable def BBB (n : ℕ) : ℕ := sSup (BeepTM.lastBeep '' {B : BeepTM n | B.QuasiHalts})

theorem lastBeep_le_BBB {n : ℕ} {B : BeepTM n} (h : B.QuasiHalts) : B.lastBeep ≤ BBB n :=
  le_csSup ((Set.finite_range _).subset (Set.image_subset_range _ _)).bddAbove
    (Set.mem_image_of_mem _ h)

theorem le_lastBeep {n : ℕ} {B : BeepTM n} (h : B.QuasiHalts) {τ : ℕ} (hτ : τ ∈ B.beepSet) :
    τ ≤ B.lastBeep :=
  le_csSup h.1.bddAbove hτ

/-! ## Final reduction -/

/-- `B` realises the abstract simulation: it beeps exactly at times `time t` for the
rounds `t` where the abstract machine beeps, rounds take ≥ 1 step each, and the first
round ends at time ≥ 1 (so `t < time t`). -/
def Realises {N : ℕ} (B : BeepTM N) (S : OracleMachine) (c0 : S.Cfg) : Prop :=
  ∃ time : ℕ → ℕ, StrictMono time ∧ 0 < time 0 ∧
    ∀ τ, τ ∈ B.beepSet ↔ ∃ t, Beep S (approxOf rtsTM) c0 t ∧ τ = time t

/-- Every quantity a run result records (its step count and every oracle answer)
is `< X`. -/
def Below (r : ℕ × List (ℕ × ℕ)) (X : ℕ) : Prop := r.1 < X ∧ ∀ p ∈ r.2, p.2 < X

theorem Below.steps_le {r X} (h : Below r X) : r.1 ≤ X := h.1.le

/-- **Main theorem.** Given the compilation obligation `hB` (a fixed overhead `c`),
`BBB (n + c)` exceeds the runtime of `S^BB` on input `n` and every oracle answer
`S^BB` received. -/
theorem BBB_ge (S : OracleMachine) (inp : ℕ → S.Cfg) (c : ℕ)
    (hB : ∀ n, ∃ B : BeepTM (n + c), Realises B S (inp n))
    (n F : ℕ) {r} (htrue : run S (fun k => some (BB k)) F (inp n) = some r) :
    Below r (BBB (n + c)) := by
  obtain ⟨B, time, hmono, hpos, hiff⟩ := hB n
  obtain ⟨⟨N, hN⟩, t0, hb0, hle, hans⟩ := main_concrete rtsTM rtsTM_nonempty htrue
  have hsub : B.beepSet ⊆ time '' Set.Iic N := by
    intro τ hτ
    obtain ⟨t, hb, rfl⟩ := (hiff τ).mp hτ
    refine ⟨t, ?_, rfl⟩
    by_contra hc
    exact hN t (lt_of_not_ge hc) hb
  have hq : B.QuasiHalts :=
    ⟨((Set.finite_Iic N).image time).subset hsub, ⟨time t0, (hiff _).mpr ⟨t0, hb0, rfl⟩⟩⟩
  have h1 : time t0 ≤ B.lastBeep := le_lastBeep hq ((hiff _).mpr ⟨t0, hb0, rfl⟩)
  have h2 : t0 < time t0 := by
    have : ∀ t, t + time 0 ≤ time t := fun t => by
      induction t with
      | zero => simp
      | succ t ih => have := hmono (show t < t + 1 by omega); omega
    have := this t0; omega
  have h3 := lastBeep_le_BBB hq
  refine ⟨by omega, fun p hp => ?_⟩
  have h4 : p.2 ≤ t0 := hans p hp
  omega

end BBB

namespace BBB

/-- Sanity check of conventions: the BB(2) champion `1RB1LB_1LA1RZ`. -/
def champ2 : TM 2 := fun q s =>
  match q.val, s with
  | 0, false => (true, true, some 1)   -- A0: 1RB
  | 0, true  => (true, false, some 1)  -- A1: 1LB
  | _, false => (true, false, some 0)  -- B0: 1LA
  | _, true  => (true, true, none)     -- B1: 1RZ

example : champ2.HaltsBy 6 := by show (champ2.cfgAt 6).state = none; decide
example : ¬ champ2.HaltsBy 5 := by show ¬ (champ2.cfgAt 5).state = none; decide

end BBB
