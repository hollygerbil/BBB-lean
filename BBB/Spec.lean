import Mathlib

/-!
# The trusted statement (read this file, nothing else)

Everything a reader has to trust to believe the main result is in this file: it imports
only Mathlib and contains only definitions, no proofs.

The definitions transliterate `theories/BBB4_Statement.v` and `BBB4_Spec.v` of
https://github.com/carrino/Coq-BBB4 (the Coq/Rocq development in which BBB(2) = 6,
BBB(3) = 55 and BBB(4) = 32,779,478 were proved), generalised from 4 to `n` states:

* a machine maps (state, symbol) to `Option Trans`; `none` = undefined transition = halt
  (no step is taken);
* the tape is head-relative: left and right half-tapes `ℕ → Bool`, nearest cell first;
  symbols `S0 = false`, `S1 = true`; the machine starts in state `0` on a blank tape;
* `VisitsAt tm q k`: the configuration with index `k` exists and is in state `q`
  (the start configuration has index `0`);
* `Attains tm B`: some state `q` is visited at index `s` and never after, with `B = s + 1`;
* `BBB_is B`: `B` is attained by some machine and bounds every attained value;
* `BB_is B` (not in the Coq development, which has no BB): `B` is the largest halting time,
  where a machine halts at time `t` if the configuration with index `t` does not exist
  (the step that reads an undefined transition counts, so BB(2) = 6).

`MainStatement`: for every `N ≥ 4312`, if `bb k` is the BB value for `k` states (all
`k ≥ 1`) and `B` is the BBB value for `N` states, then `bb` iterated `bb N` times, starting
from `N`, is smaller than `B`. It is proved as `BBB.Coq.main` in `BBB/Coq.lean`.
-/

namespace BBB
namespace Coq

inductive Dir where
  | DL | DR
  deriving DecidableEq

structure Trans (n : ℕ) where
  t_write : Bool
  t_dir : Dir
  t_next : Fin n

/-- `none` = undefined transition = halt. -/
abbrev CTM (n : ℕ) := Fin n → Bool → Option (Trans n)

structure Tape where
  t_left : ℕ → Bool
  t_head : Bool
  t_right : ℕ → Bool

abbrev ExecState (n : ℕ) := Fin n × Tape

def push_side (s : Bool) (f : ℕ → Bool) : ℕ → Bool := fun k => match k with
  | 0 => s
  | m + 1 => f m

def tail_side (f : ℕ → Bool) : ℕ → Bool := fun k => f (k + 1)

def tape_move (d : Dir) (w : Bool) (tp : Tape) : Tape :=
  match d with
  | .DR => ⟨push_side w tp.t_left, tp.t_right 0, tail_side tp.t_right⟩
  | .DL => ⟨tail_side tp.t_left, tp.t_left 0, push_side w tp.t_right⟩

def step {n : ℕ} (tm : CTM n) (c : ExecState n) : Option (ExecState n) :=
  match tm c.1 c.2.t_head with
  | none => none
  | some tr => some (tr.t_next, tape_move tr.t_dir tr.t_write c.2)

def stepn {n : ℕ} (tm : CTM n) : ℕ → ExecState n → Option (ExecState n)
  | 0, c => some c
  | m + 1, c => match step tm c with
    | none => none
    | some c' => stepn tm m c'

def blank_side : ℕ → Bool := fun _ => false

def InitES {n : ℕ} (h : 0 < n) : ExecState n := (⟨0, h⟩, ⟨blank_side, false, blank_side⟩)

def VisitsAt {n : ℕ} (h : 0 < n) (tm : CTM n) (q : Fin n) (k : ℕ) : Prop :=
  ∃ c, stepn tm k (InitES h) = some c ∧ c.1 = q

def QuietAfter {n : ℕ} (h : 0 < n) (tm : CTM n) (q : Fin n) (s : ℕ) : Prop :=
  VisitsAt h tm q s ∧ ∀ k, s < k → ¬ VisitsAt h tm q k

def Attains {n : ℕ} (h : 0 < n) (tm : CTM n) (B : ℕ) : Prop :=
  ∃ q s, QuietAfter h tm q s ∧ s + 1 = B

/-- `B` is the Beeping Busy Beaver value for `n` states. -/
def BBB_is {n : ℕ} (h : 0 < n) (B : ℕ) : Prop :=
  (∃ tm, Attains h tm B) ∧ ∀ tm B', Attains h tm B' → B' ≤ B

/-- The machine halts after `t` steps: the configuration with index `t` does not exist. -/
def HaltsIn {n : ℕ} (h : 0 < n) (tm : CTM n) (t : ℕ) : Prop := stepn tm t (InitES h) = none

/-- `B` is the Busy Beaver value (maximal halting time) for `n` states. -/
def BB_is {n : ℕ} (h : 0 < n) (B : ℕ) : Prop :=
  (∃ tm, HaltsIn h tm B ∧ ∀ t < B, ¬ HaltsIn h tm t) ∧
    ∀ tm t, HaltsIn h tm t → (∀ t' < t, ¬ HaltsIn h tm t') → t ≤ B

/-- **The main statement**: BBB(N) > BB^[BB N](N) for every N ≥ 4312. -/
def MainStatement : Prop :=
  ∀ (N : ℕ) (hN : 4312 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
    ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 4312) hN) B → bb^[bb N] N < B

end Coq
end BBB
