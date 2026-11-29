import BBB.TM

/-!
# Machines with an arbitrary finite state type

Compilers produce machines whose states are structured (sums, products, labels).
`GTM Λ` is a 2-symbol TM with state type `Λ`; `GTM.toTM` renumbers the states as
`Fin (card Λ)` with the start state sent to `0`. We prove the renumbered machine
has the same configurations at every time (`cfgAt_toTM`), hence the same halting
and beeping behaviour.

`BBB_ge_of_GTM`: the compilation obligation `hB` may be discharged with
general-state machines of size `card Λ = n + c`.
-/

namespace BBB

structure GTM (Λ : Type) [Fintype Λ] [DecidableEq Λ] where
  δ : Λ → Bool → Bool × Bool × Option Λ
  start : Λ

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

structure GCfg (Λ : Type) where
  state : Option Λ
  tape : ℤ → Bool
  head : ℤ

noncomputable section

namespace GTM

variable (M : GTM Λ)

def init : GCfg Λ := ⟨some M.start, fun _ => false, 0⟩

def step (c : GCfg Λ) : GCfg Λ :=
  match c.state with
  | none => c
  | some q =>
    let a := M.δ q (c.tape c.head)
    ⟨a.2.2, Function.update c.tape c.head a.1, if a.2.1 then c.head + 1 else c.head - 1⟩

def cfgAt (t : ℕ) : GCfg Λ := M.step^[t] M.init


theorem card_pos (M : GTM Λ) : 0 < Fintype.card Λ := by
  exact Fintype.card_pos_iff.mpr ⟨M.start⟩

/-- Renumbering of states, start ↦ 0. -/
def enum : Λ ≃ Fin (Fintype.card Λ) :=
  (Fintype.equivFin Λ).trans (Equiv.swap (Fintype.equivFin Λ M.start) ⟨0, M.card_pos⟩)

theorem enum_start : M.enum M.start = ⟨0, M.card_pos⟩ := by
  simp [enum]

def toTM : TM (Fintype.card Λ) := fun q s =>
  let a := M.δ (M.enum.symm q) s
  (a.1, a.2.1, a.2.2.map M.enum)

def mapCfg (c : GCfg Λ) : Cfg (Fintype.card Λ) := ⟨c.state.map M.enum, c.tape, c.head⟩

theorem mapCfg_init : M.mapCfg M.init = Cfg.init (Fintype.card Λ) := by
  simp [mapCfg, init, Cfg.init, M.card_pos, enum_start]

theorem step_mapCfg (c : GCfg Λ) : M.toTM.step (M.mapCfg c) = M.mapCfg (M.step c) := by
  rcases c with ⟨_ | q, tape, head⟩
  · rfl
  · simp [TM.step, step, mapCfg, toTM]

theorem cfgAt_toTM (t : ℕ) : M.toTM.cfgAt t = M.mapCfg (M.cfgAt t) := by
  induction t with
  | zero => exact M.mapCfg_init.symm
  | succ t ih =>
    unfold TM.cfgAt cfgAt at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_mapCfg]

/-- Beep times of the renumbered machine with beep state `enum qb`. -/
theorem beepSet_toTM (qb : Λ) :
    BeepTM.beepSet (M.toTM, M.enum qb) = {τ | (M.cfgAt τ).state = some qb} := by
  ext τ
  simp only [BeepTM.beepSet, Set.mem_ofPred_eq, cfgAt_toTM, mapCfg]
  constructor
  · intro h
    rcases hs : (M.cfgAt τ).state with _ | q
    · simp [hs] at h
    · simp only [hs, Option.map_some, Option.some.injEq] at h
      rw [M.enum.injective h]
  · intro h; simp [h]

end GTM

end

/-- A general-state beeping machine realises the abstract `B`. -/
def GRealises (M : GTM Λ) (qb : Λ) (S : OracleMachine) (c0 : S.Cfg) : Prop :=
  ∃ time : ℕ → ℕ, StrictMono time ∧ 0 < time 0 ∧
    ∀ τ, (M.cfgAt τ).state = some qb ↔ ∃ t, Beep S (approxOf rtsTM) c0 t ∧ τ = time t

/-- **Main theorem, compiler-facing form.** It suffices to produce, for each `n`,
a general-state machine with exactly `n + c` states realising `B`. -/
theorem BBB_ge_of_GTM (S : OracleMachine) (inp : ℕ → S.Cfg) (c : ℕ)
    (hB : ∀ n, ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (M : GTM Λ) (qb : Λ),
      Fintype.card Λ = n + c ∧ GRealises M qb S (inp n))
    (n F : ℕ) {r} (htrue : run S (fun k => some (BB k)) F (inp n) = some r) :
    Below r (BBB (n + c)) := by
  refine BBB_ge S inp c (fun n => ?_) n F htrue
  obtain ⟨Λ, _, _, M, qb, hcard, time, hmono, hpos, hiff⟩ := hB n
  rw [← hcard]
  exact ⟨(M.toTM, M.enum qb), time, hmono, hpos, by rw [GTM.beepSet_toTM]; exact hiff⟩

end BBB
