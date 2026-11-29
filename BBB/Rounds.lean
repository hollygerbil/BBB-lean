import BBB.Frag
import BBB.Compute

/-!
# The round loop: from a per-round body to the beeping machine

Top machine `topM W Body`, states `Λw ⊕ (Λ ⊕ Bool)`:
* `inl _`  : writer `W` (writes the input from a blank tape), then enters the body;
* `inr (inl _)` : body; exit `false` restarts the body, exit `true` goes to
* `inr (inr true)`  = **beep state** (rewrites the symbol, moves right), then
* `inr (inr false)` = back state (rewrites, moves left) → restart the body.

If the body, in round `t`, runs from tape `T t` to tape `T (t+1)` in `k t` steps
exiting with `b t`, then the machine is in the beep state exactly at the times
`s t + k t` with `b t = true` (`beep_iff`), where `s t` is the start of round `t`.

`BBB_ge_of_body`: the compilation obligation reduces to a writer with `n + cw`
states and a single, `n`-independent body fragment satisfying the round spec
with `b t = beepB S (inp n) t`.
-/

namespace BBB

open Frag

variable {Λw Λ : Type}

def bodyMap (Body : Frag Λ Bool) : Λ ⊕ Bool → Λw ⊕ (Λ ⊕ Bool)
  | .inl q => .inr (.inl q)
  | .inr false => .inr (.inl Body.start)
  | .inr true => .inr (.inr true)

def beepQ : Λw ⊕ (Λ ⊕ Bool) := .inr (.inr true)
def backQ : Λw ⊕ (Λ ⊕ Bool) := .inr (.inr false)

variable [Fintype Λw] [DecidableEq Λw] [Fintype Λ] [DecidableEq Λ]

def topM (W : Frag Λw Unit) (Body : Frag Λ Bool) : GTM (Λw ⊕ (Λ ⊕ Bool)) where
  δ
    | .inl q, s =>
      let a := W.δ q s; (a.1, a.2.1, some (a.2.2.elim .inl fun _ => .inr (.inl Body.start)))
    | .inr (.inl q), s => let a := Body.δ q s; (a.1, a.2.1, some (bodyMap Body a.2.2))
    | .inr (.inr true), s => (s, true, some backQ)
    | .inr (.inr false), s => (s, false, some (.inr (.inl Body.start)))
  start := .inl W.start

theorem GTM.cfgAt_add {Γ : Type} [Fintype Γ] [DecidableEq Γ] (M : GTM Γ) (a m : ℕ) :
    M.cfgAt (a + m) = M.step^[m] (M.cfgAt a) := by
  unfold GTM.cfgAt
  rw [show a + m = m + a by omega, Function.iterate_add_apply]

theorem Frag.Runs.pos {Γ E : Type} {A : Frag Γ E} {q t h k e t' h'}
    (hr : A.Runs q t h k e t' h') : 0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := hr.1; simp at this
  · exact hk

section
variable (W : Frag Λw Unit) (Body : Frag Λ Bool)

def liftW (c : FCfg Λw Unit) : GCfg (Λw ⊕ (Λ ⊕ Bool)) :=
  ⟨some (c.state.elim .inl fun _ => .inr (.inl Body.start)), c.tape, c.head⟩

def liftB (c : FCfg Λ Bool) : GCfg (Λw ⊕ (Λ ⊕ Bool)) :=
  ⟨some (bodyMap Body c.state), c.tape, c.head⟩

theorem step_liftW (c : FCfg Λw Unit) (hc : c.state.isLeft = true) :
    (topM W Body).step (liftW Body c) = liftW Body (W.step c) := by
  rcases c with ⟨_ | _, t, h⟩
  · rfl
  · simp at hc

theorem step_liftB (c : FCfg Λ Bool) (hc : c.state.isLeft = true) :
    (topM W Body).step (liftB (Λw := Λw) Body c) = liftB Body (Body.step c) := by
  rcases c with ⟨_ | _, t, h⟩
  · rfl
  · simp at hc

/-- Configuration at the start of a round. -/
def roundCfg (tp : (ℤ → Bool) × ℤ) : GCfg (Λw ⊕ (Λ ⊕ Bool)) :=
  ⟨some (.inr (.inl Body.start)), tp.1, tp.2⟩

theorem body_traj {tp : (ℤ → Bool) × ℤ} {k j : ℕ} {b : Bool} {tp' : (ℤ → Bool) × ℤ}
    (hr : Body.Runs Body.start tp.1 tp.2 k b tp'.1 tp'.2) (hj : j ≤ k) :
    (topM W Body).step^[j] (roundCfg (Λw := Λw) Body tp) =
      liftB Body (Body.step^[j] ⟨.inl Body.start, tp.1, tp.2⟩) :=
  iterate_comm _ _ (liftB (Λw := Λw) Body) (fun c => c.state.isLeft = true)
    (fun c hc => step_liftB W Body c hc) j _ (fun i hi => hr.2 i (by omega))

/-- One round: from `roundCfg (T t)` to `roundCfg (T (t+1))` in `k + (2 if beep)`. -/
theorem round_step {tp tp' : (ℤ → Bool) × ℤ} {k : ℕ} {b : Bool}
    (hr : Body.Runs Body.start tp.1 tp.2 k b tp'.1 tp'.2) :
    (topM W Body).step^[k + if b then 2 else 0] (roundCfg (Λw := Λw) Body tp) =
      roundCfg Body tp' := by
  have hk := body_traj W Body hr le_rfl
  rw [hr.1] at hk
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [hk]; rfl
  · simp only [↓reduceIte]
    rw [show k + 2 = 2 + k by omega, Function.iterate_add_apply, hk]
    simp [liftB, bodyMap, roundCfg, GTM.step, topM, backQ, Function.update_eq_self]

theorem state_in_round {tp tp' : (ℤ → Bool) × ℤ} {k j : ℕ} {b : Bool}
    (hr : Body.Runs Body.start tp.1 tp.2 k b tp'.1 tp'.2)
    (hj : j < k + if b then 2 else 0) :
    ((topM W Body).step^[j] (roundCfg (Λw := Λw) Body tp)).state = some beepQ ↔
      (b = true ∧ j = k) := by
  rcases Nat.lt_or_ge j k with hlt | hge
  · rw [body_traj W Body hr hlt.le]
    have hl := hr.2 j hlt
    simp only [liftB]
    constructor
    · intro h
      revert hl h
      rcases (Body.step^[j] _).state with q | b' <;> simp [bodyMap, beepQ]
    · rintro ⟨_, rfl⟩; omega
  · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
    · rw [body_traj W Body hr le_rfl, hr.1]
      cases b <;> simp [liftB, bodyMap, beepQ]
    · cases b
      · simp at hj; omega
      · obtain rfl : j = k + 1 := by simp at hj; omega
        rw [Function.iterate_succ_apply', body_traj W Body hr le_rfl, hr.1]
        simp [liftB, bodyMap, beepQ, backQ, GTM.step, topM]

end

/-! ## Global timeline -/

section timeline
variable (W : Frag Λw Unit) (Body : Frag Λ Bool)
  (T : ℕ → (ℤ → Bool) × ℤ) (k : ℕ → ℕ) (b : ℕ → Bool) (kw : ℕ)

/-- Start time of round `t`. -/
def sT : ℕ → ℕ
  | 0 => kw
  | t + 1 => sT t + (k t + if b t then 2 else 0)

variable {W Body T k b kw}

theorem sT_succ_gt (hk : ∀ t, 0 < k t) (t : ℕ) : sT k b kw t < sT k b kw (t + 1) := by
  have := hk t
  simp only [sT]; omega

theorem le_sT (hk : ∀ t, 0 < k t) (t : ℕ) : t ≤ sT k b kw t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih => have := sT_succ_gt (kw := kw) (b := b) hk t; omega

theorem find_round (hk : ∀ t, 0 < k t) {τ : ℕ} (hτ : kw ≤ τ) :
    ∃ t, sT k b kw t ≤ τ ∧ τ < sT k b kw (t + 1) := by
  classical
  have ex : ∃ t, τ < sT k b kw (t + 1) :=
    ⟨τ, by have := le_sT (kw := kw) (b := b) hk (τ + 1); omega⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  rcases h : Nat.find ex with _ | t
  · exact hτ
  · have := Nat.find_min ex (show t < Nat.find ex by omega)
    rw [h] at *; omega

variable (hW : W.Runs W.start (fun _ => false) 0 kw () (T 0).1 (T 0).2)
  (hB : ∀ t, Body.Runs Body.start (T t).1 (T t).2 (k t) (b t) (T (t + 1)).1 (T (t + 1)).2)
include hW

theorem writer_phase :
    (topM W Body).cfgAt kw = roundCfg Body (T 0) ∧
      ∀ j < kw, ((topM W Body).cfgAt j).state ≠ some beepQ := by
  have hit : ∀ j ≤ kw, (topM W Body).cfgAt j =
      liftW Body (W.step^[j] ⟨.inl W.start, fun _ => false, 0⟩) := fun j hj =>
    iterate_comm _ _ (liftW Body) (fun c => c.state.isLeft = true)
      (fun c hc => step_liftW W Body c hc) j ⟨.inl W.start, fun _ => false, 0⟩
      (fun i hi => hW.2 i (by omega))
  refine ⟨by rw [hit kw le_rfl, hW.1]; rfl, fun j hj => ?_⟩
  rw [hit j hj.le]
  have := hW.2 j hj
  revert this
  simp only [liftW]
  rcases (W.step^[j] _).state with _ | _ <;> simp [beepQ]

include hB

theorem cfgAt_sT (t : ℕ) : (topM W Body).cfgAt (sT k b kw t) = roundCfg Body (T t) := by
  induction t with
  | zero => exact (writer_phase hW).1
  | succ t ih =>
    simp only [sT]
    rw [GTM.cfgAt_add, ih]
    exact round_step W Body (hB t)

/-- **Exact beep times** of the top machine. -/
theorem beep_iff (τ : ℕ) :
    ((topM W Body).cfgAt τ).state = some beepQ ↔
      ∃ t, b t = true ∧ τ = sT k b kw t + k t := by
  have hk : ∀ t, 0 < k t := fun t => (hB t).pos
  constructor
  · intro hτ
    rcases Nat.lt_or_ge τ kw with hlt | hge
    · exact absurd hτ ((writer_phase hW).2 τ hlt)
    · obtain ⟨t, h1, h2⟩ := find_round (b := b) hk hge
      obtain ⟨j, rfl⟩ : ∃ j, τ = sT k b kw t + j := ⟨τ - sT k b kw t, by omega⟩
      have hj : j < k t + if b t then 2 else 0 := by simp only [sT] at h2; omega
      rw [GTM.cfgAt_add, cfgAt_sT hW hB] at hτ
      obtain ⟨hb, rfl⟩ := (state_in_round W Body (hB t) hj).mp hτ
      exact ⟨t, hb, rfl⟩
  · rintro ⟨t, hb, rfl⟩
    rw [GTM.cfgAt_add, cfgAt_sT hW hB]
    exact (state_in_round W Body (hB t) (by simp [hb])).mpr ⟨hb, rfl⟩

theorem beepTime_strictMono : StrictMono fun t => sT k b kw t + k t := by
  have hk : ∀ t, 0 < k t := fun t => (hB t).pos
  refine strictMono_nat_of_lt_succ fun t => ?_
  have := hk (t + 1)
  simp only [sT]; omega

end timeline

/-! ## Reduction of the compilation obligation -/

/-- **Main theorem, body form.** A fixed body fragment (independent of `n`)
implementing one round of `B`, plus writers with `n + cw` states, give
`BBB (n + c) ≥` runtime of `S^BB` with `c = cw + card Λ + 2`. -/
theorem BBB_ge_of_body (S : OracleMachine) (inp : ℕ → S.Cfg) (Body : Frag Λ Bool) (cw : ℕ)
    (hW : ∀ n, ∃ (Λw : Type) (_ : Fintype Λw) (_ : DecidableEq Λw) (W : Frag Λw Unit),
      Fintype.card Λw = n + cw ∧
      ∃ (T : ℕ → (ℤ → Bool) × ℤ) (k : ℕ → ℕ) (kw : ℕ),
        W.Runs W.start (fun _ => false) 0 kw () (T 0).1 (T 0).2 ∧
        ∀ t, Body.Runs Body.start (T t).1 (T t).2 (k t) (beepB S (inp n) t)
          (T (t + 1)).1 (T (t + 1)).2)
    (n F : ℕ) {r} (htrue : run S (fun k => some (BB k)) F (inp n) = some r) :
    Below r (BBB (n + (cw + (Fintype.card Λ + 2)))) := by
  refine BBB_ge_of_GTM S inp (cw + (Fintype.card Λ + 2)) (fun n => ?_) n F htrue
  obtain ⟨Λw, _, _, W, hcard, T, k, kw, hWr, hBd⟩ := hW n
  refine ⟨Λw ⊕ (Λ ⊕ Bool), inferInstance, inferInstance, topM W Body, beepQ, ?_, ?_⟩
  · simp [Fintype.card_sum, hcard]; omega
  · refine ⟨fun t => sT k (fun t => beepB S (inp n) t) kw t + k t,
      beepTime_strictMono hWr hBd, Nat.add_pos_right _ (hBd 0).pos, fun τ => ?_⟩
    rw [beep_iff hWr hBd]
    simp only [beepB_iff]

end BBB
