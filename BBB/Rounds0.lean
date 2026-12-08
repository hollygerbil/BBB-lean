import BBB.Bits

/-!
# The round loop with a separate first entry

Designed by Claude (Anthropic) under Alon Yuval's direction.
`topM0 W Body s0` is `topM W Body` except that the writer hands over to the body state `s0`
(round 0 starts there), while every later round starts at `Body.start` (as in `topM`).
-/

namespace BBB

open Frag

variable {Λw Λ : Type} [Fintype Λw] [DecidableEq Λw] [Fintype Λ] [DecidableEq Λ]

def topM0 (W : Frag Λw Unit) (Body : Frag Λ Bool) (s0 : Λ) : GTM (Λw ⊕ (Λ ⊕ Bool)) where
  δ
    | .inl q, s =>
      let a := W.δ q s; (a.1, a.2.1, some (a.2.2.elim .inl fun _ => .inr (.inl s0)))
    | .inr (.inl q), s => let a := Body.δ q s; (a.1, a.2.1, some (bodyMap Body a.2.2))
    | .inr (.inr true), s => (s, true, some backQ)
    | .inr (.inr false), s => (s, false, some (.inr (.inl Body.start)))
  start := .inl W.start

section
variable (W : Frag Λw Unit) (Body : Frag Λ Bool) (s0 : Λ)

def liftW0 (c : FCfg Λw Unit) : GCfg (Λw ⊕ (Λ ⊕ Bool)) :=
  ⟨some (c.state.elim .inl fun _ => .inr (.inl s0)), c.tape, c.head⟩

theorem step_liftW0 (c : FCfg Λw Unit) (hc : c.state.isLeft = true) :
    (topM0 W Body s0).step (liftW0 s0 c) = liftW0 s0 (W.step c) := by
  rcases c with ⟨_ | _, t, h⟩
  · rfl
  · simp at hc

theorem step_liftB0 (c : FCfg Λ Bool) (hc : c.state.isLeft = true) :
    (topM0 W Body s0).step (liftB (Λw := Λw) Body c) = liftB Body (Body.step c) := by
  rcases c with ⟨_ | _, t, h⟩
  · rfl
  · simp at hc

/-- Configuration at the start of a round that begins in body state `q`. -/
def roundCfgQ (q : Λ) (tp : (ℤ → Bool) × ℤ) : GCfg (Λw ⊕ (Λ ⊕ Bool)) :=
  ⟨some (.inr (.inl q)), tp.1, tp.2⟩

theorem body_traj0 {q : Λ} {tp : (ℤ → Bool) × ℤ} {k j : ℕ} {b : Bool} {tp' : (ℤ → Bool) × ℤ}
    (hr : Body.Runs q tp.1 tp.2 k b tp'.1 tp'.2) (hj : j ≤ k) :
    (topM0 W Body s0).step^[j] (roundCfgQ (Λw := Λw) q tp) =
      liftB Body (Body.step^[j] ⟨.inl q, tp.1, tp.2⟩) :=
  iterate_comm _ _ (liftB (Λw := Λw) Body) (fun c => c.state.isLeft = true)
    (fun c hc => step_liftB0 W Body s0 c hc) j _ (fun i hi => hr.2 i (by omega))

theorem round_step0 {q : Λ} {tp tp' : (ℤ → Bool) × ℤ} {k : ℕ} {b : Bool}
    (hr : Body.Runs q tp.1 tp.2 k b tp'.1 tp'.2) :
    (topM0 W Body s0).step^[k + if b then 2 else 0] (roundCfgQ (Λw := Λw) q tp) =
      roundCfgQ Body.start tp' := by
  have hk := body_traj0 W Body s0 hr le_rfl
  rw [hr.1] at hk
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [hk]; rfl
  · simp only [↓reduceIte]
    rw [show k + 2 = 2 + k by omega, Function.iterate_add_apply, hk]
    simp [liftB, bodyMap, roundCfgQ, GTM.step, topM0, backQ, Function.update_eq_self]

theorem state_in_round0 {q : Λ} {tp tp' : (ℤ → Bool) × ℤ} {k j : ℕ} {b : Bool}
    (hr : Body.Runs q tp.1 tp.2 k b tp'.1 tp'.2)
    (hj : j < k + if b then 2 else 0) :
    ((topM0 W Body s0).step^[j] (roundCfgQ (Λw := Λw) q tp)).state = some beepQ ↔
      (b = true ∧ j = k) := by
  rcases Nat.lt_or_ge j k with hlt | hge
  · rw [body_traj0 W Body s0 hr hlt.le]
    have hl := hr.2 j hlt
    simp only [liftB]
    constructor
    · intro h
      revert hl h
      rcases (Body.step^[j] _).state with q | b' <;> simp [bodyMap, beepQ]
    · rintro ⟨_, rfl⟩; omega
  · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
    · rw [body_traj0 W Body s0 hr le_rfl, hr.1]
      cases b <;> simp [liftB, bodyMap, beepQ]
    · cases b
      · simp at hj; omega
      · obtain rfl : j = k + 1 := by simp at hj; omega
        rw [Function.iterate_succ_apply', body_traj0 W Body s0 hr le_rfl, hr.1]
        simp [liftB, bodyMap, beepQ, backQ, GTM.step, topM0]

end

section timeline
variable {W : Frag Λw Unit} {Body : Frag Λ Bool} {s0 : Λ}
  {T : ℕ → (ℤ → Bool) × ℤ} {k : ℕ → ℕ} {b : ℕ → Bool} {kw : ℕ}

/-- Start state of round `t`. -/
def stQ (Body : Frag Λ Bool) (s0 : Λ) (t : ℕ) : Λ := if t = 0 then s0 else Body.start

variable (hW : W.Runs W.start (fun _ => false) 0 kw () (T 0).1 (T 0).2)
  (hB : ∀ t, Body.Runs (stQ Body s0 t) (T t).1 (T t).2 (k t) (b t) (T (t + 1)).1 (T (t + 1)).2)
include hW

theorem writer_phase0 :
    (topM0 W Body s0).cfgAt kw = roundCfgQ s0 (T 0) ∧
      ∀ j < kw, ((topM0 W Body s0).cfgAt j).state ≠ some beepQ := by
  have hit : ∀ j ≤ kw, (topM0 W Body s0).cfgAt j =
      liftW0 s0 (W.step^[j] ⟨.inl W.start, fun _ => false, 0⟩) := fun j hj =>
    iterate_comm _ _ (liftW0 s0) (fun c => c.state.isLeft = true)
      (fun c hc => step_liftW0 W Body s0 c hc) j ⟨.inl W.start, fun _ => false, 0⟩
      (fun i hi => hW.2 i (by omega))
  refine ⟨by rw [hit kw le_rfl, hW.1]; rfl, fun j hj => ?_⟩
  rw [hit j hj.le]
  have := hW.2 j hj
  revert this
  simp only [liftW0]
  rcases (W.step^[j] _).state with _ | _ <;> simp [beepQ]

include hB

theorem cfgAt_sT0 (t : ℕ) :
    (topM0 W Body s0).cfgAt (sT k b kw t) = roundCfgQ (stQ Body s0 t) (T t) := by
  induction t with
  | zero => exact (writer_phase0 hW).1
  | succ t ih =>
    simp only [sT]
    rw [GTM.cfgAt_add, ih, round_step0 W Body s0 (hB t)]
    rfl

theorem beep_iff0 (τ : ℕ) :
    ((topM0 W Body s0).cfgAt τ).state = some beepQ ↔
      ∃ t, b t = true ∧ τ = sT k b kw t + k t := by
  have hk : ∀ t, 0 < k t := fun t => (hB t).pos
  constructor
  · intro hτ
    rcases Nat.lt_or_ge τ kw with hlt | hge
    · exact absurd hτ ((writer_phase0 hW).2 τ hlt)
    · obtain ⟨t, h1, h2⟩ := find_round (b := b) hk hge
      obtain ⟨j, rfl⟩ : ∃ j, τ = sT k b kw t + j := ⟨τ - sT k b kw t, by omega⟩
      have hj : j < k t + if b t then 2 else 0 := by simp only [sT] at h2; omega
      rw [GTM.cfgAt_add, cfgAt_sT0 hW hB] at hτ
      obtain ⟨hb, rfl⟩ := (state_in_round0 W Body s0 (hB t) hj).mp hτ
      exact ⟨t, hb, rfl⟩
  · rintro ⟨t, hb, rfl⟩
    rw [GTM.cfgAt_add, cfgAt_sT0 hW hB]
    exact (state_in_round0 W Body s0 (hB t) (by simp [hb])).mpr ⟨hb, rfl⟩

theorem beepTime_strictMono0 : StrictMono fun t => sT k b kw t + k t := by
  have hk : ∀ t, 0 < k t := fun t => (hB t).pos
  refine strictMono_nat_of_lt_succ fun t => ?_
  have := hk (t + 1)
  simp only [sT]; omega

end timeline

theorem le_BBB_of_times {N : ℕ} (B : BeepTM N) (time : ℕ → ℕ) (hmono : StrictMono time)
    (d : ℕ) (hpos : d ≤ time 0) (b : ℕ → Bool)
    (hiff : ∀ τ, τ ∈ B.beepSet ↔ ∃ t, b t = true ∧ τ = time t)
    (hfin : ∃ T, ∀ t > T, b t = false) {t0 : ℕ} (hb : b t0 = true) : t0 + d ≤ BBB N := by
  obtain ⟨T, hT⟩ := hfin
  have hsub : B.beepSet ⊆ time '' Set.Iic T := by
    intro τ hτ
    obtain ⟨t, hbt, rfl⟩ := (hiff τ).mp hτ
    refine ⟨t, ?_, rfl⟩
    by_contra hc
    have := hT t (lt_of_not_ge hc)
    simp_all
  have hq : B.QuasiHalts :=
    ⟨((Set.finite_Iic T).image time).subset hsub, ⟨time t0, (hiff _).mpr ⟨t0, hb, rfl⟩⟩⟩
  have h1 : time t0 ≤ B.lastBeep := le_lastBeep hq ((hiff _).mpr ⟨t0, hb, rfl⟩)
  have h2 : t0 + d ≤ time t0 := by
    have : ∀ t, t + time 0 ≤ time t := fun t => by
      induction t with
      | zero => simp
      | succ t ih => have := hmono (show t < t + 1 by omega); omega
    have := this t0; omega
  have h3 := lastBeep_le_BBB hq
  omega

theorem le_BBB_of_GTM_le {Λ : Type} [Fintype Λ] [DecidableEq Λ] (M : GTM Λ) (qb : Λ)
    (time : ℕ → ℕ) (hmono : StrictMono time) (d : ℕ) (hpos : d ≤ time 0) (b : ℕ → Bool)
    (hiff : ∀ τ, (M.cfgAt τ).state = some qb ↔ ∃ t, b t = true ∧ τ = time t)
    (hfin : ∃ T, ∀ t > T, b t = false) {t0 : ℕ} (hb : b t0 = true) {N : ℕ}
    (hN : Fintype.card Λ ≤ N) : t0 + d ≤ BBB N := by
  have := le_BBB_of_times ((M.pad (N - Fintype.card Λ)).toTM,
    (M.pad (N - Fintype.card Λ)).enum (.inl qb)) time hmono d hpos b
    (by
      rw [GTM.beepSet_toTM]
      intro τ
      rw [Set.mem_setOf_eq, GTM.cfgAt_pad, ← hiff]
      rcases (M.cfgAt τ).state with _ | q <;> simp) hfin hb
  simpa [Fintype.card_sum, show Fintype.card Λ + (N - Fintype.card Λ) = N by omega] using this

/-- **`lt_BBB_of_body` with a separate first entry `s0`** (and the writer's time as margin). -/
theorem le_BBB_of_body0 (W : Frag Λw Unit) (Body : Frag Λ Bool) (s0 : Λ)
    (T : ℕ → (ℤ → Bool) × ℤ) (k : ℕ → ℕ) (b : ℕ → Bool) (kw : ℕ)
    (hW : W.Runs W.start (fun _ => false) 0 kw () (T 0).1 (T 0).2)
    (hB : ∀ t, Body.Runs (stQ Body s0 t) (T t).1 (T t).2 (k t) (b t) (T (t + 1)).1 (T (t + 1)).2)
    (hfin : ∃ T, ∀ t > T, b t = false) {t0 : ℕ} (hb : b t0 = true) {N : ℕ}
    (hN : Fintype.card Λw + (Fintype.card Λ + 2) ≤ N) : t0 + (kw + 1) ≤ BBB N :=
  le_BBB_of_GTM_le (topM0 W Body s0) beepQ (fun t => sT k b kw t + k t)
    (beepTime_strictMono0 hW hB) (kw + 1) (by have := (hB 0).pos; simp [sT]; omega) b
    (beep_iff0 hW hB) hfin hb (by simpa [Fintype.card_sum] using hN)

end BBB
