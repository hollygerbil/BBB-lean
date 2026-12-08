import BBB.V2Query

/-!
# V2: the chain of a round, finitely many beeps, and the beep at round F

Designed by Claude (Anthropic) under Alon Yuval's direction.
`Γ x` = max halting time over the codes `m < 2^2^x` (0 for non-halting codes).
-/

namespace BBB
namespace V2

open Classical

noncomputable def Γ (x : ℕ) : ℕ := (Finset.range (2 ^ 2 ^ x)).sup ht

/-- Some code `m < 2^2^x` halts exactly at microstep `t`. -/
def Hit (t x : ℕ) : Prop := ∃ n < 2 ^ 2 ^ x, HaltAt n t

theorem haltsBy_iff (n t : ℕ) : HaltsBy n t ↔ (∃ i, HaltsBy n i) ∧ ht n ≤ t := by
  constructor
  · intro h
    refine ⟨⟨t, h⟩, ?_⟩
    have hex : ∃ i, HaltsBy n i := ⟨t, h⟩
    simp only [ht, hex, dite_true]
    exact Nat.find_min' hex h
  · rintro ⟨hex, hle⟩
    have := haltAt_ht hex
    exact haltsBy_mono this.2.2 hle

theorem ht_of_haltAt {n t : ℕ} (h : HaltAt n t) : ht n = t :=
  (haltAt_unique (haltAt_ht ⟨t, h.2.2⟩) h)

theorem hv_eq' (n t : ℕ) : hv n t = if ht n ≤ t then ht n else 0 := by
  rw [hv_eq]
  by_cases hex : ∃ i, HaltsBy n i
  · by_cases hh : HaltsBy n t
    · rw [ite_eq_left hh, ite_eq_left ((haltsBy_iff n t).mp hh).2]
    · have : ¬ ht n ≤ t := fun hle => hh ((haltsBy_iff n t).mpr ⟨hex, hle⟩)
      rw [ite_eq_right hh, ite_eq_right this]
  · have h0 : ht n = 0 := by simp [ht, hex]
    have hh : ¬ HaltsBy n t := fun h => hex ⟨t, h⟩
    rw [ite_eq_right hh, h0]; simp

theorem S_le (t M : ℕ) : S t M ≤ t := by
  unfold S
  apply Finset.sup_le
  intro n _
  rw [hv_eq']; split_ifs with h
  · exact h
  · exact Nat.zero_le _

theorem S_eq_of_le {t M : ℕ} (h : (Finset.range M).sup ht ≤ t) : S t M = (Finset.range M).sup ht := by
  unfold S
  apply Finset.sup_congr rfl
  intro n hn
  rw [hv_eq', ite_eq_left ((Finset.le_sup hn).trans h)]

/-- The ideal query: `x ↦ Γ x`. Round `t` with `Γ` of every queried value `≤ t` equals it. -/
theorem iterQ {t : ℕ} (ht1 : 1 ≤ t) : ∀ (k y f : ℕ), (∀ j < k, Γ ((Γ)^[j] y) ≤ t) →
    (qStep t)^[k] (y, f) = (Γ^[k] y,
      if f ≠ 0 then f else if ∃ j < k, Hit t (Γ^[j] y) then 1 else 0)
  | 0, y, f, _ => by by_cases hf : f = 0 <;> simp [hf]
  | k + 1, y, f, h => by
    rw [Function.iterate_succ_apply]
    have hq : qStep t (y, f) = (Γ y, flagF t (2 ^ 2 ^ y) f) := by
      have h0 := h 0 (by omega)
      simp only [Function.iterate_zero, id, Γ] at h0
      simp only [qStep, ghRes_eq ht1, Γ, S_eq_of_le h0]
    rw [hq, iterQ ht1 k (Γ y) _ (fun j hj => by
      have := h (j + 1) (by omega); rwa [Function.iterate_succ_apply] at this)]
    refine Prod.ext (by simp [Function.iterate_succ_apply]) ?_
    simp only [flagF, Hit]
    by_cases hf : f = 0
    · simp only [hf, ne_eq, not_true_eq_false, ite_false]
      by_cases h0 : ∃ n < 2 ^ 2 ^ y, HaltAt n t
      · have : ∃ j ≤ k, ∃ n < 2 ^ 2 ^ Γ^[j] y, HaltAt n t := ⟨0, by omega, by simpa using h0⟩
        simp [h0, this]
      · simp only [h0, ite_false, ne_eq, not_true_eq_false]
        congr 1; apply propext; constructor
        · rintro ⟨j, hj, hh⟩; exact ⟨j + 1, by omega, by rwa [Function.iterate_succ_apply]⟩
        · rintro ⟨j, hj, hh⟩
          rcases j with _ | j
          · exact absurd (by simpa using hh) h0
          · exact ⟨j, by omega, by rwa [Function.iterate_succ_apply] at hh⟩
    · simp [hf]

/-! ## The round from `F` on -/

/-- After the first pass and the final value. -/
noncomputable def X1 : ℕ := Γ^[3] 3
noncomputable def Ffin : ℕ := Γ^[X1] X1

theorem hit_le {t y : ℕ} (h : Hit t y) : t ≤ Γ y := by
  obtain ⟨n, hn, hH⟩ := h
  rw [← ht_of_haltAt hH]
  exact Finset.le_sup (Finset.mem_range.mpr hn)

theorem hit_at_Γ {y : ℕ} (h1 : 1 ≤ Γ y) : Hit (Γ y) y := by
  obtain ⟨n, hn, hnx⟩ := Finset.exists_mem_eq_sup (Finset.range (2 ^ 2 ^ y))
    ⟨0, Finset.mem_range.mpr (by positivity)⟩ ht
  have hΓ : Γ y = ht n := hnx
  have hex : ∃ i, HaltsBy n i := by
    by_contra hne
    have : ht n = 0 := by simp [ht, hne]
    omega
  exact ⟨n, Finset.mem_range.mp hn, hΓ ▸ haltAt_ht hex⟩

section growth
variable (hgrow : ∀ y, 3 ≤ y → y ≤ Γ y)
include hgrow

theorem iter_ge3 : ∀ j y, 3 ≤ y → 3 ≤ Γ^[j] y
  | 0, y, h => h
  | j + 1, y, h => by
    rw [Function.iterate_succ_apply']
    have := iter_ge3 j y h
    exact this.trans (hgrow _ this)

theorem iter_mono {y : ℕ} (hy : 3 ≤ y) : ∀ {j k}, j ≤ k → Γ^[j] y ≤ Γ^[k] y := by
  intro j k hjk
  induction hjk with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hgrow _ (iter_ge3 hgrow _ _ hy))

theorem X1_le_F : X1 ≤ Ffin := by
  have h3 : 3 ≤ X1 := iter_ge3 hgrow 3 3 le_rfl
  exact iter_mono hgrow h3 (Nat.zero_le _)

/-- **Rounds from `F` on.** For `t ≥ F` the round is the ideal chain, and it beeps iff `t = F`. -/
theorem round_late {t : ℕ} (htF : Ffin ≤ t) : ((roundRes t 0).2 ≠ 0 ↔ t = Ffin) := by
  have h3 : 3 ≤ X1 := iter_ge3 hgrow 3 3 le_rfl
  have ht1 : 1 ≤ t := by have := X1_le_F hgrow; omega
  have hp1 : ∀ j < 3, Γ (Γ^[j] 3) ≤ t := by
    intro j hj
    rw [← Function.iterate_succ_apply' Γ j 3]
    exact (iter_mono hgrow le_rfl (show j + 1 ≤ 3 by omega)).trans ((X1_le_F hgrow).trans htF)
  have hp2 : ∀ j < X1, Γ (Γ^[j] X1) ≤ t := by
    intro j hj
    rw [← Function.iterate_succ_apply' Γ j X1]
    exact (iter_mono hgrow h3 (show j + 1 ≤ X1 by omega)).trans htF
  simp only [roundRes, pass]
  rw [iterQ ht1 3 3 0 hp1]
  simp only [ne_eq, not_true_eq_false, ite_false]
  rw [show (Γ^[3] 3) = X1 from rfl, iterQ ht1 X1 X1 _ hp2]
  have hnot : ∀ j y, Hit t (Γ^[j] y) → t ≤ Γ (Γ^[j] y) := fun _ _ h => hit_le h
  constructor
  · intro hb
    by_contra hne
    have hlt : Ffin < t := lt_of_le_of_ne htF (Ne.symm hne)
    apply hb
    have e1 : ¬ ∃ j < 3, Hit t (Γ^[j] 3) := by
      rintro ⟨j, hj, hh⟩
      have := (hnot _ _ hh).trans (hp1 j hj)
      have h2 : Γ (Γ^[j] 3) ≤ Ffin := by
        rw [← Function.iterate_succ_apply' Γ j 3]
        exact (iter_mono hgrow le_rfl (show j + 1 ≤ 3 by omega)).trans (X1_le_F hgrow)
      have := hnot _ _ hh; omega
    have e2 : ¬ ∃ j < X1, Hit t (Γ^[j] X1) := by
      rintro ⟨j, hj, hh⟩
      have h2 : Γ (Γ^[j] X1) ≤ Ffin := by
        rw [← Function.iterate_succ_apply' Γ j X1]
        exact iter_mono hgrow h3 (show j + 1 ≤ X1 by omega)
      have := hnot _ _ hh; omega
    simp [e1, e2]
  · intro hF
    have hlast : Hit t (Γ^[X1 - 1] X1) := by
      have hΓ : Γ (Γ^[X1 - 1] X1) = Ffin := by
        rw [← Function.iterate_succ_apply' Γ (X1 - 1) X1, Nat.succ_eq_add_one,
          show X1 - 1 + 1 = X1 by omega]; rfl
      rw [hF, ← hΓ]
      exact hit_at_Γ (by rw [hΓ]; have := X1_le_F hgrow; omega)
    have : ∃ j < X1, Hit t (Γ^[j] X1) := ⟨X1 - 1, by omega, hlast⟩
    split_ifs <;> simp_all

end growth

end V2
end BBB
