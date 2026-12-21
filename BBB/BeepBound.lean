import BBB.Bits
import BBB.GTM
import BBB.TM

/-!
# A finite beep set bounds BBB (generic)

Moved from V3Final.lean (unchanged) so that the main theorem does not depend on the
204/195-state machine files.
-/

namespace BBB

/-! ## Generic: few ones after few steps; BBB from a finite beep set -/

section generic
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- After `n` steps from the blank tape, at most `n` cells hold `true`. -/
theorem GTM.ones_bound (M : GTM Λ) : ∀ n, ∃ F : Finset ℤ, F.card ≤ n ∧
    ∀ x ∉ F, (M.cfgAt n).tape x = false
  | 0 => ⟨∅, by simp, fun x _ => rfl⟩
  | n + 1 => by
    obtain ⟨F, hF, hx⟩ := GTM.ones_bound M n
    refine ⟨insert (M.cfgAt n).head F, le_trans (Finset.card_insert_le _ _) (by omega), ?_⟩
    intro x hxF
    simp only [Finset.mem_insert, not_or] at hxF
    rw [show M.cfgAt (n + 1) = M.step (M.cfgAt n) by
      unfold GTM.cfgAt; rw [Function.iterate_succ_apply']]
    unfold GTM.step
    split
    · exact hx x hxF.2
    · simp only
      rw [Function.update_of_ne hxF.1]; exact hx x hxF.2

/-- `m` ones in a row on the tape at time `n` force `m ≤ n`. -/
theorem GTM.run_le (M : GTM Λ) {n m : ℕ} {x0 : ℤ}
    (h : ∀ i < m, (M.cfgAt n).tape (x0 + i) = true) : m ≤ n := by
  obtain ⟨F, hF, hx⟩ := M.ones_bound n
  have hsub : (Finset.range m).image (fun i : ℕ => x0 + i) ⊆ F := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_range] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    by_contra hn
    have := hx _ hn
    rw [h i hi] at this; simp at this
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at this
  simp at this; omega

/-- A machine whose beep set is finite and contains `τ0`: `τ0 ≤ BBB N` (padding). -/
theorem le_BBB_of_beep (M : GTM Λ) (qb : Λ) (hfin : {τ | (M.cfgAt τ).state = some qb}.Finite)
    {τ0 : ℕ} (h0 : (M.cfgAt τ0).state = some qb) {N : ℕ} (hN : Fintype.card Λ ≤ N) :
    τ0 ≤ BBB N := by
  set M' := M.pad (N - Fintype.card Λ)
  have hset : BeepTM.beepSet (M'.toTM, M'.enum (.inl qb)) = {τ | (M.cfgAt τ).state = some qb} := by
    rw [GTM.beepSet_toTM]
    ext τ
    simp only [Set.mem_setOf_eq, M', GTM.cfgAt_pad]
    rcases (M.cfgAt τ).state with _ | q <;> simp
  have hq : BeepTM.QuasiHalts (M'.toTM, M'.enum (.inl qb)) := by
    rw [BeepTM.QuasiHalts, hset]; exact ⟨hfin, ⟨τ0, h0⟩⟩
  have h1 := le_lastBeep hq (by rw [hset]; exact h0)
  have h2 := lastBeep_le_BBB hq
  have key := le_trans h1 h2
  simpa [Fintype.card_sum, show Fintype.card Λ + (N - Fintype.card Λ) = N by omega] using key

end generic

end BBB
