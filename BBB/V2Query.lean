import BBB.V2Guest

/-!
# V2: one query = max of halting times, and the exact-halt flag

Designed by Claude (Anthropic) under Alon Yuval's direction.
-/

namespace BBB
namespace V2

open Classical

/-- Halting time of guest `n` (first halted index), or 0 if it never halts. -/
noncomputable def ht (n : ℕ) : ℕ := if h : ∃ i, HaltsBy n i then Nat.find h else 0

theorem haltAt_ht {n : ℕ} (h : ∃ i, HaltsBy n i) : HaltAt n (ht n) := by
  have hpos : 1 ≤ Nat.find h := by
    by_contra h0
    have : Nat.find h = 0 := by omega
    exact not_haltsBy_zero n (this ▸ Nat.find_spec h)
  simp only [ht, h, dite_true]
  exact ⟨hpos, Nat.find_min h (by omega), Nat.find_spec h⟩

theorem haltAt_unique {n i j : ℕ} (hi : HaltAt n i) (hj : HaltAt n j) : i = j := by
  obtain ⟨_, hni, hhi⟩ := hi
  obtain ⟨_, hnj, hhj⟩ := hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hnj (haltsBy_mono hhi (by omega))
  · exact hni (haltsBy_mono hhj (by omega))

/-- `hv n t` = halting time if the guest halts within `t` microsteps, else 0. -/
theorem hv_eq (n t : ℕ) : hv n t = if HaltsBy n t then ht n else 0 := by
  unfold hv
  rcases run_spec n t 0 with ⟨hn, hX, _⟩ | ⟨i, _, hH, hX, _⟩
  · rw [hX, if_neg hn]
  · have hex : ∃ i, HaltsBy n i := ⟨i, hH.2.2⟩
    rw [hX, if_pos (haltsBy_mono hH.2.2 (by omega)), haltAt_unique hH (haltAt_ht hex)]
    simp

/-- Max of the halting values over the codes `n < M`. -/
def S (t M : ℕ) : ℕ := (Finset.range M).sup (fun n => hv n t)

theorem S_succ (t M : ℕ) : S t (M + 1) = max (hv M t) (S t M) := by
  simp only [S, Finset.range_add_one, Finset.sup_insert]

/-- The flag after the codes `n < M`, starting from `f`. -/
noncomputable def flagF (t M f : ℕ) : ℕ :=
  if f ≠ 0 then f else if ∃ n < M, HaltAt n t then 1 else 0

theorem ghStep_eq {t : ℕ} (ht1 : 1 ≤ t) (n a f : ℕ) :
    ghStep t n (a, f) = (max a (hv n t), if HaltAt n t ∧ f = 0 then 1 else f) := by
  simp only [ghStep, runN_eq, Xf_max]
  congr 1
  have : (gst n t).cnt = 0 ↔ HaltAt n t := by
    rw [cnt_zero_iff]; constructor
    · rintro (h | h)
      · omega
      · exact h
    · exact .inr
  simp only [this]

theorem down_ghStep {t : ℕ} (ht1 : 1 ≤ t) : ∀ M a f,
    down (ghStep t) M (a, f) = (max a (S t M), flagF t M f)
  | 0, a, f => by
    simp only [down, S, Finset.range_zero, Finset.sup_empty, flagF]
    by_cases hf : f = 0 <;> simp [hf]
  | M + 1, a, f => by
    simp only [down]
    rw [ghStep_eq ht1, down_ghStep ht1 M, S_succ]
    refine Prod.ext (by simp only; omega) ?_
    simp only [flagF]
    by_cases hf : f = 0
    · by_cases hM : HaltAt M t
      · simp only [hM, hf, and_self, ite_true, ne_eq, one_ne_zero, not_false_eq_true]
        have : ∃ n ≤ M, HaltAt n t := ⟨M, le_rfl, hM⟩
        simp [this]
      · simp only [hM, hf, false_and, ite_false, ne_eq, not_true_eq_false]
        congr 1
        apply propext; constructor
        · rintro ⟨n, hn, h⟩; exact ⟨n, by omega, h⟩
        · rintro ⟨n, hn, h⟩
          refine ⟨n, ?_, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h' | h'
          · exact h'
          · subst h'; exact absurd h hM
    · by_cases hM : HaltAt M t <;> simp [hM, hf]

/-- **One query.** For `t ≥ 1`: the result is the max of the halting values over all codes
`m < 2^2^x`, and the flag is raised iff some such code halts exactly at `t`. -/
theorem ghRes_eq {t : ℕ} (ht1 : 1 ≤ t) (x f : ℕ) :
    ghRes t x f = (S t (2 ^ 2 ^ x), flagF t (2 ^ 2 ^ x) f) := by
  rw [ghRes, down_ghStep ht1]; simp

end V2
end BBB
