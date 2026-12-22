import BBB.SubChain

/-!
# The 54-state machine satisfies `T* > BB^[BB N] N` for `N ≤ 2 ^ 14`

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the unary counter by Codex (OpenAI).

The first pass starts with seven unary counter pairs and sixteen program bits set to one.
Four merges suffice to reach length `2 ^ 73`. The fifth adds at least
`2 * BB N + 5` pairs. After the two remaining merges, renaming turns the
program into the counter for the second pass, with enough pairs for two
merges per iteration of `BB`.
-/

namespace BBB
namespace Sub

open V2

/-- `k` merges from `s` to `s'` in the ideal run. -/
def After (s s' : St) (k : ℕ) : Prop :=
  IPath s s' ∧ QS s' ∧ s'.flag = s.flag ∧ s'.C.length + k = s.C.length

theorem After.trans {a b c : St} {k l : ℕ} (h1 : After a b k) (h2 : After b c l) :
    After a c (k + l) :=
  ⟨h1.1.trans h2.1, h2.2.1, h2.2.2.1.trans h1.2.2.1, by
    have := h1.2.2.2
    have := h2.2.2.2
    omega⟩

theorem one {s : St} (hq : QS s) (hC : s.C.length ≠ 0) :
    ∃ s', After s s' 1 ∧ s.P.length + 3 + 2 ^ s.P.length ≤ s'.P.length ∧
      (∀ m, 2 * Lb69 m ≤ s.P.length → s.P.length + 5 + 2 * BB m ≤ s'.P.length) := by
  obtain ⟨s', h1, h2, h3, h4, h5⟩ := query hq hC
  refine ⟨s', ⟨h1, h2, h3, h4⟩, by have := G_grow hq.2; omega, ?_⟩
  intro m hm
  have := G_BB hq.2 hm
  omega

/-- Four merges reach length `2 ^ 73` on either pass. -/
theorem four {s : St} (hq : QS s) (hC : 4 ≤ s.C.length) :
    ∃ s', After s s' 4 ∧ 2 ^ 73 ≤ s'.P.length := by
  obtain ⟨s1, a1, b1, -⟩ := one hq (by omega)
  have := a1.2.2.2
  have h1 : 4 ≤ s1.P.length := by have := Nat.one_le_two_pow (n := s.P.length); omega
  obtain ⟨s2, a2, b2, -⟩ := one a1.2.1 (by omega)
  have := a2.2.2.2
  have h2 : 8 ≤ s2.P.length := by have := Nat.one_le_two_pow (n := s1.P.length); omega
  obtain ⟨s3, a3, b3, -⟩ := one a2.2.1 (by omega)
  have := a3.2.2.2
  have h3 : 73 ≤ s3.P.length := by
    have : 2 ^ 8 ≤ 2 ^ s2.P.length := Nat.pow_le_pow_right (by decide) h2
    omega
  obtain ⟨s4, a4, b4, -⟩ := one a3.2.1 (by omega)
  refine ⟨s4, (a1.trans a2).trans (a3.trans a4), ?_⟩
  have : 2 ^ 73 ≤ 2 ^ s3.P.length := Nat.pow_le_pow_right (by decide) h3
  omega

theorem two {s : St} (hq : QS s) (hC : 2 ≤ s.C.length) (hx : 2 ^ 14 ≤ s.P.length)
    {y : ℕ} (hy : y ≤ s.P.length) :
    ∃ s', After s s' 2 ∧ BB y + 2 ≤ s'.P.length ∧ 2 ^ 14 ≤ s'.P.length := by
  obtain ⟨s1, a1, b1, -⟩ := one hq (by omega)
  have hL : 2 * Lb69 y ≤ s1.P.length := by
    have := Lb69_le4 s.P.length (by omega)
    have := Lb69_mono hy
    omega
  obtain ⟨s2, a2, b2, d2⟩ := one a1.2.1 (by have := a1.2.2.2; omega)
  have := d2 y hL
  have := Nat.one_le_two_pow (n := s.P.length)
  exact ⟨s2, a1.trans a2, by omega, by omega⟩

theorem iter (N : ℕ) : ∀ j (s : St), QS s → 2 * j ≤ s.C.length → 2 ^ 14 ≤ s.P.length →
    N ≤ s.P.length → ∃ s', After s s' (2 * j) ∧ BB^[j] N ≤ s'.P.length ∧ 2 ^ 14 ≤ s'.P.length
  | 0, s, hq, _, hx, hN => ⟨s, ⟨.refl s, hq, rfl, rfl⟩, by simpa using hN, hx⟩
  | j + 1, s, hq, hC, hx, hN => by
    obtain ⟨s', a1, b1, c1⟩ := iter N j s hq (by omega) hx hN
    obtain ⟨s'', a2, b2, c2⟩ := two a1.2.1 (by have := a1.2.2.2; omega) c1 b1
    refine ⟨s'', by simpa [Nat.mul_succ] using a1.trans a2, ?_, c2⟩
    rw [Function.iterate_succ_apply']
    omega

theorem finish_counter : ∀ n (s : St), QS s → s.C.length = n →
    ∃ s', After s s' n ∧ s.P.length ≤ s'.P.length
  | 0, s, hq, _ => ⟨s, ⟨.refl s, hq, rfl, rfl⟩, le_rfl⟩
  | n + 1, s, hq, hc => by
    obtain ⟨t, a, ht, -⟩ := one hq (by omega)
    obtain ⟨u, b, hu⟩ := finish_counter n t a.2.1 (by have := a.2.2.2; omega)
    have := Nat.one_le_two_pow (n := s.P.length)
    exact ⟨u, by simpa [Nat.add_comm] using a.trans b, by omega⟩

/-- The final query has more than enough bits to force a late beep. -/
theorem Tstar_bounds {N : ℕ} (hN : N ≤ 2 ^ 14) :
    ∃ s, Final s ∧ BB^[BB N] N ≤ s.P.length ∧ 2 ^ 14 ≤ s.P.length := by
  have v0 : s0.C.length = 7 := rfl
  have q0 : QS s0 := ⟨rfl, [], 16, rfl, by decide, by decide⟩
  -- The first pass makes a counter long enough for every iteration.
  obtain ⟨s4, a4, x4⟩ := four q0 (by omega)
  have := a4.2.2.2
  obtain ⟨s5, a5, -, d5⟩ := one a4.2.1 (by omega)
  have := a5.2.2.2
  have lb : 2 * Lb69 (2 ^ 14) ≤ 2 ^ 73 := by norm_num [Lb69, nS]
  have x5 := d5 N (by have := Lb69_mono hN; omega)
  have f5 : s5.flag = false := by rw [a5.2.2.1, a4.2.2.1]; rfl
  obtain ⟨s7, a7, x7⟩ := finish_counter _ s5 a5.2.1 rfl
  have hc7 : s7.C.length = 0 := by have := a7.2.2.2; omega
  have hf7 : s7.flag = false := a7.2.2.1.trans f5
  obtain ⟨s8, p8, q8, f8, l8, -⟩ := query_rn a7.2.1 hc7 hf7
  have v8 : 2 * BB N + 13 ≤ s8.C.length := by omega
  obtain ⟨s12, a12, x12⟩ := four q8 (by omega)
  have := a12.2.2.2
  obtain ⟨s', a', b', hx⟩ := iter N (BB N) s12 a12.2.1 (by omega) (by omega) (by omega)
  have path : IPath s0 s' :=
    (((a4.1.trans a5.1).trans a7.1).trans p8).trans (a12.1.trans a'.1)
  obtain ⟨z, az, hz⟩ := finish_counter _ s' a'.2.1 rfl
  have hf : z.flag = true := by rw [az.2.2.1, a'.2.2.1, a12.2.2.1, f8]
  have hc : z.C = [] := List.length_eq_zero_iff.mp (by have := az.2.2.2; omega)
  exact ⟨z, ⟨path.trans az.1, az.2.1, hf, hc⟩, b'.trans hz, hx.trans hz⟩

theorem Tstar_gt {N : ℕ} (hN : N ≤ 2 ^ 14) {T : ℕ} (hT : IReach s0 T) :
    BB^[BB N] N + 1 ≤ T := by
  obtain ⟨s, h, hn, -⟩ := Tstar_bounds hN
  have := h.cost hT
  have := Nat.lt_two_pow_self (n := s.P.length)
  omega

end Sub
end BBB
