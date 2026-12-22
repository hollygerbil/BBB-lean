import BBB.SubChain

/-!
# The 57-state machine satisfies `T* > BB^[BB N] N` for `N ≤ 2 ^ 14`

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the unary counter by Codex (OpenAI).

The first pass starts with four unary counter pairs and program bits `[0, 1]`.
Three merges bring the program length to at least `2 ^ 73`. The fourth adds
at least `2 * BB N + 5` pairs. Renaming turns this program into the counter
for the second pass. After four initial merges, we can spend two merges for
each iteration of `BB` and still have nine counter pairs left.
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
    ∃ s', After s s' 1 ∧ s.P.length + 3 ≤ s'.P.length ∧
      (3 ≤ s.P.length → s.P.length + 3 + 2 ^ (s.P.length - 2) ≤ s'.P.length) ∧
      (∀ m, Lb69 m ≤ s.P.length → s.P.length + 5 + 2 * BB m ≤ s'.P.length) := by
  obtain ⟨s', h1, h2, h3, h4, h5⟩ := query hq hC
  refine ⟨s', ⟨h1, h2, h3, h4⟩, by omega, ?_, ?_⟩
  · intro hl
    rcases hq.2 with h | h
    · simp [h] at hl
    · have := G_grow h hl
      omega
  · intro m hm
    rcases hq.2 with h | h
    · have : 0 < Lb69 m := by unfold Lb69 nS; positivity
      simp [h] at hm
      omega
    · have := G_BB h hm
      omega

/-- From a program of length at least eight, the next two lengths are at least
`75` and `2 ^ 73`. -/
theorem two_from_eight {s2 : St} (hq : QS s2) (hC : 2 ≤ s2.C.length)
    (h2 : 8 ≤ s2.P.length) : ∃ s4, After s2 s4 2 ∧ 2 ^ 73 ≤ s4.P.length := by
  obtain ⟨s3, a3, -, c3, -⟩ := one hq (by omega)
  have := a3.2.2.2
  obtain ⟨s4, a4, -, c4, -⟩ := one a3.2.1 (by omega)
  refine ⟨s4, a3.trans a4, ?_⟩
  have h3 : 75 ≤ s3.P.length := by
    have := c3 (by omega)
    have : 2 ^ 6 ≤ 2 ^ (s2.P.length - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have := c4 (by omega)
  have : 2 ^ 73 ≤ 2 ^ (s3.P.length - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The first merge makes a program of length nine. -/
theorem three_initial : ∃ s, After s0 s 3 ∧ 2 ^ 73 ≤ s.P.length := by
  have q0 : QS s0 := ⟨rfl, Or.inr rfl⟩
  obtain ⟨s1, p, hq, hf, hc, hl⟩ := query q0 (by decide)
  have a1 : After s0 s1 1 := ⟨p, hq, hf, hc⟩
  change s1.P.length = 2 + 3 + G [false, true] at hl
  rw [seed_usage] at hl
  change s1.C.length + 1 = 4 at hc
  obtain ⟨s3, a3, h3⟩ := two_from_eight hq (by omega) (by omega)
  exact ⟨s3, a1.trans a3, h3⟩

/-- The second pass can start with the empty program. Two merges
suffice to bring its length to at least eight. -/
theorem four {s : St} (hq : QS s) (hC : 4 ≤ s.C.length) :
    ∃ s', After s s' 4 ∧ 2 ^ 73 ≤ s'.P.length := by
  obtain ⟨s1, a1, b1, -, -⟩ := one hq (by omega)
  have := a1.2.2.2
  obtain ⟨s2, a2, -, c2, -⟩ := one a1.2.1 (by omega)
  have := a2.2.2.2
  have h2 : 8 ≤ s2.P.length := by
    have := c2 (by omega)
    have : 2 ^ 1 ≤ 2 ^ (s1.P.length - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨s4, a4, h4⟩ := two_from_eight a2.2.1 (by omega) h2
  exact ⟨s4, (a1.trans a2).trans a4, h4⟩

theorem two {s : St} (hq : QS s) (hC : 2 ≤ s.C.length) (hx : 2 ^ 14 ≤ s.P.length)
    {y : ℕ} (hy : y ≤ s.P.length) :
    ∃ s', After s s' 2 ∧ BB y + 2 ≤ s'.P.length ∧ 2 ^ 14 ≤ s'.P.length := by
  obtain ⟨s1, a1, b1, c1, -⟩ := one hq (by omega)
  have hL : Lb69 y ≤ s1.P.length := by
    have h1 := c1 (by omega)
    have h2 := Lb69_le4 s.P.length (by omega)
    have h3 := Lb69_mono hy
    have e : 2 ^ s.P.length = 4 * 2 ^ (s.P.length - 2) := by
      rw [show s.P.length = (s.P.length - 2) + 2 by omega, pow_add]; simp; ring
    omega
  obtain ⟨s2, a2, b2, -, d2⟩ := one a1.2.1 (by have := a1.2.2.2; omega)
  have := d2 y hL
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

/-- The ideal round consumes more than `BB^[BB N] N` pairs. -/
theorem Tstar_bounds {N : ℕ} (hN : N ≤ 2 ^ 14) {T : ℕ} (hT : IReach s0 T) :
    BB^[BB N] N + 1 ≤ T ∧ 2 ^ 14 ≤ T := by
  have v0 : s0.C.length = 4 := rfl
  -- The first pass makes a counter long enough for all iterations.
  obtain ⟨s3, a3, x3⟩ := three_initial
  have := a3.2.2.2
  obtain ⟨s4, a4, -, -, d4⟩ := one a3.2.1 (by omega)
  have := a4.2.2.2
  have lb : Lb69 (2 ^ 14) ≤ 2 ^ 73 := by norm_num [Lb69, nS]
  have x4 := d4 N ((Lb69_mono hN).trans (lb.trans x3))
  have f4 : s4.flag = false := by rw [a4.2.2.1, a3.2.2.1]; rfl
  obtain ⟨s5, p5, q5, -, l5, -⟩ := query_rn a4.2.1 (by omega) f4
  have v5 : 2 * BB N + 13 ≤ s5.C.length := by omega
  -- The second pass may start with an empty program.
  obtain ⟨s9, a9, x9⟩ := four q5 (by omega)
  have := a9.2.2.2
  obtain ⟨s', a', b', hx⟩ := iter N (BB N) s9 a9.2.1 (by omega) (by omega) (by omega)
  have : 9 ≤ s'.C.length := by have := a'.2.2.2; omega
  have path : IPath s0 s' :=
    ((a3.1.trans a4.1).trans p5).trans (a9.1.trans a'.1)
  obtain ⟨T', -, hT'⟩ := reach_path path hT
  have : Φ s0 = 6 := rfl
  have : s'.C.length + s'.P.length ≤ Φ s' := by unfold Φ; omega
  omega

theorem Tstar_gt {N : ℕ} (hN : N ≤ 2 ^ 14) {T : ℕ} (hT : IReach s0 T) :
    BB^[BB N] N + 1 ≤ T := (Tstar_bounds hN hT).1

end Sub
end BBB
