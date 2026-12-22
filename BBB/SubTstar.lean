import BBB.SubChain

/-!
# The 67-state machine satisfies `T* > BB^[BB N] N` for `N ≤ 2 ^ 14`

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the unary counter by Codex (OpenAI).

The first pass starts with five unary counter pairs and a one-bit program.
Four merges bring the program length to at least `2 ^ 128`. The fifth adds
at least `2 * BB N + 5` pairs. Renaming turns this program into the counter
for the second pass. After five initial merges, we can spend two merges for
each iteration of `BB` and still have seven counter pairs left.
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

/-- From a nonempty program the first four lengths reach at least
`4`, `11`, `512` and `2 ^ 128`. -/
theorem four {s : St} (hq : QS s) (hC : 4 ≤ s.C.length) (hp : 1 ≤ s.P.length) :
    ∃ s', After s s' 4 ∧ 2 ^ 128 ≤ s'.P.length := by
  obtain ⟨s1, a1, b1, -, -⟩ := one hq (by omega)
  have := a1.2.2.2
  obtain ⟨s2, a2, -, c2, -⟩ := one a1.2.1 (by omega)
  have := a2.2.2.2
  obtain ⟨s3, a3, -, c3, -⟩ := one a2.2.1 (by omega)
  have := a3.2.2.2
  obtain ⟨s4, a4, -, c4, -⟩ := one a3.2.1 (by omega)
  refine ⟨s4, ((a1.trans a2).trans a3).trans a4, ?_⟩
  have h2 : 11 ≤ s2.P.length := by
    have := c2 (by omega)
    have : 2 ^ 2 ≤ 2 ^ (s1.P.length - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h3 : 512 ≤ s3.P.length := by
    have := c3 (by omega)
    have : 2 ^ 9 ≤ 2 ^ (s2.P.length - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have := c4 (by omega)
  have : 2 ^ 128 ≤ 2 ^ (s3.P.length - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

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
  have q0 : QS s0 := ⟨rfl, Or.inr rfl⟩
  have v0 : s0.C.length = 5 := rfl
  -- The first pass makes a counter long enough for all iterations.
  obtain ⟨s4, a4, x4⟩ := four q0 (by omega) (by decide)
  have := a4.2.2.2
  obtain ⟨s5, a5, -, -, d5⟩ := one a4.2.1 (by omega)
  have := a5.2.2.2
  have x5 := d5 N ((Lb69_mono hN).trans (Lb69_big.trans x4))
  have f5 : s5.flag = false := by rw [a5.2.2.1, a4.2.2.1]; rfl
  obtain ⟨s6, p6, q6, -, l6, -⟩ := query_rn a5.2.1 (by omega) f5
  have v6 : 2 * BB N + 12 ≤ s6.C.length := by omega
  -- The second pass may start with an empty program.
  obtain ⟨s7, a7, b7, -, -⟩ := one q6 (by omega)
  have := a7.2.2.2
  obtain ⟨s11, a11, x11⟩ := four a7.2.1 (by omega) (by omega)
  have := a11.2.2.2
  obtain ⟨s', a', b', hx⟩ := iter N (BB N) s11 a11.2.1 (by omega) (by omega) (by omega)
  have : 7 ≤ s'.C.length := by have := a'.2.2.2; omega
  have path : IPath s0 s' :=
    ((a4.1.trans a5.1).trans p6).trans ((a7.1.trans a11.1).trans a'.1)
  obtain ⟨T', -, hT'⟩ := reach_path path hT
  have : Φ s0 = 6 := rfl
  have : s'.C.length + s'.P.length ≤ Φ s' := by unfold Φ; omega
  omega

theorem Tstar_gt {N : ℕ} (hN : N ≤ 2 ^ 14) {T : ℕ} (hT : IReach s0 T) :
    BB^[BB N] N + 1 ≤ T := (Tstar_bounds hN hT).1

end Sub
end BBB
