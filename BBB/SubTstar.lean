import BBB.SubChain

/-!
# sub100: `T* > BB^[BB N] N` for `N ≤ 2 ^ 14`

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 71-state construction by Codex (OpenAI).

The first pass starts with `C = 110`. Five merges give `|P| ≥ 2 ^ 64 ≥ Lb N`
and the sixth gives `|P| ≥ BB N + 2`. The seventh query renames, so the second
pass has at least `2 ^ (BB N + 6)` merges. Five merges suffice to start the
iteration. Each step then takes two merges, with two more to spare.
-/

namespace BBB
namespace Sub

open V2 Classical

theorem Lb_mono {a b : ℕ} (h : a ≤ b) : Lb a ≤ Lb b := by
  unfold Lb nS
  have h1 : 1 + 32 * (a + 1) ≤ 1 + 32 * (b + 1) := by omega
  have h2 : 16 * (1 + 32 * (a + 1)) + 1 ≤ 16 * (1 + 32 * (b + 1)) + 1 := by omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h2

theorem Lb_le4 : ∀ y, 70 ≤ y → 4 * Lb y ≤ 2 ^ y := by
  intro y hy
  induction y, hy using Nat.le_induction with
  | base => norm_num [Lb, nS]
  | succ y hy ih =>
    rw [pow_succ]
    have : Lb (y + 1) ≤ 2 * Lb y := by unfold Lb nS; nlinarith
    omega

/-- `k` merges from `s` to `s'` in the ideal run. -/
def After (s s' : St) (k : ℕ) : Prop :=
  IPath s s' ∧ QS s' ∧ s'.flag = s.flag ∧ ofBits s'.C.reverse + k = ofBits s.C.reverse ∧
    s'.C.length = s.C.length

theorem After.trans {a b c : St} {k l : ℕ} (h1 : After a b k) (h2 : After b c l) :
    After a c (k + l) :=
  ⟨h1.1.trans h2.1, h2.2.1, h2.2.2.1.trans h1.2.2.1, by have := h1.2.2.2.1; have := h2.2.2.2.1; omega,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem one {s : St} (hq : QS s) (hC : ofBits s.C.reverse ≠ 0) :
    ∃ s'', After s s'' 1 ∧ s.P.length + 2 ≤ s''.P.length ∧
      (3 ≤ s.P.length → s.P.length + 2 + 2 ^ (s.P.length - 2) ≤ s''.P.length) ∧
      (∀ m, Lb m ≤ s.P.length → BB m + 2 ≤ s''.P.length) := by
  obtain ⟨s'', h1, h2, h3, h4, h5, h6⟩ := query hq hC
  refine ⟨s'', ⟨h1, h2, h3, h4, h5⟩, by omega, ?_, ?_⟩
  · intro hl
    rcases hq.2 with h | h
    · rw [h] at hl; simp at hl
    · have := G_grow h hl; omega
  · intro m hm
    rcases hq.2 with h | h
    · rw [h] at hm
      have : 0 < Lb m := by unfold Lb nS; positivity
      simp at hm; omega
    · have := G_BB h hm; omega

/-- Keeping both summands in the growth bound gives lengths at least
2, 4, 10, 256 and `2 ^ 64` after five merges. -/
theorem five {s : St} (hq : QS s) (hC : 5 ≤ ofBits s.C.reverse) :
    ∃ s', After s s' 5 ∧ 2 ^ 64 ≤ s'.P.length := by
  obtain ⟨s1, a1, b1, -, -⟩ := one hq (by omega)
  obtain ⟨s2, a2, b2, -, -⟩ := one a1.2.1 (by have := a1.2.2.2.1; omega)
  obtain ⟨s3, a3, -, c3, -⟩ := one a2.2.1 (by have := a1.2.2.2.1; have := a2.2.2.2.1; omega)
  obtain ⟨s4, a4, -, c4, -⟩ := one a3.2.1 (by
    have := a1.2.2.2.1; have := a2.2.2.2.1; have := a3.2.2.2.1; omega)
  obtain ⟨s5, a5, -, c5, -⟩ := one a4.2.1 (by
    have := a1.2.2.2.1; have := a2.2.2.2.1; have := a3.2.2.2.1; have := a4.2.2.2.1; omega)
  refine ⟨s5, ((((a1.trans a2).trans a3).trans a4).trans a5), ?_⟩
  have h3 : 10 ≤ s3.P.length := by
    have := c3 (by omega)
    have : 2 ^ 2 ≤ 2 ^ (s2.P.length - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h4 : 256 ≤ s4.P.length := by
    have := c4 (by omega)
    have : 2 ^ 8 ≤ 2 ^ (s3.P.length - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have := c5 (by omega)
  have : 2 ^ 64 ≤ 2 ^ (s4.P.length - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem two {s : St} (hq : QS s) (hC : 2 ≤ ofBits s.C.reverse) (hx : 2 ^ 14 ≤ s.P.length)
    {y : ℕ} (hy : y ≤ s.P.length) :
    ∃ s', After s s' 2 ∧ BB y + 2 ≤ s'.P.length ∧ 2 ^ 14 ≤ s'.P.length := by
  obtain ⟨s1, a1, b1, c1, -⟩ := one hq (by omega)
  have hL : Lb y ≤ s1.P.length := by
    have h1 := c1 (by omega)
    have h2 := Lb_le4 s.P.length (by omega)
    have h3 := Lb_mono hy
    have e : 2 ^ s.P.length = 4 * 2 ^ (s.P.length - 2) := by
      rw [show s.P.length = (s.P.length - 2) + 2 by omega, pow_add]; simp; ring
    omega
  obtain ⟨s2, a2, b2, -, d2⟩ := one a1.2.1 (by have := a1.2.2.2.1; omega)
  exact ⟨s2, a1.trans a2, d2 y hL, by omega⟩

theorem iter (N : ℕ) : ∀ j (s : St), QS s → 2 * j ≤ ofBits s.C.reverse → 2 ^ 14 ≤ s.P.length →
    N ≤ s.P.length → ∃ s', After s s' (2 * j) ∧ BB^[j] N ≤ s'.P.length ∧ 2 ^ 14 ≤ s'.P.length
  | 0, s, hq, _, hx, hN => ⟨s, ⟨.refl s, hq, rfl, rfl, rfl⟩, by simpa using hN, hx⟩
  | j + 1, s, hq, hC, hx, hN => by
    obtain ⟨s', a1, b1, c1⟩ := iter N j s hq (by omega) hx hN
    obtain ⟨s'', a2, b2, c2⟩ := two a1.2.1 (by have := a1.2.2.2.1; omega) c1 b1
    refine ⟨s'', by simpa [Nat.mul_succ] using a1.trans a2, ?_, c2⟩
    rw [Function.iterate_succ_apply']; omega

theorem head_bit {l : List Bool} (h : l.head? = some true) :
    2 ^ (l.length - 1) ≤ ofBits l.reverse := by
  obtain ⟨t, rfl⟩ : ∃ t, l = true :: t := by
    rcases l with _ | ⟨a, t⟩
    · simp at h
    · simp at h; exact ⟨t, by rw [h]⟩
  rw [List.reverse_cons, ofBits_append_single]; simp

/-- **The ideal round consumes more than `BB^[BB N] N` pairs.** -/
theorem Tstar_gt {N : ℕ} (hN : N ≤ 2 ^ 14) {T : ℕ} (hT : IReach s0 T) :
    BB^[BB N] N + 1 ≤ T := by
  have q0 : QS s0 := ⟨rfl, Or.inl rfl⟩
  have v0 : ofBits s0.C.reverse = 6 := by decide
  -- pass 1
  obtain ⟨s5, a5, x5⟩ := five q0 (by omega)
  obtain ⟨s6, a6, -, -, d6⟩ := one a5.2.1 (by have := a5.2.2.2.1; omega)
  have hL : Lb (2 ^ 14) ≤ 2 ^ 64 := by norm_num [Lb, nS]
  have x6 := d6 N ((Lb_mono hN).trans (hL.trans x5))
  have v6 : ofBits s6.C.reverse = 0 := by have := a5.2.2.2.1; have := a6.2.2.2.1; omega
  have f6 : s6.flag = false := by rw [a6.2.2.1, a5.2.2.1]; rfl
  obtain ⟨s7, p7, q7, f7, l7, h7⟩ := query_rn a6.2.1 v6 f6
  -- pass 2
  have v7 : 2 * BB N + 7 ≤ ofBits s7.C.reverse := by
    have h1 := head_bit h7
    have h2 : BB N + 6 ≤ s7.C.length - 1 := by
      have := a6.2.2.2.2; have := a5.2.2.2.2; have : s0.C.length = 3 := rfl; omega
    have h3 : 2 ^ (BB N + 6) ≤ 2 ^ (s7.C.length - 1) := Nat.pow_le_pow_right (by norm_num) h2
    have h4 : BB N < 2 ^ BB N := Nat.lt_two_pow_self
    have h5 : 2 ^ (BB N + 6) = 64 * 2 ^ BB N := by rw [pow_add]; ring
    omega
  obtain ⟨s12, a12, x12⟩ := five q7 (by omega)
  have x12' : 2 ^ 14 ≤ s12.P.length := by omega
  obtain ⟨s', a', b', c'⟩ := iter N (BB N) s12 a12.2.1 (by have := a12.2.2.2.1; omega) x12'
    (le_trans hN x12')
  obtain ⟨u1, e1, f1, -, -⟩ := one a'.2.1 (by have := a12.2.2.2.1; have := a'.2.2.2.1; omega)
  obtain ⟨u2, e2, f2, -, -⟩ := one e1.2.1 (by
    have := a12.2.2.2.1; have := a'.2.2.2.1; have := e1.2.2.2.1; omega)
  have path : IPath s0 u2 :=
    ((a5.1.trans a6.1).trans p7).trans (((a12.1.trans a'.1).trans e1.1).trans e2.1)
  obtain ⟨T', -, hT'⟩ := reach_path path hT
  have : Φ s0 = 3 := rfl
  have : u2.P.length ≤ Φ u2 := by unfold Φ; omega
  omega

end Sub
end BBB
