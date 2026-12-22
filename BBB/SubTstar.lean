import BBB.SubChain

/-!
# The three passes and the number of Busy Beaver iterations

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the unary counter by Codex (OpenAI).

The initial merge gives at least six unary pairs for the middle pass.
Its first three merges give lengths at least 6, 70 and `2 ^ 70`.
The middle pass ends with enough unary pairs for two merges per
iteration of `BB` in the last pass.
-/

namespace BBB
namespace Sub

open V2

/-- `k` merges from `s` to `s'` in the ideal run. -/
def After (s s' : St) (k : ℕ) : Prop :=
  IPath s s' ∧ QS s' ∧ s'.flag = s.flag ∧ s'.C + k = s.C

theorem After.trans {a b c : St} {k l : ℕ} (h1 : After a b k) (h2 : After b c l) :
    After a c (k + l) :=
  ⟨h1.1.trans h2.1, h2.2.1, h2.2.2.1.trans h1.2.2.1, by
    have := h1.2.2.2
    have := h2.2.2.2
    omega⟩

theorem one {s : St} (hq : QS s) (hC : s.C ≠ 0) :
    ∃ s', After s s' 1 ∧ s.P.length + 2 ^ s.P.length ≤ s'.P.length ∧
      (∀ m, Lb69 m < s.P.length → s.P.length + 3 + 2 * BB m ≤ s'.P.length) := by
  obtain ⟨s', h1, h2, h3, h4, h5⟩ := query hq hC
  refine ⟨s', ⟨h1, h2, h3, h4⟩, by have := G_grow hq; omega, ?_⟩
  intro m hm
  have := G_BB hq hm
  omega

theorem three {s : St} (hP : s.P = [true, true]) (hC : 3 ≤ s.C) :
    ∃ s', After s s' 3 ∧ 2 ^ 70 ≤ s'.P.length := by
  obtain ⟨s1, a1, l1, -⟩ := one (s := s) (by simp [QS, hP]) (by omega)
  rw [hP] at l1
  have h1 : 6 ≤ s1.P.length := l1
  obtain ⟨s2, a2, l2, -⟩ := one a1.2.1 (by have := a1.2.2.2; omega)
  have h2 : 70 ≤ s2.P.length := by
    have : 2 ^ 6 ≤ 2 ^ s1.P.length := Nat.pow_le_pow_right (by decide) h1
    omega
  obtain ⟨s3, a3, l3, -⟩ := one a2.2.1 (by have := a1.2.2.2; have := a2.2.2.2; omega)
  refine ⟨s3, (a1.trans a2).trans a3, ?_⟩
  have : 2 ^ 70 ≤ 2 ^ s2.P.length := Nat.pow_le_pow_right (by decide) h2
  omega

theorem two {s : St} (hq : QS s) (hC : 2 ≤ s.C) (hx : 2 ^ 14 ≤ s.P.length)
    {y : ℕ} (hy : y ≤ s.P.length) :
    ∃ s', After s s' 2 ∧ BB y + 2 ≤ s'.P.length ∧ 2 ^ 14 ≤ s'.P.length := by
  obtain ⟨s1, a1, b1, -⟩ := one hq (by omega)
  have hL : Lb69 y < s1.P.length := by
    have := Lb69_le4 s.P.length (by omega)
    have := Lb69_mono hy
    omega
  obtain ⟨s2, a2, b2, d2⟩ := one a1.2.1 (by have := a1.2.2.2; omega)
  have := d2 y hL
  have := Nat.one_le_two_pow (n := s.P.length)
  exact ⟨s2, a1.trans a2, by omega, by omega⟩

theorem iter (N : ℕ) : ∀ j (s : St), QS s → 2 * j ≤ s.C → 2 ^ 14 ≤ s.P.length →
    N ≤ s.P.length → ∃ s', After s s' (2 * j) ∧ BB^[j] N ≤ s'.P.length ∧ 2 ^ 14 ≤ s'.P.length
  | 0, s, hq, _, hx, hN => ⟨s, ⟨.refl s, hq, rfl, rfl⟩, by simpa using hN, hx⟩
  | j + 1, s, hq, hC, hx, hN => by
    obtain ⟨s', a1, b1, c1⟩ := iter N j s hq (by omega) hx hN
    obtain ⟨s'', a2, b2, c2⟩ := two a1.2.1 (by have := a1.2.2.2; omega) c1 b1
    refine ⟨s'', by simpa [Nat.mul_succ] using a1.trans a2, ?_, c2⟩
    rw [Function.iterate_succ_apply']
    omega

theorem finish_counter : ∀ n (s : St), QS s → s.C = n →
    ∃ s', After s s' n ∧ s.P.length ≤ s'.P.length
  | 0, s, hq, _ => ⟨s, ⟨.refl s, hq, rfl, rfl⟩, le_rfl⟩
  | n + 1, s, hq, hc => by
    obtain ⟨t, a, ht, -⟩ := one hq (by omega)
    obtain ⟨u, b, hu⟩ := finish_counter n t a.2.1 (by have := a.2.2.2; omega)
    have := Nat.one_le_two_pow (n := s.P.length)
    exact ⟨u, by simpa [Nat.add_comm] using a.trans b, by omega⟩

theorem Tstar_bounds {N : ℕ} (hN : N ≤ 400) :
    ∃ s, Final s ∧ BB^[BB N] N ≤ s.P.length ∧ 2 ^ 14 ≤ s.P.length := by
  obtain ⟨a₀, h₀, l₀, -⟩ := one (s := s0) rfl (by decide)
  have c₀ : a₀.C = 0 := by have : a₀.C + 1 = 1 := h₀.2.2.2; omega
  have f₀ : a₀.flag = .init := h₀.2.2.1
  obtain ⟨u₀, p₀, _, g₀, hu₀, e₀⟩ := query_rn h₀.2.1 c₀ (by simp [f₀])
  have l₀ : 6 ≤ a₀.P.length := l₀
  have b₀ : u₀.flag = .mid := by rw [g₀, f₀]; rfl
  obtain ⟨s3, a3, x3⟩ := three hu₀ (by omega)
  obtain ⟨s, a, x⟩ := finish_counter _ s3 a3.2.1 rfl
  have hc : s.C = 0 := by have := a.2.2.2; omega
  have hf : s.flag = .mid := a.2.2.1.trans (a3.2.2.1.trans b₀)
  obtain ⟨u, pu, _, fu, heu, hu⟩ := query_rn a.2.1 hc (by simp [hf])
  have lb : Lb69 400 < 2 ^ 70 := by norm_num [Lb69, nS]
  have hG := G_BB a.2.1 ((Lb69_mono hN).trans_lt (lb.trans_le (x3.trans x)))
  have v : 2 * BB N + 3 ≤ u.C := by omega
  obtain ⟨t, at', xt⟩ := three heu (by omega)
  obtain ⟨s', a', b', hx⟩ :=
    iter N (BB N) t at'.2.1 (by have := at'.2.2.2; omega) (by omega) (by omega)
  have path : IPath s0 s' :=
    (h₀.1.trans p₀).trans ((((a3.1.trans a.1).trans pu).trans at'.1).trans a'.1)
  obtain ⟨z, az, hz⟩ := finish_counter _ s' a'.2.1 rfl
  have hzflag : z.flag = .last := by rw [az.2.2.1, a'.2.2.1, at'.2.2.1, fu, hf]; rfl
  have hc : z.C = 0 := by have := az.2.2.2; omega
  exact ⟨z, ⟨path.trans az.1, az.2.1, hzflag, hc⟩, b'.trans hz, hx.trans hz⟩

end Sub
end BBB
