import BBB.SubChain

/-!
# The two passes and the number of Busy Beaver iterations

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the unary counter by Codex (OpenAI).

The first two merges give widths at least 68 and `2 ^ 68`.
The next query supplies enough unary pairs for four initial merges
in the last pass followed by two merges per iteration of `BB`.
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
    ∃ s', After s s' 1 ∧ s.P.length + 2 ^ s.P.length ≤ s'.P.length + 2 ∧
      (∀ m, Lb69 m < s.P.length → s.P.length + 2 + 2 * BB m ≤ s'.P.length) := by
  obtain ⟨s', h1, h2, h3, h4, h5⟩ := query hq hC
  refine ⟨s', ⟨h1, h2, h3, h4⟩, by have := G_grow hq; omega, ?_⟩
  intro m hm
  have := G_BB hq hm
  omega

/-- The last pass starts with only the low bit set. The first query
has at least one guest. The next three grow exponentially. -/
theorem four {s : St} (hq : QS s) (hP : s.P = [true]) (hC : 4 ≤ s.C) :
    ∃ s', After s s' 4 ∧ 2 ^ 14 ≤ s'.P.length := by
  obtain ⟨s1, p, q, hf, hc, hl⟩ := query hq (by omega)
  have a1 : After s s1 1 := ⟨p, q, hf, hc⟩
  have h1 : 3 ≤ s1.P.length := by
    have hG : 1 ≤ G s.P := G_ge 1 s.P (by rw [hP]; rfl)
    have hlen : s.P.length = 1 := by rw [hP]; rfl
    omega
  obtain ⟨s2, a2, l2, -⟩ := one q (by omega)
  have h2 : 9 ≤ s2.P.length := by
    have : 2 ^ 3 ≤ 2 ^ s1.P.length := Nat.pow_le_pow_right (by decide) h1
    omega
  obtain ⟨s3, a3, l3, -⟩ := one a2.2.1 (by have := a2.2.2.2; omega)
  have h3 : 14 ≤ s3.P.length := by
    have : 2 ^ 9 ≤ 2 ^ s2.P.length := Nat.pow_le_pow_right (by decide) h2
    omega
  have a := (a1.trans a2).trans a3
  obtain ⟨s4, a4, l4, -⟩ := one a3.2.1 (by have := a.2.2.2; omega)
  have : 2 ^ 14 ≤ 2 ^ s3.P.length := Nat.pow_le_pow_right (by decide) h3
  exact ⟨s4, a.trans a4, by omega⟩

theorem two {s : St} (hq : QS s) (hC : 2 ≤ s.C) (hx : 2 ^ 14 ≤ s.P.length)
    {y : ℕ} (hy : y ≤ s.P.length) :
    ∃ s', After s s' 2 ∧ BB y + 2 ≤ s'.P.length ∧ 2 ^ 14 ≤ s'.P.length := by
  obtain ⟨s1, a1, b1, -⟩ := one hq (by omega)
  have hL : Lb69 y < s1.P.length := by
    have := Lb69_le4 s.P.length (by omega)
    have := Lb69_mono hy
    omega
  obtain ⟨s2, a2, -, d2⟩ := one a1.2.1 (by have := a1.2.2.2; omega)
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
    obtain ⟨t, p, q, hf, hC, ht⟩ := query hq (by omega)
    have a : After s t 1 := ⟨p, q, hf, hC⟩
    obtain ⟨u, b, hu⟩ := finish_counter n t a.2.1 (by have := a.2.2.2; omega)
    exact ⟨u, by simpa [Nat.add_comm] using a.trans b, by omega⟩

theorem Tstar_bounds {N : ℕ} (hN : N ≤ 400) :
    ∃ s, Final s ∧ BB^[BB N] N ≤ s.P.length ∧ 2 ^ 14 ≤ s.P.length := by
  obtain ⟨a₀, h₀, l₀, -⟩ := one qs0 (by decide)
  have c₀ : a₀.C = 1 := by have : a₀.C + 1 = 2 := h₀.2.2.2; omega
  change 70 ≤ a₀.P.length + 2 at l₀
  obtain ⟨a, ha, la, -⟩ := one h₀.2.1 (by omega)
  have h := h₀.trans ha
  have hc : a.C = 0 := by have := ha.2.2.2; omega
  have hf : a.flag = .init := h.2.2.1
  have x : 2 ^ 68 ≤ a.P.length := by
    have : 2 ^ 68 ≤ 2 ^ a₀.P.length := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨u, pu, qu, fu, heu, hu⟩ := query_rn ha.2.1 hc (by simp [hf])
  have lb : Lb69 400 < 2 ^ 68 := by norm_num [Lb69, nS]
  have hG := G_BB ha.2.1 ((Lb69_mono hN).trans_lt (lb.trans_le x))
  have v : 2 * BB N + 4 ≤ u.C := by omega
  obtain ⟨t, at', xt⟩ := four qu heu (by omega)
  obtain ⟨s', a', b', hx⟩ :=
    iter N (BB N) t at'.2.1 (by have := at'.2.2.2; omega) xt (by omega)
  have path : IPath s0 s' := ((h.1.trans pu).trans at'.1).trans a'.1
  obtain ⟨z, az, hz⟩ := finish_counter _ s' a'.2.1 rfl
  have hzflag : z.flag = .last := by rw [az.2.2.1, a'.2.2.1, at'.2.2.1, fu, hf]; rfl
  have hc : z.C = 0 := by have := az.2.2.2; omega
  exact ⟨z, ⟨path.trans az.1, az.2.1, hzflag, hc⟩, b'.trans hz, hx.trans hz⟩

end Sub
end BBB
