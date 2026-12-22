import BBB.SubChain

/-!
# The first pass and the number of Busy Beaver iterations

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the unary counter by Codex (OpenAI).

Four merges starting at the empty counter give lengths 1, 5, at least
60 and at least `2 ^ 60`. The next countdown supplies enough unary
pairs for two merges per iteration of `BB` in the second pass.
-/

namespace BBB
namespace Sub

open V2

/-! ## The first three merges -/

private theorem G_one : G [true] = 3 := by
  have hh : HaltsWith (guest [false]) 1 := ⟨3, ⟨1, [false], 1⟩, rfl, rfl, rfl⟩
  rw [G_some (show dec [true] = some ([false], []) by rfl)]
  rw [G_none (dec_none_iff.mpr (by rw [nextP_val]; rfl))]
  simp [usage, hr_eq hh]

private theorem halts_100 (v : List Bool) : HaltsWith (true :: false :: false :: v) 1 := by
  refine ⟨2, ⟨2, [false], 1⟩, ?_, rfl, rfl⟩
  simp [bN, bRun, bs0, bstep, nx, decBit]

private def core (P : List Bool) : List Bool :=
  ((P.reverse.map Bool.not ++ [false]).dropWhile id).tail

private theorem core_extend (P : List Bool) (t : ℕ) :
    core (P ++ List.replicate t false) = core P := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_add, ← List.append_assoc]
    refine Eq.trans ?_ ih
    simp [core]

private def floorCost : List Bool → ℕ
  | false :: _ => 2
  | true :: false :: false :: _ => 3
  | _ => 1

private theorem floor_le (P : List Bool) : floorCost (core P) ≤ usage P := by
  let tail := (P.reverse.map Bool.not ++ [false]).takeWhile id ++ [false]
  have he : guest P = core P ++ tail := List.append_assoc _ _ _
  unfold usage
  rw [he]
  unfold floorCost
  split
  · rename_i w hw
    rw [hw, List.cons_append, hr_eq (halts_del _)]
  · rename_i w hw
    rw [hw, List.cons_append, List.cons_append, List.cons_append, hr_eq (halts_100 _)]
  · split <;> omega

private def score : ℕ → ℕ
  | 0 => 0
  | k + 1 => floorCost (core (bitsN 5 k)) + score k

private theorem score_le : ∀ k P, ofBits P = k → 5 ≤ P.length → k ≤ 31 → score k ≤ G P
  | 0, _, _, _, _ => Nat.zero_le _
  | k + 1, P, hk, hl, hm => by
    obtain ⟨P', w, hd⟩ := dec_some_of (show ofBits P ≠ 0 by omega)
    obtain ⟨hv, hn⟩ := dec_val hd
    have hP : P' = bitsN 5 k ++ List.replicate (P'.length - 5) false :=
      ofBits_inj (by simp [bitsN_length]; omega)
        (by rw [ofBits_zero_extend, bitsN_val _ _ (by omega)]; omega)
    have hc : core P' = core (bitsN 5 k) := by rw [hP, core_extend]
    rw [G_some hd, score, ← hc]
    exact Nat.add_le_add (floor_le P')
      (score_le k (nextP P') (by rw [nextP_val]; omega) (by rw [nextP_length]; omega) (by omega))

private theorem G_five {s : St} (hq : QS s) (hl : s.P.length = 5) : 54 ≤ G s.P := by
  have hv := hq.val
  rw [hl] at hv
  have hs : 54 ≤ score 31 := by decide
  exact hs.trans (score_le _ _ (by omega) hl.ge le_rfl)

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
      (∀ m, Lb69 m ≤ s.P.length → s.P.length + 3 + 2 * BB m ≤ s'.P.length) := by
  obtain ⟨s', h1, h2, h3, h4, h5⟩ := query hq hC
  refine ⟨s', ⟨h1, h2, h3, h4⟩, by have := G_grow hq; omega, ?_⟩
  intro m hm
  have := G_BB hq hm
  omega

theorem four {s : St} (hP : s.P = []) (hC : 4 ≤ s.C) :
    ∃ s', After s s' 4 ∧ 2 ^ 60 ≤ s'.P.length := by
  obtain ⟨s1, p1, q1, f1, c1, l1⟩ := query (s := s) (by simp [QS, hP]) (by omega)
  have a1 : After s s1 1 := ⟨p1, q1, f1, c1⟩
  have h1 : s1.P = [true] := by
    rw [hP, G_none (by rfl)] at l1
    exact Eq.trans q1 (by rw [l1]; rfl)
  obtain ⟨s2, p2, q2, f2, c2, l2⟩ := query q1 (by omega)
  have a2 : After s1 s2 1 := ⟨p2, q2, f2, c2⟩
  rw [h1, G_one] at l2
  have h2 : s2.P.length = 5 := l2
  obtain ⟨s3, p3, q3, f3, c3, l3⟩ := query q2 (by omega)
  have a3 : After s2 s3 1 := ⟨p3, q3, f3, c3⟩
  have h3 : 60 ≤ s3.P.length := by have := G_five q2 h2; omega
  obtain ⟨s4, a4, l4, -⟩ := one q3 (by omega)
  refine ⟨s4, (a1.trans a2).trans (a3.trans a4), ?_⟩
  have : 2 ^ 60 ≤ 2 ^ s3.P.length := Nat.pow_le_pow_right (by decide) h3
  omega

theorem two {s : St} (hq : QS s) (hC : 2 ≤ s.C) (hx : 2 ^ 14 ≤ s.P.length)
    {y : ℕ} (hy : y ≤ s.P.length) :
    ∃ s', After s s' 2 ∧ BB y + 2 ≤ s'.P.length ∧ 2 ^ 14 ≤ s'.P.length := by
  obtain ⟨s1, a1, b1, -⟩ := one hq (by omega)
  have hL : Lb69 y ≤ s1.P.length := by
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
  obtain ⟨s4, a4, x4⟩ := four (s := s0) rfl le_rfl
  have hc : s4.C = 0 := by have := a4.2.2.2; simp [s0] at this; omega
  have hf : s4.flag = false := a4.2.2.1
  obtain ⟨u, pu, qu, fu, heu, hu⟩ := query_rn a4.2.1 hc hf
  have lb : Lb69 400 ≤ 2 ^ 60 := by norm_num [Lb69, nS]
  have hG := G_BB a4.2.1 ((Lb69_mono hN).trans (lb.trans x4))
  have v : 2 * BB N + 4 ≤ u.C := by omega
  obtain ⟨t, at', xt⟩ := four heu (by omega)
  obtain ⟨s', a', b', hx⟩ :=
    iter N (BB N) t at'.2.1 (by have := at'.2.2.2; omega) (by omega) (by omega)
  have path : IPath s0 s' := ((a4.1.trans pu).trans at'.1).trans a'.1
  obtain ⟨z, az, hz⟩ := finish_counter _ s' a'.2.1 rfl
  have hf : z.flag = true := by rw [az.2.2.1, a'.2.2.1, at'.2.2.1, fu]
  have hc : z.C = 0 := by have := az.2.2.2; omega
  exact ⟨z, ⟨path.trans az.1, az.2.1, hf, hc⟩, b'.trans hz, hx.trans hz⟩

end Sub
end BBB
