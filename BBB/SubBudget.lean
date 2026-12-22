import BBB.SubWidth

/-!
# The change in budget during a finite round

A rollback creates one new tape pair. Within a query this can happen
only in the upper half of the countdown. Each such step uses up one
possible rollback. When a new query starts, all previous new pairs are
already included in the width of its counters.
-/

namespace BBB
namespace Sub

open V2

/-- An upper bound for the number of remaining rollbacks at this width. -/
private def upper (P : List Bool) : ℕ := ofBits P - 2 ^ (P.length - 1)

private theorem upper_le {P : List Bool} {w : ℕ} (h : P.length ≤ w) :
    upper P ≤ 2 ^ (w - 1) := by
  have he : 2 ^ P.length ≤ 2 ^ (P.length - 1) * 2 := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hm : 2 ^ (P.length - 1) ≤ 2 ^ (w - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have := ofBits_lt P
  unfold upper
  omega

private theorem budget_step {s t : St} {f f' : ℕ} (h : fstep f s = .next t f') :
    f' ≤ f ∧ Φ s + f ≤ Φ t + f' ∧
    (t.com = [] ∨ Φ t + f' + upper t.P ≤ Φ s + f + upper s.P) := by
  unfold fstep at h
  split_ifs at h with hf
  unfold St.need at hf
  rcases hd : dec s.P with _ | ⟨P', w⟩ <;> simp only [hd] at h
  · unfold qend at h
    rcases hc : s.C with _ | ⟨x, C'⟩ <;> simp only [hc] at h
    · split_ifs at h
      cases h
      simp [Φ, hc, St.need]
      omega
    · cases x <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
        cases h <;> simp [Φ, hc, St.need, merged] <;> omega
  · obtain ⟨hv, hl⟩ := dec_val hd
    have rb (hb : hr (P'.reverse ++ [false]) ≠ some 0) :
        Φ s + f ≤ Φ (rollback s P') + f ∧
        Φ (rollback s P') + f + upper P' ≤ Φ s + f + upper s.P := by
      have hn : ¬ ofBits s.P ≤ 2 ^ (s.P.length - 1) := fun hx => hb (smallProgram hd hx)
      simp only [Φ, rollback, List.length_append, normCom_length, List.length_cons,
        List.length_nil, upper, hl]
      omega
    rcases hh : hr (P'.reverse ++ [false]) with _ | r <;> simp only [hh] at h
    · cases h
      obtain ⟨h1, h2⟩ := rb (by simp [hh])
      exact ⟨le_rfl, h1, Or.inr h2⟩
    · split at h
      · rename_i hr'
        cases h
        unfold St.need at hr'
        simp only [Φ, commit, St.need, List.length_append, normCom_length, List.length_cons,
          List.length_replicate, upper, hl]
        exact ⟨by omega, by omega, Or.inr (by omega)⟩
      · rename_i hr'
        cases h
        obtain ⟨h1, h2⟩ := rb (by simp [hh]; omega)
        exact ⟨le_rfl, h1, Or.inr h2⟩

private def Bound (g w : ℕ) (s : St) (f : ℕ) : Prop :=
  f ≤ g ∧ g + 6 ≤ Φ s + f ∧
    Φ s + f + upper s.P ≤ g + 2 * w + 1 + 2 ^ (w - 1)

private theorem reset_bound {g f : ℕ} {s z : St} (hz : Final z) (p : FPath s0 g s f)
    (hf : f ≤ g) (hc : s.com = []) (hl : g + 6 ≤ Φ s + f) : Bound g z.P.length s f := by
  obtain ⟨hw, hW⟩ := width_bound hz p
  have := upper_le hw
  refine ⟨hf, hl, ?_⟩
  simp only [Φ, hc, List.length_nil]
  omega

private theorem preserve_bound {g f f' : ℕ} {s t z : St} (hz : Final z) (h : FPath s f t f') :
    FPath s0 g s f → Bound g z.P.length s f → Bound g z.P.length t f' := by
  induction h with
  | refl => exact fun _ hb => hb
  | @next a b c i j k e _ ih =>
    intro p hb
    have p' : FPath s0 g b j := p.trans (.next e (.refl _ _))
    apply ih p'
    obtain ⟨hf, hl, hu⟩ := hb
    obtain ⟨h1, h2, h3⟩ := budget_step e
    rcases h3 with h3 | h3
    · exact reset_bound hz p' (h1.trans hf) h3 (hl.trans h2)
    · exact ⟨h1.trans hf, hl.trans h2, h3.trans hu⟩

theorem budget_bound {z : St} (hz : Final z) {s : St} {g f : ℕ} (p : FPath s0 g s f) :
    g + 6 ≤ Φ s + f ∧ Φ s + f ≤ g + 2 * z.P.length + 1 + 2 ^ (z.P.length - 1) := by
  have p0 : FPath s0 g s0 g := .refl _ _
  have hs : Φ s0 = 6 := rfl
  have hb := reset_bound hz p0 le_rfl rfl (by omega)
  obtain ⟨_, hl, hu⟩ := preserve_bound hz p p0 hb
  exact ⟨hl, by omega⟩

end Sub
end BBB
