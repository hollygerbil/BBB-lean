import BBB.SubWidth

/-!
# Growth of the round budget

Every timeout consumes one counter value and adds one pair. While a query
is in progress, its remaining value bounds the additional growth. At
query boundaries we use the comparison with the last ideal query. If we
reach that query exactly, a small remaining budget will all be spent in
its initial run of immediate deletions. These never grow the budget.
-/

namespace BBB.Sub

open V2

private theorem budget_step {s t : St} {f g : ℕ} (h : fstep f s = .next t g) :
    g ≤ f ∧
    (QS t ∨ Φ t + g + ofBits t.P ≤ Φ s + f + ofBits s.P) := by
  unfold fstep at h
  split at h
  · contradiction
  rcases hd : dec s.P with _ | ⟨P, w⟩ <;> simp only [hd] at h
  · rcases hq : qend s with _ | u <;> simp only [hq] at h
    · contradiction
    split at h
    · contradiction
    cases h
    refine ⟨Nat.sub_le _ _, ?_⟩
    unfold qend at hq
    split at hq
    · rename_i k hc
      cases hq
      rcases Nat.eq_zero_or_pos s.P.length with h0 | hp
      · right
        simp [merged, h0, Φ, hc, qcost]
      · exact .inl (qsMerged hp)
    · split at hq
      · contradiction
      · cases hq
        exact .inl (qsOne _ _)
  · obtain ⟨hv, hl⟩ := dec_val hd
    unfold St.need at h
    split at h
    · contradiction
    have rb : Φ (rollback s P) + f + ofBits (rollback s P).P ≤ Φ s + f + ofBits s.P := by
      rw [rollback_val]
      cases hflag : s.flag <;> simp [Φ, rollback, hl, hflag] <;> omega
    rcases hh : hr (guest P) with _ | r <;> simp only [hh] at h
    · cases h
      exact ⟨le_rfl, .inr rb⟩
    · split at h
      · cases h
        refine ⟨by omega, .inr ?_⟩
        cases hflag : s.flag <;> simp [Φ, commit, hl, hflag] <;> omega
      · cases h
        exact ⟨le_rfl, .inr rb⟩

private theorem initial_cost (m : ℕ) {s t : St} {f g : ℕ} (p : FPath s f t g) :
    m + 2 ≤ s.P.length → ofBits s.P ≤ 4 * 2 ^ m →
    f + 3 * 2 ^ m ≤ ofBits s.P → Φ t + g = Φ s + f := by
  induction p with
  | refl => intros; rfl
  | @next a b c i j k e _ ih =>
    intro hl hhi h
    obtain ⟨P, w, hd⟩ := dec_some_of (show ofBits a.P ≠ 0 by
      have : 0 < 2 ^ m := by positivity
      omega)
    rcases i with _ | i
    · simp [fstep] at e
    obtain ⟨hv, hn⟩ := dec_val hd
    have hh := immediate (m := m) (P := P) (by omega) (by omega) (by omega)
    have hs : fstep (i + 1) a = .next (commit a P 0) i := by
      simp [fstep, St.need, hd, hh]
    rw [hs, FR.next.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [ih (by simp [commit, hn]; omega) (by rw [commit_val]; omega) (by rw [commit_val]; omega)]
    simp [Φ, commit, hn]
    omega

theorem width_room (n : ℕ) (hn : 10 ≤ n) : 3*n + 11 ≤ 2^(n-3) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-3 = n-3+1 by omega, pow_succ]
    omega

private theorem cost_limit {z : St} (hz : Final z) (hw : 10 ≤ z.P.length)
    {c g : ℕ} (hc : ICost s0 z c) (hg : g ≤ c + z.P.length)
    {s t : St} {i j : ℕ} (p : FPath s i t j) :
    FPath s0 g s i → i ≤ g →
    (QS s ∨ Φ s + i + ofBits s.P ≤ g + 2*z.P.length + 4 + 2^(z.P.length-3)) →
    Φ t + j ≤ g + 2*z.P.length + 4 + 2^(z.P.length-3) := by
  induction p with
  | refl =>
    intro q hi h
    rcases h with h | h
    · have := (query_width hz q h).1
      apply le_trans _ (Nat.le_add_right _ _)
      omega
    · omega
  | @next a b d i j k e r ih =>
    intro q hi h
    obtain ⟨h1, h2⟩ := budget_step e
    have q' : FPath s0 g b j := q.trans (.next e (.refl _ _))
    rcases h2 with h2 | h4
    · exact ih q' (by omega) (.inl h2)
    rcases h with h | h
    · obtain ⟨ha, hw'⟩ := query_width hz q h
      have hlt := ofBits_lt a.P
      by_cases hshort : a.P.length + 3 ≤ z.P.length
      · have hpow : 2^a.P.length ≤ 2^(z.P.length-3) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact ih q' (by omega) (.inr (by omega))
      have hb : i + 3 ≤ 2 ^ (a.P.length - 2) := by
        rcases hw' with hgap | ⟨rfl, c', he, hc'⟩
        · have hi : i < 3 := by by_contra h3; exact hshort (hgap (by omega))
          have : 2 ^ 3 ≤ 2 ^ (a.P.length - 2) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · have := hc.unique hc'
          have := width_room _ hw
          have : 2^(a.P.length-3) ≤ 2^(a.P.length-2) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
      have hev := h.val
      have hp : 2 ^ a.P.length = 4 * 2 ^ (a.P.length - 2) := by
        conv_lhs => rw [show a.P.length = 2 + (a.P.length - 2) by omega, pow_add]
        rfl
      rw [initial_cost (a.P.length-2) (.next e r) (by omega) (by omega) (by omega)]
      apply le_trans _ (Nat.le_add_right _ _)
      omega
    · exact ih q' (by omega) (.inr (by omega))

theorem budget_bound {z : St} (hz : Final z) (hw : 10 ≤ z.P.length)
    {c g : ℕ} (hc : ICost s0 z c) (hg : g ≤ c + z.P.length)
    {s : St} {f : ℕ} (p : FPath s0 g s f) :
    Φ s + f ≤ g + 2*z.P.length + 4 + 2^(z.P.length-3) :=
  cost_limit hz hw hc hg p (.refl _ _) le_rfl (.inl qs0)

end BBB.Sub
