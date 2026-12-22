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
    g ≤ f ∧ Φ s + f ≤ Φ t + g ∧
    (QS t ∨ (2 ≤ f ∧ Φ t + g + ofBits t.P ≤ Φ s + f + ofBits s.P)) := by
  unfold fstep at h
  split at h
  · contradiction
  rcases hd : dec s.P with _ | ⟨P, w⟩ <;> simp only [hd] at h
  · rcases hq : qend s with _ | u <;> rw [hq] at h
    · contradiction
    cases h
    unfold qend at hq
    split at hq
    · rename_i c hc
      cases hq
      exact ⟨le_rfl, by simp [Φ, hc, merged]; omega, .inl (by simp [QS, merged])⟩
    · rename_i hc
      split at hq
      · contradiction
      · cases hq
        exact ⟨le_rfl, by simp [Φ, hc], .inl rfl⟩
  · obtain ⟨hv, hl⟩ := dec_val hd
    unfold St.need at h
    split at h
    · contradiction
    have rb : Φ s + f ≤ Φ (rollback s P) + f ∧
        Φ (rollback s P) + f + ofBits (rollback s P).P ≤ Φ s + f + ofBits s.P := by
      rw [rollback_val]
      simp only [Φ, rollback, List.length_append, List.length_singleton, hl]
      omega
    rcases hh : hr (guest P) with _ | r <;> simp only [hh] at h
    · cases h
      exact ⟨le_rfl, rb.1, .inr ⟨by omega, rb.2⟩⟩
    · split at h
      · cases h
        refine ⟨by omega, ?_, .inr ⟨by omega, ?_⟩⟩ <;>
          simp only [Φ, commit, List.length_append, List.length_replicate, hl,
            ofBits_zero_extend] <;> omega
      · cases h
        exact ⟨le_rfl, rb.1, .inr ⟨by omega, rb.2⟩⟩

theorem FPath.lower {s t : St} {f g : ℕ} (p : FPath s f t g) :
    Φ s + f ≤ Φ t + g := by
  induction p with
  | refl => exact le_rfl
  | next h _ ih => exact (budget_step h).2.1.trans ih

private theorem initial_cost (m : ℕ) {s t : St} {f g : ℕ} (p : FPath s f t g) :
    m + 2 ≤ s.P.length → ofBits s.P ≤ 4 * 2 ^ m →
    f + 2 * (3 * 2 ^ m) ≤ 2 * ofBits s.P → Φ t + g = Φ s + f := by
  induction p with
  | refl => intros; rfl
  | @next a b c i j k e _ ih =>
    intro hl hhi h
    obtain ⟨P, w, hd⟩ := dec_some_of (show ofBits a.P ≠ 0 by
      have : 0 < 2 ^ m := by positivity
      omega)
    rcases i with _ | _ | i
    · simp [fstep] at e
    · simp [fstep, hd, St.need] at e
    obtain ⟨hv, hn⟩ := dec_val hd
    have hh := immediate (m := m) (P := P) (by omega) (by omega) (by omega)
    have hs : fstep (i + 2) a = .next (commit a P 0) i := by
      simp [fstep, St.need, hd, hh]
    rw [hs, FR.next.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [ih (by simp [commit, hn]; omega) (by rw [commit_val]; omega) (by rw [commit_val]; omega)]
    simp [Φ, commit, hn]
    omega

theorem width_room (n : ℕ) (hn : 8 ≤ n) : 3*n + 11 ≤ 2^(n-2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-2 = n-2+1 by omega, pow_succ]
    omega

private theorem cost_limit {z : St} (hz : Final z) (hw : 8 ≤ z.P.length)
    {c g : ℕ} (hc : ICost s0 z c) (hg : g ≤ c + z.P.length)
    {s t : St} {i j : ℕ} (p : FPath s i t j) :
    FPath s0 g s i → i ≤ g →
    (QS s ∨ Φ s + i + ofBits s.P ≤ g + 2*z.P.length + 4 + 2^(z.P.length-2)) →
    Φ t + j ≤ g + 2*z.P.length + 4 + 2^(z.P.length-2) := by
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
    obtain ⟨h1, -, h2⟩ := budget_step e
    have q' : FPath s0 g b j := q.trans (.next e (.refl _ _))
    rcases h2 with h2 | ⟨h3, h4⟩
    · exact ih q' (by omega) (.inl h2)
    rcases h with h | h
    · obtain ⟨ha, hw' | ⟨rfl, c', he, hc'⟩⟩ := query_width hz q h
      · have hpow : 2^a.P.length ≤ 2^(z.P.length-2) :=
          Nat.pow_le_pow_right (by decide) (by have := hw' h3; omega)
        have := h.val
        exact ih q' (by omega) (.inr (by omega))
      · have := hc.unique hc'
        have hev := h.val
        have hl := width_room _ hw
        have hp : 2 ^ a.P.length = 4 * 2 ^ (a.P.length - 2) := by
          conv_lhs => rw [show a.P.length = 2 + (a.P.length - 2) by omega, pow_add]
          rfl
        rw [initial_cost (a.P.length-2) (.next e r) (by omega) (by omega) (by omega)]
        omega
    · exact ih q' (by omega) (.inr (by omega))

theorem budget_bound {z : St} (hz : Final z) (hw : 8 ≤ z.P.length)
    {c g : ℕ} (hc : ICost s0 z c) (hg : g ≤ c + z.P.length)
    {s : St} {f : ℕ} (p : FPath s0 g s f) :
    Φ s + f ≤ g + 2*z.P.length + 4 + 2^(z.P.length-2) :=
  cost_limit hz hw hc hg p (.refl _ _) le_rfl (.inl rfl)

end BBB.Sub
