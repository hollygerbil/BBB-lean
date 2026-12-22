import BBB.SubChain

/-!
# Fuel and width

A successful record turns exactly its cost in pairs into new program bits.
A promotion trades two fuel pairs for two new program bits. Recovery
adds a program bit without using any fuel.
-/

namespace BBB.Sub

open V2

def weight (s : St) (f : ℕ) : ℕ := Φ s + f

theorem weight_initial (f : ℕ) : weight s0 f = f + 3 := Nat.add_comm 3 f

theorem weight_qend {s t : St} {f g : ℕ} (h : qend s = some t)
    (hg : f ≤ g + qcost s) :
    Φ s ≤ Φ t ∧ weight s f ≤ weight t g := by
  unfold qend at h
  split at h
  · rename_i k hc
    cases h
    simp [weight, Φ, merged, qcost, hc] at hg ⊢
    omega
  · rename_i hc
    split at h
    · contradiction
    · cases h
      simp [weight, Φ, qcost, hc] at hg ⊢
      omega

theorem weight_short {s : St} {P w : List Bool}
    (hd : dec s.P = some (P, w)) :
    Φ s + 2 = Φ (commit s P 0) ∧ weight s 1 ≤ weight (commit s P 0) 1 := by
  have hp : Φ s + 2 = Φ (commit s P 0) := by simp [Φ, commit, (dec_val hd).2, Nat.add_assoc]
  refine ⟨hp, ?_⟩
  simp only [weight, ← hp]
  omega

theorem weight_next {s t : St} {f g : ℕ} (hs : 3 ≤ Φ s) (h : fstep f s = .next t g) :
    3 ≤ Φ t ∧ weight s f ≤ weight t g := by
  unfold fstep at h
  split at h
  · contradiction
  rcases hd : dec s.P with _ | ⟨P, w⟩ <;> simp only [hd] at h
  · rcases hq : qend s with _ | u <;> simp only [hq] at h
    · contradiction
    split at h
    · contradiction
    cases h
    have a := weight_qend (f := f) (g := f - qcost s) hq (by omega)
    exact ⟨hs.trans a.1, a.2⟩
  · split at h
    · contradiction
    have rb : 3 ≤ Φ (rollback s P) ∧ weight s f ≤ weight (rollback s P) f := by
      have he : Φ (rollback s P) = Φ s + 1 := by
        simp [Φ, rollback, (dec_val hd).2, Nat.add_assoc]
      simp only [weight, he]
      omega
    rcases hh : hr (guest P) with _ | r <;> simp only [hh] at h
    · cases h; exact rb
    split at h
    · cases h
      have he : Φ (commit s P r) = Φ s + (r+2) := by
        simp [Φ, commit, (dec_val hd).2, Nat.add_assoc]
      simp only [weight, he, St.need]
      omega
    · cases h; exact rb

end BBB.Sub
