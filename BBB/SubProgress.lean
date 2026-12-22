import BBB.SubChain

/-!
# Three forced timeouts

The writer leaves a short prefix behind whenever a round ends. To
show strict growth of the new starting budget, count three particular
values in the last countdown in advance. Either the machine is out of
fuel or these values lead to timeouts. Both cases add an extra pair.
-/

namespace BBB.Sub

open V2

def stillAhead (n : ℕ) :=
  if 148 < n then 3 else if 74 < n then 2 else if 37 < n then 1 else 0

def credit (s : St) : ℕ :=
  if s.flag ∧ s.C = 0 then stillAhead (ofBits s.P) else 3

def weight (s : St) (f : ℕ) : ℕ :=
  Φ s + f + (if s.flag then 1 else 0) + credit s

theorem credit_le (s : St) : credit s ≤ 3 := by
  unfold credit stillAhead
  split_ifs <;> decide

theorem weight_initial (f : ℕ) : weight s0 f = f + 12 := by
  simp [weight, credit, Φ, s0]
  omega

private theorem credit_dec {s : St} {P w : List Bool} (hd : dec s.P = some (P, w))
    (t : St) (h1 : t.flag = s.flag) (h2 : t.C = s.C) (hv : ofBits t.P = ofBits P) :
    credit s = credit t ∨ (credit s ≤ credit t + 1 ∧ hr (guest P) = none) := by
  have hv' := (dec_val hd).1
  unfold credit
  rw [h1,h2,hv]
  by_cases hl : s.flag = true ∧ s.C = 0
  · rw [ite_eq_left hl, ite_eq_left hl]
    by_cases he : stillAhead (ofBits s.P) = stillAhead (ofBits P)
    · exact .inl he
    have hx : ofBits P = 37 ∨ ofBits P = 74 ∨ ofBits P = 148 := by
      unfold stillAhead at he
      split_ifs at he <;> omega
    right
    constructor
    · unfold stillAhead
      split_ifs <;> omega
    · rcases hx with h | h | h
      · exact never37 P 0 h
      · exact never37 P 1 h
      · exact never37 P 2 h
  · simp [hl]

theorem weight_qend {s t : St} {f g : ℕ} (h : qend s = some t) (hs : 9 ≤ Φ s)
    (hg : f ≤ g + qcost s) :
    Φ s ≤ Φ t ∧ weight s f ≤ weight t g := by
  unfold qend at h
  split at h
  · rename_i k hc
    cases h
    have h3 : credit ⟨s.flag, k, merged s⟩ = 3 := by
      simp only [credit]
      split
      · rename_i he
        have hw : 9 ≤ s.P.length + 1 := by unfold Φ at hs; omega
        have hv := full_val (s.P.length + 1)
        have := Nat.pow_le_pow_right (n := 2) (by decide) hw
        simp only [merged, stillAhead]
        have hx : 148 < ofBits (List.replicate (s.P.length+1) true) := by omega
        exact ite_eq_left hx
      · rfl
    have := credit_le s
    simp only [weight, h3, Φ]
    simp only [merged, List.length_replicate]
    simp [qcost, hc] at hg
    omega
  · rename_i hc
    split at h
    · contradiction
    · rename_i hf
      cases h
      have hn : 9 ≤ s.P.length := by unfold Φ at hs; omega
      simp [weight, credit, Φ, hc, hf, qcost,
        show s.P.length - 1 ≠ 0 by omega] at hg ⊢
      omega

theorem weight_short {s : St} {P w : List Bool}
    (hd : dec s.P = some (P, w)) :
    Φ s + 2 = Φ (commit s P 0) ∧ weight s 1 ≤ weight (commit s P 0) 1 := by
  have hc := credit_dec hd (commit s P 0) rfl rfl (commit_val _ _ _)
  have hp : Φ s + 2 = Φ (commit s P 0) := by simp [Φ, commit, (dec_val hd).2, Nat.add_assoc]
  refine ⟨hp, ?_⟩
  simp only [weight, ← hp, show (commit s P 0).flag = s.flag from rfl]
  omega

theorem weight_next {s t : St} {f g : ℕ} (hs : 9 ≤ Φ s) (h : fstep f s = .next t g) :
    9 ≤ Φ t ∧ weight s f ≤ weight t g := by
  unfold fstep at h
  split at h
  · contradiction
  rcases hd : dec s.P with _ | ⟨P, w⟩ <;> simp only [hd] at h
  · rcases hq : qend s with _ | u <;> simp only [hq] at h
    · contradiction
    split at h
    · contradiction
    cases h
    have a := weight_qend (f := f) (g := f - qcost s) hq hs (by omega)
    exact ⟨hs.trans a.1, a.2⟩
  · split at h
    · contradiction
    have rb : 9 ≤ Φ (rollback s P) ∧ weight s f ≤ weight (rollback s P) f := by
      have hc := credit_dec hd (rollback s P) rfl rfl (rollback_val _ _)
      have he : Φ (rollback s P) = Φ s + 1 := by
        simp [Φ, rollback, (dec_val hd).2, Nat.add_assoc]
      simp only [weight, he, show (rollback s P).flag = s.flag from rfl]
      omega
    rcases hh : hr (guest P) with _ | r <;> simp only [hh] at h
    · cases h; exact rb
    split at h
    · cases h
      have hc := credit_dec hd (commit s P r) rfl rfl (commit_val _ _ _)
      have he : Φ (commit s P r) = Φ s + (r+2) := by
        simp [Φ, commit, (dec_val hd).2, Nat.add_assoc]
      simp only [hh, reduceCtorEq, and_false, or_false] at hc
      simp only [weight, he, hc, show (commit s P r).flag = s.flag from rfl, St.need]
      omega
    · cases h; exact rb

end BBB.Sub
