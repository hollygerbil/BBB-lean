import BBB.SubPh1

/-!
# Cleanup at the end of the second pass

The return sweep converts every nonempty pair to fuel. At the first
empty pair on its left it writes 11 and starts a fresh round.
-/

namespace BBB.Sub

theorem resetBQ (ys : List Pr) (b : ℤ) (p : Pr) (n : ℕ)
    (hp : p ≠ blank) (h : ∀ q ∈ ys, q ≠ blank) :
    Rq (zc .BQ b ys (p :: List.replicate n fuelP) true)
      (K (ys.length + n + 2) (b - 4)) := by
  induction ys generalizing p n with
  | nil =>
    rw [zc_rebase, zc_rebase2]
    obtain ⟨a,v⟩ := p
    cases a <;> cases v
    · exact absurd rfl hp
    all_goals
      iterate 4 stp
      unfold K
      rw [show b - 4 = b - 2 - 2 by omega]
      exact Rq.fin rfl (by simp [List.replicate_succ])
  | cons q ys ih =>
    have hs := ih q (n+1) (h q (by simp)) (fun y hy => h y (by simp [hy]))
    rw [List.replicate_succ] at hs
    rw [List.length_cons, show ys.length + 1 + n = ys.length + (n+1) by omega]
    obtain ⟨a,v⟩ := p
    cases a <;> cases v
    · exact absurd rfl hp
    all_goals stp; stp; exact hs

end BBB.Sub
