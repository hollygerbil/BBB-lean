import BBB.SubPh1

/-!
# Startup

The first 92 steps reach the initial phase with a two-bit program and
only its seed remaining.
-/

namespace BBB.Sub

/-- Single step permitting a beep during startup. -/
local macro "bootStep" : tactic => `(tactic| first
  | refine Ra.trans ⟨1, _, sFR (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sFL (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sVR (by rfl) rfl⟩ ?_
  | refine Ra.trans ⟨1, _, sVL (by rfl)⟩ ?_)

private theorem blankStart : Mm.init =
    zc .D (-6) (List.replicate 3 blank) (List.replicate 7 blank) false := by
  have h (n : ℕ) : tapeOf (-6) (List.replicate n blank) = fun _ => false := by
    induction n with
    | zero => exact tapeOf_nil _
    | succ n ih => rw [List.replicate_succ', tapeOf_blank, ih]
  rw [zc, List.reverse_replicate, ← List.replicate_add, h]
  rfl

set_option maxRecDepth 4096 in
/-- The first 92 steps reach the initial phase with budget one. -/
theorem preRound : Ra Mm.init (ready .init 1 [true, true] false 0 (-6)) := by
  rw [blankStart]
  simp only [List.replicate_succ, List.replicate_zero]
  iterate 92 bootStep
  exact (Rq.refl _).ra

end BBB.Sub
