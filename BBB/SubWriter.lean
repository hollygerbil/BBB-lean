import BBB.SubPh1

/-!
# Startup and the initial program

The first 430 steps reach the middle phase directly from blank tape.
The writer for subsequent rounds reuses the preceding blank pair and
uses seven fuel pairs to enter the first phase.
-/

namespace BBB.Sub

/-- Single step permitting a beep during startup. -/
local macro "bootStep" : tactic => `(tactic| first
  | refine Ra.trans ⟨1, _, sFR (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sFL (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sVR (by rfl) rfl⟩ ?_
  | refine Ra.trans ⟨1, _, sVL (by rfl)⟩ ?_)

private theorem blankStart : Mm.init =
    zc .AW (-6) (List.replicate 3 blank) (List.replicate 14 blank) false := by
  have h (n : ℕ) : tapeOf (-6) (List.replicate n blank) = fun _ => false := by
    induction n with
    | zero => exact tapeOf_nil _
    | succ n ih => rw [List.replicate_succ', tapeOf_blank, ih]
  rw [zc, List.reverse_replicate, ← List.replicate_add, h]
  rfl

set_option maxRecDepth 4096 in
/-- The first 430 steps reach the middle phase with budget one. -/
theorem preRound : Ra Mm.init (ready .mid 7 [true, true] false 0 [] (-6)) := by
  rw [blankStart]
  simp only [List.replicate_succ, List.replicate_zero]
  iterate 430 bootStep
  exact (Rq.refl _).ra

/-- Seven pairs of fuel suffice to restart with a true seed. -/
theorem writer (g : ℕ) (G : List Pr) (b : ℤ) :
    Rq (K (g + 7) G b) (ready .init 0 [true, true] true g G b) := by
  unfold K ready leftPart
  rw [show g + 7 = 7 + g by omega, List.replicate_add]
  simp only [List.cons_append, List.replicate_succ, List.replicate_zero, List.nil_append]
  iterate 83 stp
  exact Rq.fin rfl rfl

end BBB.Sub
