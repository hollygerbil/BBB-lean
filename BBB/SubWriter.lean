import BBB.SubPh1

/-!
# Startup and the initial program

On blank tape the machine writes a four-pair counter and an empty program.
The initial round begins with the zero seed. On subsequent starts the
machine uses the marker, the next eight fuel pairs and two pairs to the
left to write the initial configuration. The remaining fuel is untouched.
-/

namespace BBB.Sub

/-- Single step permitting a beep during startup. -/
local macro "bootStep" : tactic => `(tactic| first
  | refine Ra.trans ⟨1, _, sFR (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sFL (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sVR (by rfl) rfl⟩ ?_
  | refine Ra.trans ⟨1, _, sVL (by rfl)⟩ ?_)

private theorem blankStart : Mm.init =
    zc .BQ (-16) (List.replicate 8 blank) (List.replicate 4 blank) false := by
  have h (n : ℕ) : tapeOf (-16) (List.replicate n blank) = fun _ => false := by
    induction n with
    | zero => exact tapeOf_nil _
    | succ n ih => rw [List.replicate_succ', tapeOf_blank, ih]
  rw [zc, List.reverse_replicate, ← List.replicate_add, h]
  rfl

set_option maxRecDepth 4096 in
/-- The first 438 steps on blank tape start a round with budget one. -/
theorem preRound : Ra Mm.init (ready false 4 [] false 0 (-16)) := by
  rw [blankStart]
  simp only [List.replicate_succ, List.replicate_zero]
  iterate 438 bootStep
  exact (Rq.refl _).ra

/-- Write the phase bit and a counter of four. The program is empty. -/
theorem writer (g : ℕ) (b : ℤ) : Rq (K (g + 9) b) (ready false 4 [] true g (b - 4)) := by
  unfold K ready leftPart
  rw [zc_rebase, zc_rebase2,
    show b - 4 = b - 2 - 2 by omega,
    show g + 9 - 1 = 8 + g by omega, List.replicate_add]
  simp only [List.cons_append, List.replicate_succ, List.replicate_zero, List.nil_append]
  iterate 235 stp
  exact Rq.fin rfl rfl

end BBB.Sub
