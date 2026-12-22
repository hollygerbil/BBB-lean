import BBB.SubPh1

/-!
# Startup

The first 458 steps reach the initial phase with a seven-bit program and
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
    zc .D (-14) (List.replicate 7 blank) (List.replicate 7 blank) false := by
  have h (n : ℕ) : tapeOf (-14) (List.replicate n blank) = fun _ => false := by
    induction n with
    | zero => exact tapeOf_nil _
    | succ n ih => rw [List.replicate_succ', tapeOf_blank, ih]
  rw [zc, List.reverse_replicate, ← List.replicate_add, h]
  rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000 in
-- Check each of the 306 startup transitions.

private theorem boot : Ra Mm.init
    (ready .init 2 [true, false, true, true] true 3 (-14)) := by
  rw [blankStart, ready, ← zc_blank2 .O]
  simp only [List.replicate_succ, List.replicate_zero]
  iterate 306 bootStep
  exact (Rq.refl _).ra

set_option maxHeartbeats 2000000 in
-- Check both decrements including their guest runs.
/-- The first two decrements spend all the free pairs. -/
theorem preRound : Ra Mm.init
    (ready .init 2 [true, true, false, true, false, false, false] true 0 (-14)) := by
  refine boot.trans ?_
  unfold ready
  conv => lhs; rw [← zc_blank2]
  conv => rhs; rw [← zc_blank2]
  simp only [List.replicate_succ, List.replicate_zero, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  iterate 152 bootStep
  exact (Rq.refl _).ra

end BBB.Sub
