import BBB.SubPh1

/-!
# Startup and the initial program

The machine first builds a marker followed by four fuel pairs on a blank
tape. On each subsequent start it uses four pairs to its left and the
same four fuel pairs to write the first program. The remaining fuel is
untouched.
-/

namespace BBB.Sub

/-- Single step permitting a beep during startup. -/
local macro "bootStep" : tactic => `(tactic| first
  | refine Ra.trans ⟨1, _, sFR (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sFL (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sVR (by rfl) rfl⟩ ?_
  | refine Ra.trans ⟨1, _, sVL (by rfl)⟩ ?_)

private theorem blankStart : Mm.init =
    zc .BQ (-7) [blank, blank, blank] [blank, blank, blank, blank] true := by
  have h (n : ℕ) : tapeOf (-7) (List.replicate n blank) = fun _ => false := by
    induction n with
    | zero => exact tapeOf_nil _
    | succ n ih => rw [List.replicate_succ', tapeOf_blank, ih]
  have h7 : tapeOf (-7) [blank, blank, blank, blank, blank, blank, blank] = fun _ => false := h 7
  simp only [zc, List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append, h7]
  rfl

/-- On blank tape the first 32 steps supply the shortest round start. -/
theorem preRound : Ra Mm.init (K 5 (-7)) := by
  rw [blankStart]
  iterate 32 bootStep
  have h : zc .AG (-7) [] [blank, Sp, fuelP, fuelP, fuelP, fuelP, blank] true = K 5 (-7) := by
    unfold K zc
    exact congrArg (fun t => GCfg.mk (some (φ .AG)) t (-6))
      (tapeOf_blank (-7) [blank, Sp, fuelP, fuelP, fuelP, fuelP])
  rw [← h]
  exact (Rq.refl _).ra

/-- Write the phase bit and a counter of four. The program is empty. -/
theorem writer (g : ℕ) (b : ℤ) : Rq (K (g + 5) b) (ready false 4 [] true g (b - 8)) := by
  unfold K ready leftPart
  rw [zc_rebase, zc_rebase2, zc_rebase2, zc_rebase2,
    show b - 8 = b - 2 - 2 - 2 - 2 by omega,
    show g + 5 - 1 = 4 + g by omega, List.replicate_add]
  simp only [List.cons_append, List.replicate_succ, List.replicate_zero, List.nil_append]
  iterate 131 stp
  exact Rq.fin rfl rfl

end BBB.Sub
