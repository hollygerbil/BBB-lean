import BBB.SubPh1

/-!
# Startup and the initial program

The machine first builds a marker followed by nine fuel pairs on a blank
tape. On each subsequent start it uses two pairs to its left and the
first eight fuel pairs to write the first program. The remaining fuel is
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
    zc .BQ (-13) (List.replicate 6 blank) (List.replicate 6 blank) true := by
  have h (n : ℕ) : tapeOf (-13) (List.replicate n blank) = fun _ => false := by
    induction n with
    | zero => exact tapeOf_nil _
    | succ n ih => rw [List.replicate_succ', tapeOf_blank, ih]
  rw [zc, List.reverse_replicate, ← List.replicate_add, h]
  rfl

/-- The first 144 steps on blank tape give a round with one unused fuel pair. -/
theorem preRound : Ra Mm.init (K 10 (-13)) := by
  rw [blankStart]
  simp only [List.replicate_succ, List.replicate_zero]
  iterate 144 bootStep
  let r := blank :: Sp :: List.replicate 9 fuelP
  have h : zc .AG (-13) [] (r ++ [blank]) true = K 10 (-13) := by
    unfold K zc
    exact congrArg (fun t => GCfg.mk (some (φ .AG)) t (-12)) (tapeOf_blank (-13) r)
  rw [← h]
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
