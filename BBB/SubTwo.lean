import BBB.SubPh1

/-!
# The two-bit overflow

For the two-bit program 11 with a true seed and no remaining fuel,
the first append overflows while the high physical bit is zero.
The writer then handles this short word. It beeps once and returns
to the same counter with program value 24 and a false seed.
-/

namespace BBB.Sub

theorem exceptional (p : Phase) (c : ℕ) (G : List Pr) (b : ℤ) :
    Ra (ready p c [true, true] true 0 G b)
      (ready p c [false, false, false, true, true] false 0 G b) := by
  let l := fuelP :: uP false :: blank :: Sp :: Sp :: fuelP :: leftPart p c G
  have before : Rq (ready p c [true, true] true 0 G b)
      (zc .y b l [fuelP, blank] false) := by
    unfold ready
    rw [← zc_blank2, ← zc_blank2, ← zc_blank2]
    simp only [List.map_cons, List.map_nil, List.replicate_zero, List.cons_append,
      List.nil_append, Bool.not_true]
    iterate 54 stp
    exact Rq.refl _
  have beep : Ra (zc .y b l [fuelP, blank] false) (zc .D b l [fuelP, blank] true) :=
    ⟨1, _, sFR (q := .y) (q' := .D) (w := false) (p := fuelP) (by rfl)⟩
  have after : Rq (zc .D b l [fuelP, blank] true)
      (ready p c [false, false, false, true, true] false 0 G b) := by
    unfold l
    iterate 25 stp
    exact Rq.refl _
  exact before.ra.trans (beep.trans after.ra)

end BBB.Sub
