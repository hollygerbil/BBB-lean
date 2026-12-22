import BBB.SubFail

/-!
# The end of a countdown

On underflow the machine traverses the zero program in both directions.
An available counter pair supplies the new delimiter. With an empty counter
the phase bit selects either the conversion of the program into a counter
or a quiet return to the writer.
-/

namespace BBB.Sub

/-- Complement the zero digits on the rightward pass, then return left
over them and the permanent zero. Convert the delimiter to a zero digit. -/
private theorem endScan (n : ℕ) (z : Pr) (l r : List Pr) (b : ℤ) :
    Rq (zc .O b (uP false :: fuelP :: z :: l)
      (((List.replicate n false).map Bool.not).map uP ++ blank :: r) false)
      (zc .H b l (z :: (List.replicate (n + 2) (uP false) ++ blank :: r)) true) := by
  simp only [List.map_replicate, Bool.not_false]
  refine kR (Xv := .P) (fun _ => uP false) (by decide) (by decide) (by fa) ?_
  refine Rq.of_l (l' := List.replicate (n + 1) (uP false) ++ fuelP :: z :: l) ?_
    (by simp [List.replicate_succ'])
  refine kL (Xv := .A) (X := fun _ => .Q) id (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp
  stp
  exact Rq.fin rfl (by simp [List.replicate_succ, rep_cons, blank])

/-- Spend one counter pair and restart with an all-ones program. -/
theorem qeM (f : Bool) (c n : ℕ) (x : Bool) (F : ℕ) (b : ℤ) :
    Rq (ready f (c + 1) (List.replicate n false) x F b)
      (ready f c (List.replicate (n + 1) true) x F b) := by
  unfold ready leftPart
  rw [List.replicate_succ, List.cons_append]
  refine (endScan n (uP false) _ _ b).trans ?_
  rw [List.replicate_succ, List.cons_append]
  iterate 5 stp
  exact Rq.fin rfl (by simp)

/-- During the first underflow of the counter, convert the old program
into a new unary counter and restore the delimiter at its far end. -/
theorem qeR (n : ℕ) (x : Bool) (F : ℕ) (b : ℤ) :
    Rq (ready false 0 (List.replicate n false) x F b)
      (ready true n [] x F b) := by
  unfold ready leftPart
  refine (endScan n Sp [uP false, Sp, fuelP] _ b).trans ?_
  rw [List.replicate_succ, List.cons_append]
  iterate 7 stp
  refine kR (Xv := .RNv) id (by decide) (by decide) (by fa) ?_
  refine Rq.of_l (l' := uP false :: uP false ::
      (List.replicate n (uP false) ++ [Sp, Sp, Sp, fuelP]))
    ?_ (by simp [List.replicate_succ, rep_cons])
  iterate 8 stp
  exact Rq.fin rfl rfl

/-- In the last phase return quietly. A missing final value bit is a
trailing blank, so in that case no more fuel may follow it. -/
theorem qeQ (n : ℕ) (x : Bool) (F : ℕ) (b : ℤ) (hx : x = false → F = 0) :
    Rq (ready true 0 (List.replicate n false) x F b)
      (K (n + (if x then 2 else 1) + F + 7) (b - 4)) := by
  unfold ready leftPart
  refine (endScan n Sp [Sp, Sp, fuelP] _ b).trans ?_
  iterate 7 stp
  refine kR (Xv := .AX) (fun _ => Sp) (by decide) (by decide) (by fa) ?_
  iterate 3 stp
  let ys := List.replicate (n + 2) Sp ++ [uP false, Sp, Sp, fuelP]
  have hy : ∀ p ∈ ys, p ≠ blank := by
    intro p hp
    simp only [ys, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> decide
  refine Rq.of_l (l' := ys) ?_ (by simp [ys])
  cases x
  · have hF := hx rfl
    subst F
    have tail : zc .BQ b ys [Sp, blank] true = zc .BQ b ys [Sp] true := by
      unfold zc
      rw [show ys.reverse ++ [Sp, blank] = (ys.reverse ++ [Sp]) ++ [blank] by simp,
        tapeOf_blank]
    change Rq (zc .BQ b ys [Sp, blank] true) _
    rw [tail]
    rw [show n + (if false then 2 else 1) + 0 + 7 = ys.length + 0 + 2 by simp [ys]]
    exact resetBQ ys b Sp 0 (by decide) hy
  · rw [show n + (if true then 2 else 1) + F + 7 = ys.length + (F + 1) + 2 by
      simp [ys]; omega]
    exact resetBQ ys b Sp (F + 1) (by decide) hy

end BBB.Sub
