import BBB.SubPh1

/-!
# The two command sweeps of the 55-state machine

The command value selects a forward walk. Both walks skip marked
instructions through the separator, then cross committed pairs and
spent pairs, with a change of state at the intervening 00.

The return walk crosses live data, spent pairs and the same 00.
It reaches the program separator with its bits unchanged.
-/

namespace BBB
namespace Sub

/-- The separator 11 puts both branches in their respective initial
state, independent of the last marked bit. -/
private theorem walkMarked {b : ℤ} (op : Bool) (ys : List Bool) (l r : List Pr)
    {q : Q} (hq : q ≠ .Ff1)
    (h : δr q true = some (true, true, if op then .F1d else .F1a0)) :
    Rq (zc q b l (ys.map uP ++ Sp :: r) false)
      (zc (if op then .F1a0 else .F1d) b (Sp :: ((ys.map uP).reverse ++ l)) r false) := by
  induction ys generalizing q l with
  | nil =>
    refine cFR h hq ?_
    cases op <;> stp <;> exact Rq.refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc]
    refine cFR h hq ?_
    cases op <;> cases x <;> stp <;> exact ih _ (by decide) (by rfl)

/-- From the value of the selected command to the flag of the front
live bit. The old records and the spent queue occupy m and d pairs. -/
theorem walkFront (l r : List Pr) (ys : List Bool) (m d : ℕ) (op : Bool) (b : ℤ) :
    Rq (zc .Mv b l (rP op :: (ys.map uP ++ Sp :: (List.replicate m fuelP ++
        blank :: (List.replicate d fuelP ++ r)))) true)
      (zc (if op then .F2a1 else .F2d) b (List.replicate d fuelP ++ blank ::
        (List.replicate m fuelP ++ Sp :: ((ys.map uP).reverse ++ rP op :: l))) r false) := by
  cases op
  · stp
    refine (walkMarked false ys _ _ (by decide) (by rfl)).trans ?_
    refine kR (X := .F1d) (Xv := .Bk2v) id (by decide) (by decide) (by fa) ?_
    stp; stp
    refine kR (X := .F2d) (Xv := .Bk1f) id (by decide) (by decide) (by fa) ?_
    exact Rq.fin (by simp [blank]) rfl
  · stp
    refine (walkMarked true ys _ _ (by decide) (by rfl)).trans ?_
    refine kR (X := .F1a0) (Xv := .F2a0v) id (by decide) (by decide) (by fa) ?_
    stp; stp
    refine kR (X := .F2a1) (Xv := .WLv) id (by decide) (by decide) (by fa) ?_
    exact Rq.fin (by simp [blank]) rfl

/-- Start at the live flag immediately to the right of the part of
the queue being crossed. End on the flag of the separator 11.

The value of every spent pair is one. If there are any spent pairs,
the first one crossed changes the return state from B2v to B1v.
Both states reach B1f after the two cells of the delimiter 00. -/
theorem walkBack (Y : Q) (hY : Y = .Dn ∨ Y = .B2v ∨ Y = .Ea1) (l r : List Pr)
    (D : List Bool) (m d : ℕ) (x : Bool) (b : ℤ) :
    Rq (zc Y b ((D.map uP).reverse ++ List.replicate d fuelP ++
        blank :: (List.replicate m fuelP ++ Sp :: l)) (uP x :: r) false)
      (zc .WL b l (Sp :: (List.replicate m fuelP ++ blank ::
        (List.replicate d fuelP ++ D.map uP ++ uP x :: r))) false) := by
  simp only [List.append_assoc]
  cases d with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    refine kL (Xv := .B2v) (X := fun a => if a.2 then .B2v else .B1v) id
      (by decide) (fun _ => by split <;> decide)
      (by rcases hY with rfl|rfl|rfl <;> rfl) (by rcases hY with rfl|rfl|rfl <;> decide) (by fa) ?_
    stp
    refine kL (Xv := .B1f) (X := fun _ => .WL) id
      (by decide) (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
    stp
    exact Rq.fin rfl (by simp [blank])
  | succ d =>
    rw [List.replicate_succ, List.cons_append]
    refine kL (Xv := .B2v) (X := fun a => if a.2 then .B2v else .B1v) id
      (by decide) (fun _ => by split <;> decide)
      (by rcases hY with rfl|rfl|rfl <;> rfl) (by rcases hY with rfl|rfl|rfl <;> decide) (by fa) ?_
    stp
    refine kL (Xv := .B1v) (X := fun _ => .B2v) id
      (by decide) (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
    stp
    refine kL (Xv := .B1f) (X := fun _ => .WL) id
      (by decide) (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
    stp
    exact Rq.fin rfl (by simp [blank, rep_cons])

end Sub
end BBB
