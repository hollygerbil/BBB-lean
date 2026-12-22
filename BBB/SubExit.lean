import BBB.SubFail

/-!
# Returning to the low end of the program after a record
-/

namespace BBB.Sub

/-- Reuse a committed record. The machine sets the spent prefix and
the boundary to 10, complements command bits, restores their flags, and finds the left
delimiter. It enters state Z1 on its value. -/
private theorem toLeft (A : List Pr) (rd ur : List Bool) (v : Bool)
    (n : ℕ) (x : Bool) (r : List Pr) (b : ℤ) :
    Rq (zc .D b (List.replicate n fuelP ++ blank :: (rd.map rP ++
      uP v :: (ur.map uP ++ fuelP :: A))) (Sp :: rP x :: r) true)
    (zc .Z1 b A (blank :: ((rd ++ v :: ur).reverse.map (fun p => uP (!p)) ++
      List.replicate (n+1) (uP false) ++ blank :: uP x :: r)) true) := by
  stp; stp; stp
  refine kL (Xv := .H) (X := fun _ => .HD) (fun _ => uP false) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp
  refine kL (Xv := .J) (X := fun _ => .K) (fun p => uP (!p.2)) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  refine cVL (q' := .K) (w := !v) (by cases v <;> rfl) (by decide) ?_
  refine kL (Xv := .L) (X := fun _ => .M) (fun p => uP (!p.2)) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp; stp
  exact Rq.fin rfl (by
    simp [blank, List.map_reverse, Function.comp_def, List.replicate_succ',
      List.append_assoc, rep_cons])

theorem placed (flag : Phase) (c : ℕ) (P rd ur : List Bool) (v : Bool)
    (n : ℕ) (x : Bool) (F : ℕ) (b : ℤ)
    (hp : P.reverse.map Bool.not = rd ++ v :: ur) :
    Rq (zc .D b (List.replicate n fuelP ++ blank :: (rd.map rP ++
      uP v :: (ur.map uP ++ fuelP :: leftPart flag c)))
      (Sp :: rP x :: List.replicate F fuelP) true)
      (ready flag c (P ++ List.replicate (n+1) false) x F b) := by
  refine (toLeft _ rd ur v n x _ b).trans ?_
  rw [← hp]
  simp only [List.map_reverse, List.reverse_reverse, List.map_map, List.append_assoc]
  stp
  unfold ready
  exact Rq.fin rfl (by simp [List.append_assoc])

end BBB.Sub
