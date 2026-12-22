import BBB.SubPh2

/-!
# The two command sweeps of the 50-state machine

Both sweeps use a single walk over the executed commands, the separator
and the spent queue. Every such pair has flag zero. On the return walk
the first zero flag to the left of the live queue switches the machine
from BE to BJ. The first subsequent one flag locates the current command.
-/

namespace BBB.Sub

/-- Sweep over the intervening pairs until the first live flag. -/
theorem walkFront (A : List Pr) (rd : List Bool) (op : Bool) (ur : List Bool)
    (d : ℕ) (r : List Pr) (b : ℤ) :
    Rq (CurC A rd (op :: ur) (blank :: (List.replicate d fuelP ++ r)) b)
      (zc (if op then .AY else .AL) b (List.replicate d fuelP ++ blank ::
        cmdTape A rd op ur) r false) := by
  unfold CurC
  cases op
  · stp
    refine Rq.of_r (r' := ((rd.map rP).reverse ++ blank :: List.replicate d fuelP) ++ r)
      ?_ (by simp)
    refine kR (Xv := .AN) id (by decide) (by decide) (by fa) ?_
    exact Rq.fin (by simp [cmdTape]) rfl
  · stp; stp; stp
    refine Rq.of_r (r' := ((rd.map rP).reverse ++ blank :: List.replicate d fuelP) ++ r)
      ?_ (by simp)
    refine kR (Xv := .AV) id (by decide) (by decide) (by fa) ?_
    exact Rq.fin (by simp [cmdTape]) rfl

private theorem backZeros (Y : Q) (z : Pr) (hY : δr Y z.1 = some (z.1, false, .BE))
    (hq : Y ≠ .y) (l r : List Pr) (D : List Bool) (v : Bool) (xs : List Bool)
    (op : Bool) (b : ℤ) :
    Rq (zc Y b ((D.map uP).reverse ++ rP v :: (xs.map rP ++ uP op :: l)) (z :: r) false)
      (zc .BK b l (uP op :: ((xs.map rP).reverse ++ rP v ::
        (D.map uP ++ z :: r))) false) := by
  refine kL (Xv := .BE) (X := fun _ => .BF) id (by decide)
    (fun _ => by decide) hY hq (by fa) ?_
  stp
  refine kL (Xv := .BJ) (X := fun _ => .BK) id (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp
  exact Rq.fin rfl (by simp)

/-- Return through the crossed part of the queue and the executed commands. -/
theorem walkBack (Y : Q) (z : Pr) (hY : δr Y z.1 = some (z.1, false, .BE))
    (hq : Y ≠ .y) (A : List Pr) (rd : List Bool) (op : Bool) (ur : List Bool)
    (d : ℕ) (D : List Bool) (r : List Pr) (b : ℤ) :
    Rq (zc Y b ((D.map uP).reverse ++ (List.replicate d fuelP ++ blank ::
        cmdTape A rd op ur)) (z :: r) false)
      (zc .BK b (ur.map uP ++ fuelP :: A) (uP op :: ((rd.map rP).reverse ++
        blank :: (List.replicate d fuelP ++ D.map uP ++ z :: r))) false) := by
  cases d with
  | zero =>
    simpa [cmdTape, blank] using backZeros Y z hY hq (ur.map uP ++ fuelP :: A)
      r D false rd op b
  | succ d =>
    simpa [cmdTape, blank, List.replicate_succ, List.append_assoc, rep_cons] using
      backZeros Y z hY hq (ur.map uP ++ fuelP :: A) r D true
        (List.replicate d true ++ false :: rd) op b

end BBB.Sub
