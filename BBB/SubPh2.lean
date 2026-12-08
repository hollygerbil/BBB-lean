import BBB.SubPh1

/-!
# sub100: the cursor configuration; decrement, marking, the walk back to the cursor

Designed by Claude (Anthropic) under Alon Yuval's direction.

`Lft A0 j` = `A0 | LB1 | j ones (read) | stop bit 0` (everything left of the program),
`CurC A0 j rd ur Rt b`: state `Cur` on the `f` of the first unread program pair; the program is
`rd ++ ur` (`rd` read, `ur` unread), then `S`, then `Rt` (committed, run, fuel).
-/

namespace BBB
namespace Sub

def Lft (A0 : List Pr) (j : ℕ) : List Pr := A0 ++ Sp :: List.replicate j (rP true) ++ [rP false]

def CurC (A0 : List Pr) (j : ℕ) (rd ur : List Bool) (Rt : List Pr) (b : ℤ) : GCfg (Fin 84) :=
  zc .Cur b ((rd.map rP).reverse ++ (Lft A0 j).reverse) (ur.map uP ++ Sp :: Rt) false

theorem Lft_rev (A0 : List Pr) (j : ℕ) :
    (Lft A0 j).reverse = rP false :: (List.replicate j (rP true) ++ Sp :: A0.reverse) := by
  simp [Lft]

/-- Mark the whole program unread, walk back, cursor on its first pair. -/
theorem markL (A0 : List Pr) (j : ℕ) (p : List Bool) (Rt : List Pr) (b : ℤ) :
    Rq (zc .WM b (Lft A0 j).reverse (p.map rP ++ Sp :: Rt) false) (CurC A0 j [] p Rt b) := by
  unfold CurC
  refine kR (X := .WM) (Xv := .WMv) (fun x => (true, x.2)) (by decide) (by decide) (by fa) ?_
  refine Rq.of_l (l' := (p.map uP).reverse ++ rP false ::
    (List.replicate j (rP true) ++ Sp :: A0.reverse)) ?_ (by simp [Lft])
  refine kL (Xv := .B4v) (X := fun _ => .B4f) id (by decide) (fun _ => by decide) (by rfl)
    (by decide) (by fa) ?_
  stp; stp; stp
  exact Rq.fin (by simp [Lft]) (by simp)

/-- Decrement finds the first `1` of `P = 0^j 1 w`: cursor on the first pair of `w ++ [Z]`. -/
theorem decF (A0 : List Pr) (j : ℕ) (w : List Bool) (Rt : List Pr) (b : ℤ) :
    Rq (zc .Df b (Sp :: A0.reverse)
      ((List.replicate j false ++ true :: w ++ [false]).map rP ++ Sp :: Rt) false)
      (CurC A0 j [] (w ++ [false]) Rt b) := by
  refine Rq.of_r (r' := List.replicate j (rP false) ++
    (rP true :: ((w ++ [false]).map rP ++ Sp :: Rt))) ?_ (by simp)
  refine kR (X := .Df) (Xv := .Dv2) (fun x => (x.1, true)) (by decide) (by decide) (by fa) ?_
  stp; stp
  refine Rq.of_l (l' := (Lft A0 j).reverse) (markL A0 j (w ++ [false]) Rt b) ?_
  simp [Lft]

/-- Back to the cursor, program not finished (`Z` unread). -/
theorem backC {Y : Q} {z : Pr} {w : Bool} (hY : δr Y z.1 = some (w, false, .B1v))
    (hYq : Y ≠ .Ff1) (A0 : List Pr) (j : ℕ) (r0 : List Bool) (c0 : Bool) (u : List Bool)
    (Y' R : List Pr) (hY' : ∀ y ∈ Y', y.1 = false) (b : ℤ) :
    Rq (zc Y b (Y'.reverse ++ Sp :: (((u ++ [false]).map uP).reverse ++
        ((r0 ++ [c0]).map rP).reverse ++ (Lft A0 j).reverse)) (z :: R) false)
      (CurC A0 j (r0 ++ [c0]) (u ++ [false]) (Y' ++ (w, z.2) :: R) b) := by
  unfold CurC
  refine kL (Xv := .B1v) (X := fun _ => .B1f) id (by decide) (fun _ => by decide) hY hYq
    (hyp0L (fun c => by cases c <;> rfl) rfl (fa_rev hY')) ?_
  stp
  refine Rq.of_l (l' := uP false :: ((u.map uP).reverse ++ rP c0 ::
    ((r0.map rP).reverse ++ (Lft A0 j).reverse))) ?_ (by simp)
  stp; stp
  refine kL (Xv := .B4v) (X := fun _ => .B4f) id (by decide) (fun _ => by decide) (by rfl)
    (by decide) (by fa) ?_
  stp; stp; stp
  exact Rq.fin (by simp) (by simp)

/-- Back to the cursor at a cycle end (`Z` read): wrap, mark, cursor on the first pair. -/
theorem backW {Y : Q} {z : Pr} {w : Bool} (hY : δr Y z.1 = some (w, false, .B1v))
    (hYq : Y ≠ .Ff1) (A0 : List Pr) (j : ℕ) (r0 : List Bool)
    (Y' R : List Pr) (hY' : ∀ y ∈ Y', y.1 = false) (b : ℤ) :
    Rq (zc Y b (Y'.reverse ++ Sp :: (((r0 ++ [false]).map rP).reverse ++ (Lft A0 j).reverse))
        (z :: R) false)
      (CurC A0 j [] (r0 ++ [false]) (Y' ++ (w, z.2) :: R) b) := by
  refine kL (Xv := .B1v) (X := fun _ => .B1f) id (by decide) (fun _ => by decide) hY hYq
    (hyp0L (fun c => by cases c <;> rfl) rfl (fa_rev hY')) ?_
  stp
  refine Rq.of_l (l' := rP false :: (((r0.map rP).reverse ++ rP false ::
    List.replicate j (rP true)) ++ Sp :: A0.reverse)) ?_ (by simp [Lft])
  stp; stp
  refine kL (Xv := .B3v) (X := fun _ => .B3f) id (by decide) (fun _ => by decide) (by rfl)
    (by decide) (by fa) ?_
  stp; stp; stp
  refine Rq.of_r (r' := List.replicate j (rP true) ++ (rP false :: ((r0 ++ [false]).map rP ++
    Sp :: (Y' ++ (w, z.2) :: R)))) ?_ (by simp)
  refine kR (X := .WL) (Xv := .WLv) id (by decide) (by decide) (by fa) ?_
  stp; stp
  refine Rq.of_l (l' := (Lft A0 j).reverse) (markL A0 j (r0 ++ [false]) _ b) ?_
  simp [Lft]

end Sub
end BBB
