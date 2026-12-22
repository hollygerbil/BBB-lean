import BBB.SubFail

/-!
# The end of a countdown

A nonempty unary counter supplies a new delimiter. On underflow the
machine inspects the word to the left, which is blank the first time
and a four-pair marker the second.
-/

namespace BBB.Sub

private theorem extendLeft (q : Q) (b : ℤ) (l r : List Pr) (t : Bool) :
    zc q b l r t = zc q (b-2) (l ++ [blank]) r t := by
  unfold zc
  simp only [List.reverse_append, List.reverse_singleton,
    List.cons_append, tapeOf_rebase, List.length_append, List.length_singleton]
  congr 1
  omega

private theorem endScan (n : ℕ) (l r : List Pr) (b : ℤ) :
    Rq (zc .O b (fuelP :: Sp :: l) ((List.replicate n false).map uP ++ blank :: r) false)
      (zc .HD b l (uP false :: uP false :: (List.replicate n Sp ++ blank :: r)) false) := by
  simp only [List.map_replicate]
  refine kR (Xv := .P) id (by decide) (by decide) (by fa) ?_
  refine Rq.of_l (l' := List.replicate n (uP false) ++ fuelP :: Sp :: l) ?_
    (by simp)
  refine kL (Xv := .H) (X := fun _ => .HG) (fun _ => Sp) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  iterate 3 stp
  exact Rq.fin rfl (by simp [blank])

theorem qeM (p : Phase) (c n F : ℕ) (b : ℤ) :
    Rq (ready p (c+1) (List.replicate n false) true F b)
      (ready p c (false :: List.replicate n true) true F b) := by
  unfold ready leftPart
  rw [List.replicate_succ, List.cons_append]
  refine (endScan n _ _ b).trans ?_
  iterate 4 stp
  exact Rq.fin rfl (by simp)

/-- Underflow on blank tape writes the marker. NN moves to the old
separator, where a delete consumes the seed. -/
private theorem renameD (n F : ℕ) (b : ℤ) :
    Rq (ready .init 0 (List.replicate n false) true F b)
      (zc .D (b-4) (fuelP :: uP false :: (List.replicate n Sp ++ marker .last))
        (Dtail F) true) := by
  refine (endScan n [] _ b).trans ?_
  rw [extendLeft, extendLeft, show b - 2 - 2 = b - 4 by omega]
  iterate 12 stp
  refine kR (Xv := .NN) id (by decide) (by decide) (by fa) ?_
  iterate 4 stp
  cases F with
  | zero =>
    rw [List.replicate_zero, zc_blank]
    stp
    exact Rq.fin (by simp; rfl) rfl
  | succ F =>
    rw [List.replicate_succ]
    stp
    exact Rq.fin (by simp; rfl) rfl

private theorem renamed (n F : ℕ) (b : ℤ) (hn : 2 ≤ n) :
    Rq (zc .D b (fuelP :: uP false :: (List.replicate n Sp ++ marker .last))
         (Sp :: List.replicate F fuelP) true)
      (ready .last (n-2) [true] true F b) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
  iterate 11 stp
  exact Rq.refl _

theorem qeR (n F : ℕ) (b : ℤ) (hn : 2 ≤ n) :
    Rq (ready .init 0 (List.replicate n false) true (F+1) b)
      (ready .last (n-2) [true] true F (b-4)) :=
  (renameD n (F+1) b).trans (renamed n F (b-4) hn)

theorem qeRF (n : ℕ) (b : ℤ) (hn : 2 ≤ n) :
    Ring (n-2+1+3) (ready .init 0 (List.replicate n false) true 0 b)
      (ready .last (n-2) [true] true 0 (b-4)) := by
  refine Ring.before ?_ (renameD n 0 b).ra
  refine Ring.after (failD _ _ _ ?_) (renamed n 0 (b-4) hn).ra
  refine ⟨fuelP :: uP false :: (List.replicate n Sp ++ [blank]), Sp, [Sp,fuelP],
    by simp [marker], rfl, by simp; omega⟩

/-! ## Recycling the tape after the last phase

The marker and the first three program pairs form a short synthetic
program. Its sweeps cross the remaining `k` program pairs and `F` free
pairs, first changing the flag cells and then the value cells.
-/

private def core : List Pr :=
  [uP false, uP false, Sp, Sp, Sp, Sp, fuelP, blank, blank]

set_option maxHeartbeats 1200000 in
-- The fixed part of the return path is checked one transition at a time.
private theorem openMarker (k F : ℕ) (b : ℤ) :
    Rq (ready .last 0 (List.replicate (k+3) false) true F b)
      (zc .AX (b-6) (Sp :: Sp :: blank :: core)
        (List.replicate k fuelP ++ Sp :: Sp :: List.replicate F fuelP) false) := by
  refine (endScan (k+3) (marker .last) _ b).trans ?_
  rw [extendLeft, extendLeft, extendLeft, show b - 2 - 2 - 2 = b - 6 by omega]
  simp only [List.replicate_succ, List.cons_append]
  iterate 58 stp
  refine kR (Xv := .AW) (fun _ => fuelP) (by decide) (by decide) (by fa) ?_
  iterate 4 stp
  simp only [List.map_replicate, List.reverse_replicate]
  refine kL (Xv := .BF) (X := fun _ => .BE) id (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  iterate 21 stp
  exact Rq.fin rfl (by simp)

private theorem pack (k F : ℕ) (b : ℤ) :
    Rq (zc .AX b (Sp :: Sp :: blank :: core)
        (List.replicate k fuelP ++ Sp :: Sp :: List.replicate F fuelP) false)
      (zc .C b core (blank :: List.replicate (k+F+6) (uP false)) true) := by
  refine kR (Xv := .AW) (fun _ => Sp) (by decide) (by decide) (by fa) ?_
  iterate 4 stp
  rw [← List.append_nil (List.replicate F fuelP)]
  refine kR (Xv := .AW) (fun _ => Sp) (by decide) (by decide) (by fa) ?_
  rw [zc_blank]
  stp; stp
  rw [zc_blank]
  iterate 4 stp
  simp only [List.map_replicate, List.reverse_replicate]
  refine kL (Xv := .C) (X := fun _ => .BQ) (fun _ => uP false) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  iterate 3 stp
  refine Rq.of_l (l' := Sp :: (List.replicate (k+1) Sp ++ blank :: core)) ?_
    (by simp [List.replicate_succ, rep_cons])
  stp; stp
  refine kL (Xv := .C) (X := fun _ => .BQ) (fun _ => uP false) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  refine Rq.fin rfl ?_
  simp only [List.map_replicate, List.reverse_replicate]
  rw [List.replicate_add (m := k+F) (n := 6)]
  simp [blank, List.replicate_succ', List.append_assoc, rep_cons]
  rw [List.replicate_add, List.append_assoc]

private def reload : List Pr :=
  [Sp, fuelP, fuelP, blank, Sp, Sp, Sp, fuelP, uP false, Sp, Sp, Sp, Sp]

set_option maxHeartbeats 1400000 in
-- The fixed part of the return path is checked one transition at a time.
private theorem reloadTape (d : ℕ) (b : ℤ) :
    Rq (zc .C b core (blank :: List.replicate (d+3) (uP false)) true)
      (zc .AW b reload (List.replicate d Sp) false) := by
  simp only [List.replicate_succ]
  iterate 77 stp
  rw [← List.append_nil (List.replicate d (uP false))]
  refine kR (Xv := .BB) (fun _ => Sp) (by decide) (by decide) (by fa) ?_
  simp only [List.map_replicate, List.reverse_replicate]
  rw [zc_blank]
  refine kL (Xv := .BE) (X := fun _ => .BF) id (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  iterate 47 stp
  rw [← zc_blank2 .AW b reload]
  exact Rq.fin rfl (by simp [blank])

set_option maxHeartbeats 800000 in
-- The fixed part of the return path is checked one transition at a time.
private theorem restart (d : ℕ) (b : ℤ) :
    Rq (zc .AW b reload (List.replicate d Sp) false)
      (ready .init 2 s0.P true (d+2) b) := by
  rw [← List.append_nil (List.replicate d Sp)]
  refine kR (Xv := .AX) (fun _ => uP false) (by decide) (by decide) (by fa) ?_
  rw [zc_blank]
  stp; stp
  rw [zc_blank]
  stp; stp
  simp only [List.map_replicate, List.reverse_replicate, reload]
  refine kL (Xv := .BQ) (X := fun _ => .BS) (fun _ => fuelP) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  iterate 57 stp
  unfold ready
  conv => rhs; rw [← zc_blank2]
  exact Rq.fin rfl (by simp [s0, blank, List.replicate_succ', List.append_assoc, rep_cons])

theorem qeQ (n F : ℕ) (b : ℤ) (hn : 3 ≤ n) :
    Rq (ready .last 0 (List.replicate n false) true F b)
      (ready .init 2 s0.P true (n+F+2) (b-6)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  refine (openMarker k F b).trans ((pack k F _).trans ?_)
  rw [show k+3+F = k+F+3 by omega]
  exact (reloadTape (k+F+3) _).trans (restart _ _)

end BBB.Sub
