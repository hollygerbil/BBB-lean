import BBB.SubFail

/-!
# The end of a countdown

The machine scans back over a program of zeros and raises all its value
bits. A counter pair can supply the new delimiter. With an empty counter,
the phase marker instead selects a conversion to counter pairs or a return
to the beginning of the first phase.
-/

namespace BBB.Sub

/-- Sweep back over the zero digits, converting the delimiter and
all the digits into ones. -/
private theorem endScan (n : ℕ) (z : Pr) (l r : List Pr) (b : ℤ) :
    Rq (zc .O b (fuelP :: z :: l) ((List.replicate n false).map uP ++ blank :: r) false)
      (zc .H b l (z :: (List.replicate (n + 1) Sp ++ blank :: r)) true) := by
  simp only [List.map_replicate]
  refine kR (Xv := .P) id (by decide) (by decide) (by fa) ?_
  refine Rq.of_l (l' := List.replicate n (uP false) ++ fuelP :: z :: l) ?_
    (by simp)
  refine kL (Xv := .A) (X := fun _ => .Q) (fun _ => Sp) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp
  stp
  exact Rq.fin rfl (by simp [List.replicate_succ, blank])

/-- Spend one counter pair and restart with an all-ones program. -/
theorem qeM (f : Phase) (c n : ℕ) (x : Bool) (F : ℕ) (b : ℤ) :
    Rq (ready f (c + 1) (List.replicate n false) x F b)
      (ready f c (List.replicate (n + 1) true) x F b) := by
  unfold ready leftPart
  rw [List.replicate_succ, List.cons_append]
  refine (endScan n (uP false) _ _ b).trans ?_
  iterate 3 stp
  exact Rq.fin rfl (by simp)

/-- The first two phases change the marker and turn the program and
its old delimiter into counter pairs. -/
private theorem renameStart (p : Phase) (hp : p ≠ .last) (n : ℕ) (r : List Pr) (b : ℤ) :
    Rq (zc .O b (fuelP :: marker p) ((List.replicate n false).map uP ++ blank :: r) false)
      (zc .NN b (leftPart p.next (n + 1)) (blank :: r) false) := by
  have h : Rq (zc .O b (fuelP :: marker p)
      ((List.replicate n false).map uP ++ blank :: r) false)
      (zc .NN b (marker p.next) (List.replicate (n + 1) Sp ++ blank :: r) false) := by
    cases p with
    | init =>
      refine (endScan n Sp _ _ b).trans ?_
      iterate 7 stp
      exact Rq.fin rfl rfl
    | mid =>
      refine (endScan n Sp _ _ b).trans ?_
      iterate 5 stp
      exact Rq.fin rfl rfl
    | last => exact absurd rfl hp
  refine h.trans ?_
  refine kR (Xv := .WW) (fun _ => uP false) (by decide) (by decide) (by fa) ?_
  exact Rq.fin (by simp [leftPart]) rfl

private theorem renameD (p : Phase) (hp : p ≠ .last) (n : ℕ) (x : Bool) (F : ℕ)
    (b : ℤ) :
    Rq (ready p 0 (List.replicate n false) x F b)
      (zc .D b (fuelP :: uP false :: leftPart p.next (n + 1)) (Dtail F) true) := by
  refine (renameStart p hp n _ b).trans ?_
  cases F with
  | zero =>
    rw [List.replicate_zero, ← zc_blank2 (r := [blank, uP x])]
    iterate 5 stp
    exact Rq.fin rfl rfl
  | succ F =>
    rw [List.replicate_succ]
    iterate 5 stp
    exact Rq.fin rfl (by simp [Dtail])

private theorem renameFinish (p : Phase) (n F : ℕ) (b : ℤ) :
    Rq (zc .D b (fuelP :: uP false :: leftPart p (n + 1)) (Dtail (1 + F)) true)
      (ready p n [true, true] (decide (F ≥ 1)) (F - 1) b) := by
  refine Rq.trans ?_ (qeM p n 1 (decide (F ≥ 1)) (F - 1) b)
  cases F with
  | zero =>
    rw [← zc_blank2]
    iterate 9 stp
    exact Rq.fin rfl rfl
  | succ F =>
    simp only [Dtail, Nat.add_pos_left (Nat.zero_lt_one), decide_true, Nat.add_sub_cancel_left,
      List.replicate_succ]
    iterate 9 stp
    exact Rq.fin rfl (by simp [blank])

theorem qeR (p : Phase) (hp : p ≠ .last) (n F : ℕ) (b : ℤ) :
    Rq (ready p 0 (List.replicate n false) true (1 + F) b)
      (ready p.next n [true, true] (decide (F ≥ 1)) (F - 1) b) :=
  (renameD p hp n true (1 + F) b).trans (renameFinish p.next n F b)

/-- With no fuel, the same conversion beeps before placing its new seed. -/
theorem qeRF (p : Phase) (hp : p ≠ .last) (n : ℕ) (x : Bool) (b : ℤ) :
    Ring (n + 2) (ready p 0 (List.replicate n false) x 0 b)
      (ready p.next n [true, true] false 0 b) := by
  refine Ring.before ?_ (renameD p hp n x 0 b).ra
  refine Ring.after (failD _ b (n + 2) ?_) (renameFinish p.next n 0 b).ra
  refine ⟨fuelP :: uP false :: List.replicate (n + 1) (uP false), Sp,
    (marker p.next).tail, ?_, rfl, ?_⟩
  · cases p <;> rfl
  · simp

/-! ## Returning to the first phase

The last phase begins with two sweeps through the former digits. After
these, the machine uses pairs with their boundaries shifted left one cell.
-/

private theorem firstSweeps (k : ℕ) (r : List Pr) (b : ℤ) :
    Rq (zc .H b [blank, Sp, fuelP]
      (Sp :: (List.replicate (k + 4) Sp ++ blank :: r)) true)
      (zc .BI b [fuelP] (Sp :: uP false :: blank :: uP false :: uP false ::
        (List.replicate (k + 2) Sp ++ blank :: r)) true) := by
  rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
  iterate 11 stp
  refine kR (Xv := .BA) (fun _ => fuelP) (by decide) (by decide) (by fa) ?_
  stp
  stp
  simp only [List.map_replicate, List.reverse_replicate]
  refine kL (Xv := .BF) (X := fun _ => .BE) id (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  simp only [List.map_id, List.reverse_replicate]
  rw [List.replicate_succ, List.cons_append]
  iterate 13 stp
  refine kR (Xv := .BA) (fun _ => Sp) (by decide) (by decide) (by fa) ?_
  stp
  stp
  simp only [List.map_replicate, List.reverse_replicate]
  refine kL (Xv := .BF) (X := fun _ => .BE) id (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  iterate 10 stp
  exact Rq.fin rfl (by simp [List.replicate_succ, blank, rep_cons])

/-- Re-pair a sequence of bits with an extra initial bit. -/
private def shift : Bool → List Pr → List Pr
  | x, [] => [(x, false)]
  | x, (f, v) :: t => (x, f) :: shift v t

private theorem shiftValue (x : Bool) (l : List Pr) (i : ℕ) :
    (pairAt (shift x l) i).2 = (pairAt l i).1 ∧
    (pairAt (shift x l) (i + 1)).1 = (pairAt l i).2 := by
  induction l generalizing x i with
  | nil => cases i <;> exact ⟨rfl, rfl⟩
  | cons p l ih =>
    rcases p with ⟨f, v⟩
    cases i with
    | zero => cases l <;> exact ⟨rfl, rfl⟩
    | succ i => simpa only [shift, pairAt, List.getElem?_cons_succ] using ih v i

private theorem shiftTape (b : ℤ) (l : List Pr) :
    tapeOf (b - 1) (shift false l) = tapeOf b l := by
  funext z
  unfold tapeOf
  by_cases h : b ≤ z
  · rw [ite_eq_left (by omega), ite_eq_left h]
    by_cases he : (z - b).toNat % 2 = 0
    · rw [ite_eq_right (by omega), ite_eq_left he,
        show (z - (b - 1)).toNat / 2 = (z - b).toNat / 2 by omega, (shiftValue _ _ _).1]
    · rw [ite_eq_left (by omega), ite_eq_right he,
        show (z - (b - 1)).toNat / 2 = (z - b).toNat / 2 + 1 by omega, (shiftValue _ _ _).2]
  · rw [ite_eq_right h]
    split
    · rw [ite_eq_left (by omega), show (z - (b - 1)).toNat / 2 = 0 by omega]
      cases l <;> rfl
    · rfl

private theorem shiftOnes (n : ℕ) (r : List Pr) :
    shift true (List.replicate n Sp ++ r) = List.replicate n Sp ++ shift true r := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, shift, ih]

private theorem shiftFuel (n : ℕ) :
    shift true (List.replicate n fuelP) = List.replicate (n + 1) (uP false) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, shift, ih, ← List.replicate_succ]

/-- The rightmost zero is implicit if only the seed flag remains. -/
private theorem moveBoundary (k : ℕ) (x : Bool) (F : ℕ) (b : ℤ)
    (hx : x = false → F = 0) :
    zc .BI b [fuelP] (Sp :: uP false :: blank :: uP false :: uP false ::
      (List.replicate (k + 2) Sp ++ blank :: uP x :: List.replicate F fuelP)) true =
    zc .BI (b - 1) [Sp, blank]
      (Sp :: blank :: fuelP :: fuelP :: fuelP :: (List.replicate (k + 1) Sp ++
        uP false :: fuelP :: List.replicate (F + (if x then 1 else 0)) (uP false))) false := by
  unfold zc
  congr 1
  · rw [← shiftTape b, List.replicate_succ]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, blank,
      shift, shiftOnes]
    cases x with
    | true => rw [shiftFuel]; rfl
    | false =>
      specialize hx rfl
      subst F
      simp only [List.replicate_zero, shift, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      symm
      rw [← tapeOf_blank]
      simp [blank]
  · simp
    omega

/-- With the new pair boundaries the first rightward pass flips the
middle block to counter pairs. The second restores it and flips the
rightmost block. -/
private theorem secondSweeps (k d : ℕ) (b : ℤ) :
    Rq (zc .BI b [Sp, blank]
        (Sp :: blank :: fuelP :: fuelP :: fuelP :: (List.replicate (k + 1) Sp ++
          uP false :: fuelP :: List.replicate d (uP false))) false)
      (zc .AW b (List.replicate d Sp ++ uP false :: uP false ::
        (List.replicate k Sp ++ [Sp, fuelP, fuelP, fuelP, blank, fuelP, Sp, blank])) [] false) := by
  rw [List.replicate_succ, List.cons_append]
  iterate 12 stp
  refine kR (Xv := .AX) (fun _ => uP false) (by decide) (by decide) (by fa) ?_
  iterate 6 stp
  simp only [List.map_replicate, List.reverse_replicate]
  refine kL (Xv := .BE) (X := fun _ => .BF) id (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  simp only [List.map_id, List.reverse_replicate]
  iterate 27 stp
  refine kR (Xv := .AX) (fun _ => Sp) (by decide) (by decide) (by fa) ?_
  iterate 4 stp
  rw [← List.append_nil (List.replicate d (uP false))]
  refine kR (Xv := .AX) (fun _ => Sp) (by decide) (by decide) (by fa) ?_
  exact Rq.fin (by simp [blank]) rfl

/-- Roll back from the first empty pair, converting all the nonzero
pairs to fuel until the zero in the marker. -/
private theorem recycle (k d : ℕ) (b : ℤ) :
    Rq (zc .AW b (List.replicate d Sp ++ uP false :: uP false ::
        (List.replicate k Sp ++ [Sp, fuelP, fuelP, fuelP, blank, fuelP, Sp, blank])) [] false)
      (zc .BS b [fuelP, Sp, blank] (List.replicate (k + d + 8) fuelP) false) := by
  rw [zc_blank]
  stp
  stp
  rw [zc_blank]
  let ys := uP false :: (List.replicate d Sp ++ uP false :: uP false ::
    (List.replicate k Sp ++ [Sp, fuelP, fuelP, fuelP]))
  refine Rq.of_l (l' := ys ++ [blank, fuelP, Sp, blank]) ?_ (by simp [ys, blank])
  refine kL (Xv := .BQ) (X := fun p => if p.2 then .C else .BS)
    (fun _ => fuelP) (by decide) (fun p => by split <;> decide)
    (by rfl) (by decide) ?_ ?_
  · intro p hp
    simp only [ys, List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | ⟨_, rfl⟩ | rfl | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> decide
  stp
  have hy : (ys.map (fun _ => fuelP)).reverse = List.replicate (k + d + 7) fuelP := by
    rw [List.map_const', List.reverse_replicate]
    congr 1
    simp [ys]
    omega
  rw [hy]
  change Rq (zc .BS b _ ((fuelP :: List.replicate (k + d + 7) fuelP) ++ [(false, false)])
    false) _
  rw [zc_blank2]
  exact Rq.fin rfl List.replicate_succ.symm

/-- Fixed prefix establishing the first phase. The smallest case has
eight fuel pairs to the right of the head, including its current pair. -/
private theorem restart (g : ℕ) (b : ℤ) :
    Rq (zc .BS b [fuelP, Sp, blank] (List.replicate (g + 8) fuelP) false)
      (ready .init 1 [true, true] true (g + 1) b) := by
  rw [Nat.add_comm g, List.replicate_add]
  simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
  iterate 66 stp
  exact Rq.trans (Rq.fin rfl rfl) (qeM .init 1 1 true (g + 1) b)

/-- At the last phase, one extra cell on the left lets the machine
reuse the whole block of digits and all the remaining fuel. -/
theorem qeQ (n : ℕ) (x : Bool) (F : ℕ) (b : ℤ) (hx : x = false → F = 0) (hn : 3 ≤ n) :
    Rq (ready .last 0 (List.replicate n false) x F b)
      (ready .init 1 [true, true] true (n + F + (if x then 2 else 1) - 3) (b - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let d := F + (if x then 1 else 0)
  refine (endScan (k + 3) Sp _ _ b).trans ?_
  refine (firstSweeps k _ b).trans ?_
  rw [moveBoundary k x F b hx]
  refine (secondSweeps k d (b - 1)).trans ?_
  refine (recycle k d (b - 1)).trans ?_
  rw [show k + 3 + F + (if x then 2 else 1) - 3 = k + d + 1 by
    unfold d; split <;> omega]
  exact restart (k + d) (b - 1)

end BBB.Sub
