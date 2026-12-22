import BBB.SubFail

/-!
# The end of a countdown

On underflow the machine reverses direction twice. A counter pair can
supply the new delimiter. With an empty counter, the phase header instead
selects a conversion of the program to a counter or a return to the writer.
-/

namespace BBB.Sub

/-- Complement the zero digits on the rightward pass, then return left
over them. Convert the delimiter to a zero digit. -/
private theorem endScan (n : ℕ) (z : Pr) (l r : List Pr) (b : ℤ) :
    Rq (zc .O b (fuelP :: z :: l)
      (((List.replicate n false).map Bool.not).map uP ++ blank :: r) false)
      (zc .H b l (z :: (List.replicate (n + 1) (uP false) ++ blank :: r)) true) := by
  simp only [List.map_replicate, Bool.not_false]
  refine kR (Xv := .P) (fun _ => uP false) (by decide) (by decide) (by fa) ?_
  refine Rq.of_l (l' := List.replicate n (uP false) ++ fuelP :: z :: l) ?_
    (by simp)
  refine kL (Xv := .A) (X := fun _ => .Q) id (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp
  stp
  exact Rq.fin rfl (by simp [List.replicate_succ, blank])

/-- Spend one counter pair and restart with an all-ones program. -/
theorem qeM (f : Phase) (c n : ℕ) (x : Bool) (F : ℕ) (G : List Pr) (b : ℤ) :
    Rq (ready f (c + 1) (List.replicate n false) x F G b)
      (ready f c (List.replicate (n + 1) true) x F G b) := by
  unfold ready leftPart
  simp only [List.append_assoc]
  rw [List.replicate_succ, List.cons_append]
  refine (endScan n (uP false) _ _ b).trans ?_
  rw [List.replicate_succ, List.cons_append]
  iterate 3 stp
  exact Rq.fin rfl (by simp [List.replicate_succ])

private theorem renameStart (n : ℕ) (G r : List Pr) (b : ℤ) :
    Rq (zc .O b (fuelP :: (marker .init ++ G))
      (((List.replicate n false).map Bool.not).map uP ++ blank :: r) false)
      (zc .X b (leftPart .mid n G) (blank :: r) false) := by
  refine (endScan n blank _ _ b).trans ?_
  rw [List.replicate_succ, List.cons_append]
  iterate 17 stp
  refine kR (Xv := .RNv) id (by decide) (by decide) (by fa) ?_
  exact Rq.fin (by simp [leftPart, marker, blank]) rfl

private theorem renameAgain (n : ℕ) (G r : List Pr) (b : ℤ) :
    Rq (zc .O b (fuelP :: (marker .mid ++ G))
      (((List.replicate n false).map Bool.not).map uP ++ blank :: r) false)
      (zc .X b (leftPart .last n G) (blank :: r) false) := by
  refine (endScan n blank _ _ b).trans ?_
  rw [List.replicate_succ, List.cons_append]
  iterate 21 stp
  refine kR (Xv := .RNv) id (by decide) (by decide) (by fa) ?_
  exact Rq.fin (by simp [leftPart, marker, blank]) rfl

/-- Both early phases convert the zero program to counter pairs. At the
right end the machine deletes the initial queue bit and looks for fuel. -/
private theorem renameD (p : Phase) (hp : p ≠ .last) (n : ℕ) (x : Bool) (F : ℕ)
    (G : List Pr) (b : ℤ) :
    Rq (ready p 0 (List.replicate n false) x F G b)
      (zc .D b (fuelP :: uP false :: leftPart p.next n G) (List.replicate F fuelP) true) := by
  have h : Rq (ready p 0 (List.replicate n false) x F G b)
      (zc .X b (leftPart p.next n G) (blank :: uP x :: List.replicate F fuelP) false) := by
    cases p with
    | init => exact renameStart n G _ b
    | mid => exact renameAgain n G _ b
    | last => exact absurd rfl hp
  refine h.trans ?_
  cases F with
  | zero =>
    rw [List.replicate_zero, ← zc_blank2 (r := [blank, uP x]), zc_blank]
    iterate 5 stp
    exact Rq.fin rfl rfl
  | succ F =>
    rw [List.replicate_succ]
    iterate 5 stp
    exact Rq.fin rfl rfl

private theorem renameFinish (p : Phase) (n F : ℕ) (G : List Pr) (b : ℤ) (hn : 1 ≤ n) :
    Rq (zc .D b (fuelP :: uP false :: leftPart p n G) (List.replicate (1 + F) fuelP) true)
      (ready p (n - 1) [true, true] (decide (F ≥ 1)) (F - 1) G b) := by
  have h := qeM p (n - 1) 1 (decide (F ≥ 1)) (F - 1) G b
  rw [Nat.sub_add_cancel hn] at h
  refine Rq.trans ?_ h
  cases F with
  | zero =>
    rw [List.replicate_one, ← zc_blank2]
    iterate 9 stp
    exact Rq.fin rfl rfl
  | succ F =>
    rw [Nat.add_comm 1, List.replicate_succ, List.replicate_succ]
    iterate 9 stp
    exact Rq.fin rfl (by simp [blank])

theorem qeR (p : Phase) (hp : p ≠ .last) (n F : ℕ) (G : List Pr) (b : ℤ) (hn : 1 ≤ n) :
    Rq (ready p 0 (List.replicate n false) true (1 + F) G b)
      (ready p.next (n - 1) [true, true] (decide (F ≥ 1)) (F - 1) G b) :=
  (renameD p hp n true (1 + F) G b).trans (renameFinish p.next n F G b hn)

/-- With no fuel, the same conversion beeps before placing its new seed. -/
theorem qeRF (p : Phase) (hp : p ≠ .last) (n : ℕ) (x : Bool) (G : List Pr) (b : ℤ)
    (hn : 1 ≤ n) :
    Ring n (ready p 0 (List.replicate n false) x 0 G b)
      (ready p.next (n - 1) [true, true] false 0 G b) := by
  refine Ring.before ?_ (renameD p hp n x 0 G b).ra
  refine Ring.after (failD _ b n ?_) (renameFinish p.next n 0 G b hn).ra
  cases p with
  | init =>
    refine ⟨fuelP :: uP false :: (List.replicate n (uP false) ++ [blank, blank]),
      Sp, Sp :: blank :: G, ?_, rfl, ?_⟩ <;> simp [leftPart, Phase.next, marker]
    omega
  | mid =>
    refine ⟨fuelP :: uP false :: (List.replicate n (uP false) ++ [blank, uP false, blank]),
      Sp, Sp :: blank :: G, ?_, rfl, ?_⟩ <;> simp [leftPart, Phase.next, marker]
    omega
  | last => exact absurd rfl hp

/-- The return pass converts the active pairs to fuel. A missing final
value bit is a trailing blank and does not contribute a fuel pair. -/
private theorem quietEnd (n : ℕ) (G : List Pr) (b : ℤ) (x : Bool) (F : ℕ)
    (hx : x = false → F = 0) :
    Rq (zc .C b (Sp :: (List.replicate n (uP false) ++
      Sp :: blank :: blank :: blank :: fuelP :: Sp :: blank :: G))
      (uP x :: List.replicate F fuelP) false)
      (K (n + F + (if x then 2 else 1) + 2) (fuelP :: Sp :: blank :: G) b) := by
  let ys := Sp :: (List.replicate n (uP false) ++ [Sp])
  refine Rq.of_l (l' := ys ++ blank :: blank :: blank :: fuelP :: Sp :: blank :: G)
    ?_ (by simp [ys])
  refine kL (Xv := .BQ) (X := fun p => if p.2 then .C else .BS)
    (fun _ => fuelP) (by decide) (fun p => by split <;> decide)
    (by rfl) (by decide) ?_ ?_
  · intro p hp
    simp only [ys, List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | ⟨_, rfl⟩ | rfl <;> decide
  stp
  stp
  unfold K
  have hy : (ys.map (fun _ => fuelP)).reverse = List.replicate (n + 2) fuelP := by
    simp [ys, List.replicate_succ, rep_cons]
  rw [hy]
  cases x
  · have hF := hx rfl
    subst F
    simp only [List.replicate_zero, Bool.false_eq_true, ↓reduceIte]
    rw [show n + 0 + 1 + 2 = n + 2 + 1 by omega]
    change Rq (zc .AG b _
      ((blank :: fuelP :: List.replicate (n + 2) fuelP) ++ [(false, false)]) true) _
    rw [zc_blank2]
    exact Rq.fin rfl (by simp [List.replicate_succ])
  · refine Rq.fin rfl ?_
    simp [List.replicate_succ, ← rep_cons]

/-- The last phase returns to the writer, retaining a short history on the left. -/
theorem qeQ (n : ℕ) (x : Bool) (F : ℕ) (G : List Pr) (b : ℤ) (hx : x = false → F = 0) :
    Rq (ready .last 0 (List.replicate n false) x F G b)
      (K (n + F + (if x then 2 else 1) + 2) (fuelP :: Sp :: blank :: G) b) := by
  unfold ready leftPart
  refine (endScan n blank _ _ b).trans ?_
  rw [List.replicate_succ, List.cons_append]
  iterate 15 stp
  refine kR (Xv := .BB) (fun _ => Sp) (by decide) (by decide) (by fa) ?_
  refine Rq.of_l (l' := List.replicate (n + 1) Sp ++
      blank :: blank :: blank :: Sp :: Sp :: blank :: G) ?_
    (by simp [List.replicate_succ, rep_cons, blank])
  refine kL (Xv := .BE) (X := fun _ => .BF) id (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  simp only [List.map_id, List.reverse_replicate]
  rw [List.replicate_succ, List.cons_append]
  iterate 21 stp
  refine kR (Xv := .AX) (fun _ => uP false) (by decide) (by decide) (by fa) ?_
  stp
  stp
  simp only [List.map_replicate, List.reverse_replicate]
  exact quietEnd n G b x F hx

end BBB.Sub
