import BBB.SubPh2
import BBB.SubWalk

/-!
# A step of the reversed cyclic guest

During a run the committed part has `m` pairs, the spent part has `d`,
and the fuel region has `f`. A zero pair separates the first two parts.
The head returns to this separator on overflow.
-/

namespace BBB
namespace Sub

/-- Alternate the polarity of the live values, starting with the true
polarity at the front. Removing the front reverses every polarity. -/
def mask : List Bool → List Bool
  | [] => []
  | x :: D => x :: (mask D).map Bool.not

@[simp] theorem mask_singleton (x : Bool) : mask [x] = [x] := rfl

@[simp] theorem mask_length (D : List Bool) : (mask D).length = D.length := by
  induction D <;> simp_all [mask]

theorem mask_not (D : List Bool) : mask (D.map Bool.not) = (mask D).map Bool.not := by
  induction D <;> simp_all [mask]

theorem mask_last (D : List Bool) (x : Bool) :
    mask (D ++ [x]) = mask D ++ [if decBit D.length then x else !x] := by
  induction D with
  | nil => rfl
  | cons y D ih =>
    simp only [List.cons_append, mask, List.length_cons, Parity.decBit_succ, ih, List.map_append]
    cases decBit D.length <;> simp

/-- An active command always appends a physical one. -/
theorem mask_app (D : List Bool) :
    mask (true :: (D.map Bool.not ++ [!decBit D.length])) =
      true :: (mask D ++ [true]) := by
  rw [mask, mask_last, mask_not, List.length_map]
  cases decBit D.length <;> simp [List.map_map, Function.comp_def]

def Rr (m d : ℕ) (D : List Bool) (f : ℕ) : List Pr :=
  List.replicate m fuelP ++ blank :: (List.replicate d fuelP ++
    ((mask D).map uP ++ List.replicate f fuelP))

theorem Rr_head (m d : ℕ) (D : List Bool) (f : ℕ) :
    ∃ v t, Rr m d D f = rP v :: t := by
  cases m with
  | zero => exact ⟨false, _, rfl⟩
  | succ m =>
    unfold Rr
    rw [List.replicate_succ]
    exact ⟨true, _, rfl⟩

theorem toFront (A : List Pr) (rd : List Bool) (op : Bool) (ur : List Bool)
    (m d : ℕ) (D : List Bool) (f : ℕ) (b : ℤ) :
    Rq (CurC A rd (op :: ur) (Rr m d D f) b)
      (zc (if op then .F2a1 else .F2d) b (List.replicate d fuelP ++ blank ::
        (List.replicate m fuelP ++ Sp :: cmdTape A rd op ur))
        ((mask D).map uP ++ List.replicate f fuelP) false) :=
  walkFront _ _ (afterOp rd ur) _ _ _ _

/-- Return across any prefix of the live pairs. After a delete, the
turnaround flag is zero. After an append or a skip, it is one. -/
theorem fromFront (l : List Pr) (m d : ℕ) (D : List Bool)
    (Y : Q) (z : Pr) (r : List Pr) (b : ℤ)
    (hY : δr Y z.1 = some (z.1, false, .B2v)) (hq : Y ≠ .Ff1) :
    Rq (zc Y b ((D.map uP).reverse ++ (List.replicate d fuelP ++ blank ::
        (List.replicate m fuelP ++ Sp :: l))) (z :: r) false)
      (zc .WL b l (Sp :: (List.replicate m fuelP ++ blank ::
        (List.replicate d fuelP ++ D.map uP ++ z :: r))) false) := by
  simpa only [List.append_assoc] using walkBack Y z hY hq l r D m d b

/-- Both sweeps complement each live value they cross. The mode only
changes the behavior at the end of the queue. -/
theorem flipScan {b : ℤ} : ∀ (D : List Bool) (t : Bool) (l r : List Pr) {c : GCfg (Fin 53)},
    Rq (zc (if t then .Ga1 else .Ga0) b
        (((D.map Bool.not).map uP).reverse ++ l) r false) c →
    Rq (zc (if t then .Ga1 else .Ga0) b l (D.map uP ++ r) false) c
  | [], _, _, _, _, k => k
  | x :: D, t, l, r, c, k => by
    have ih := flipScan D t (uP (!x) :: l) r (c := c) (by simpa using k)
    simp only [List.map_cons, List.cons_append]
    cases t <;> cases x <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_false, ite_true] at ih ⊢ <;> (stp; stp; exact ih)

private theorem flipFirst (x : Bool) (l r : List Pr) (b : ℤ) :
    Rq (zc .Dn b l (uP (!x) :: r) false) (zc .Ga1 b (uP x :: l) r false) := by
  cases x <;> (stp; stp; exact Rq.refl _)

/-- Deleting the front reverses the mask on every remaining bit.
The first live flag distinguishes this case from a guest halt. -/
theorem mDel (A : List Pr) (rd ur : List Bool) (hp : (rd ++ false :: ur).getLast? = some false)
    (m d : ℕ) (x y : Bool) (D : List Bool) (f : ℕ) (b : ℤ) :
    Rq (CurC A rd (false :: ur) (Rr m d (x :: y :: D) f) b)
      (Nx A (rd ++ [false]) ur (Rr m (d + 1) (y :: D) f) b) := by
  refine (toFront A rd false ur m d (x :: y :: D) f b).trans ?_
  have hm : mask (x :: y :: D) = x :: (!y) :: mask D := by
    simp [mask, List.map_map, Function.comp_def]
  simp only [Bool.false_eq_true, ite_false, hm, List.map_cons, List.cons_append]
  stp; stp
  refine (flipFirst y _ _ b).trans ?_
  refine flipScan (mask D) true _ _ ?_
  have k := nextCommand A rd false ur hp (Rr m (d+1) (y :: D) f) b (Rr_head _ _ _ _)
  have h := fun v r => fromFront (cmdTape A rd false ur) m (d+1) (mask (y :: D)) .Ga1
    (rP v) r b (by rfl) (by decide)
  simp only [mask, List.map_cons, List.reverse_cons, List.append_assoc, List.replicate_succ,
    List.cons_append] at h
  cases f with
  | zero =>
    rw [List.replicate_zero, zc_blank]
    rw [← zc_blank2] at k
    refine (h false []).trans ?_
    simpa [Rr, blank, mask, List.replicate_succ] using k
  | succ f =>
    rw [List.replicate_succ]
    refine (h true _).trans ?_
    simpa [Rr, mask, List.replicate_succ] using k

/-- Deleting the last data bit starts the next placement. -/
theorem mHalt (A : List Pr) (rd ur : List Bool) (m d : ℕ) (x : Bool) (f : ℕ) (b : ℤ) :
    Rq (CurC A rd (false :: ur) (Rr m d [x] f) b)
      (zc .PlRv b (List.replicate (d+1) fuelP ++ blank ::
        (List.replicate m fuelP ++ Sp :: cmdTape A rd false ur))
        (List.replicate f fuelP) true) := by
  refine (toFront A rd false ur m d [x] f b).trans ?_
  simp only [Bool.false_eq_true, ite_false, mask_singleton, List.map_cons, List.map_nil,
    List.singleton_append]
  stp; stp
  cases f <;> simp only [List.replicate_zero, List.replicate_succ, zc_blank] <;> stp
  all_goals exact Rq.refl _

theorem map_const_rev (L : List Pr) (a : Pr) :
    (L.map (fun _ => a)).reverse = List.replicate L.length a := by
  simp [List.map_const']

/-- An attempted append on a blank pair makes a fresh fuel pair before
rolling back. -/
theorem noSpace {b : ℤ} (ys : List Pr) (q : Pr) (l : List Pr)
    (h : SafeRB ys) {c : GCfg (Fin 53)}
    (k : Rq (zc .RbV b l (q :: (ys.map (fun _ => fuelP)).reverse ++ [fuelP]) true) c) :
    Rq (zc .Ga0 b (ys ++ q :: l) [] false) c := by
  rw [zc_blank]
  stp; stp
  exact kRB ys q _ _ (by rfl) (by decide) h k

/-- With a zero at the front, leave the queue unchanged. -/
theorem mSkip (A : List Pr) (rd ur : List Bool) (hp : (rd ++ true :: ur).getLast? = some false)
    (m d : ℕ) (D : List Bool) (f : ℕ) (b : ℤ) :
    Rq (CurC A rd (true :: ur) (Rr m d (false :: D) f) b)
      (Nx A (rd ++ [true]) ur (Rr m d (false :: D) f) b) := by
  refine (toFront A rd true ur m d (false :: D) f b).trans ?_
  simp only [ite_true, mask, List.map_cons, List.cons_append]
  stp; stp
  refine (fromFront _ m d [] .Ea1 (uP false) _ b (by rfl) (by decide)).trans ?_
  simpa [Rr, mask] using nextCommand A rd true ur hp (Rr m d (false :: D) f) b (Rr_head _ _ _ _)

/-- Flip the masked tail and write a physical one. Its logical value
is the parity of the old tail length. -/
theorem mApp (A : List Pr) (rd ur : List Bool) (hp : (rd ++ true :: ur).getLast? = some false)
    (m d : ℕ) (D : List Bool) (f : ℕ) (b : ℤ) :
    Rq (CurC A rd (true :: ur) (Rr m d (true :: D) (f + 1)) b)
      (Nx A (rd ++ [true]) ur (Rr m d (true :: (D.map Bool.not ++ [!decBit D.length])) f) b) := by
  refine (toFront A rd true ur m d (true :: D) (f+1) b).trans ?_
  simp only [ite_true, mask, List.map_cons, List.cons_append, List.replicate_succ]
  stp; stp
  refine flipScan ((mask D).map Bool.not) false _ _ ?_
  simp only [Bool.false_eq_true, ite_false]
  stp; stp
  have k := nextCommand A rd true ur hp
    (Rr m d (true :: (D.map Bool.not ++ [!decBit D.length])) f) b (Rr_head _ _ _ _)
  have h := fromFront (cmdTape A rd true ur) m d (true :: mask D) .B2v (uP true)
    (List.replicate f fuelP) b (by rfl) (by decide)
  simpa [Rr, mask_app, List.map_map, Function.comp_def] using h.trans (by
    simpa [Rr, mask_app] using k)

/-- Convert the separator into a committed pair. Its left neighbor always
has value one. The machine reaches the first of the recovered queue pairs. -/
theorem rbEnd (m : ℕ) (l r : List Pr) {b : ℤ} {c : GCfg (Fin 53)}
    (hr : ∃ t, r = fuelP :: t)
    (k : Rq (zc .PlRv b (fuelP :: (List.replicate m fuelP ++ Sp :: l)) r true) c) :
    Rq (zc .RbV b (List.replicate m fuelP ++ Sp :: l) (blank :: r) true) c := by
  obtain ⟨t, rfl⟩ := hr
  cases m <;> simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
    List.cons_append] at k ⊢
  all_goals iterate 6 stp
  all_goals exact k

/-- No free pairs remain. Recover the entire queue, including its spent pairs. -/
theorem mExh (A : List Pr) (rd ur : List Bool) (m d : ℕ) (D : List Bool) (b : ℤ) :
    Rq (CurC A rd (true :: ur) (Rr m d (true :: D) 0) b)
      (zc .PlRv b (fuelP :: (List.replicate m fuelP ++ Sp :: cmdTape A rd true ur))
        (List.replicate (d + 2 + D.length) fuelP) true) := by
  refine (toFront A rd true ur m d (true :: D) 0 b).trans ?_
  simp only [ite_true, mask, List.map_cons, List.cons_append, List.replicate_zero]
  stp; stp
  refine flipScan ((mask D).map Bool.not) false _ _ ?_
  simp only [Bool.false_eq_true, ite_false]
  refine Rq.of_l (l' := (((mask D).map uP).reverse ++ [uP true] ++
    List.replicate d fuelP) ++ blank :: (List.replicate m fuelP ++ Sp ::
      cmdTape A rd true ur)) ?_ (by simp [List.map_map, Function.comp_def])
  refine noSpace _ _ _ ?_ ?_
  · rw [← List.map_reverse, List.append_assoc, List.singleton_append]
    exact safeRB_data (safeRB_ones (fun p hp => by rw [List.eq_of_mem_replicate hp])) _
  rw [map_const_rev, List.cons_append, ← List.replicate_succ']
  refine rbEnd m _ _ ?_ ?_
  · rw [List.replicate_succ]
    exact ⟨_, rfl⟩
  refine Rq.fin rfl ?_
  simp only [List.length_append, List.length_reverse, List.length_map, mask_length,
    List.length_cons, List.length_replicate, List.length_nil]
  congr 1; omega

end Sub
end BBB
