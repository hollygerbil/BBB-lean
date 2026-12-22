import BBB.SubWalk
import BBB.SubGuest

/-!
# Queue operations on the 49-state machine

The queue starts immediately after a zero separator. A delete converts
the first live pair to a spent pair. An append converts the first free
pair to a live pair. If that pair is blank, the rollback sweep instead
recovers the spent pairs, the live queue and one extra pair.
-/

namespace BBB.Sub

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

def Rr (d : ℕ) (D : List Bool) (f : ℕ) : List Pr :=
  blank :: (List.replicate d fuelP ++ ((mask D).map uP ++ List.replicate f fuelP))

theorem toFront (A : List Pr) (rd : List Bool) (op : Bool) (ur : List Bool)
    (d : ℕ) (D : List Bool) (f : ℕ) (b : ℤ) :
    Rq (CurC A rd (op :: ur) (Rr d D f) b)
      (zc (if op then .AY else .AL) b (List.replicate d fuelP ++ blank :: cmdTape A rd op ur)
        ((mask D).map uP ++ List.replicate f fuelP) false) :=
  walkFront _ _ _ _ _ _ _

/-- Both sweeps complement each live value they cross. The mode only
changes the behavior at the end of the queue. -/
theorem flipScan {b : ℤ} : ∀ (D : List Bool) (t : Bool) (l r : List Pr) {c : GCfg (Fin 49)},
    Rq (zc (if t then .BA else .AW) b
        (((D.map Bool.not).map uP).reverse ++ l) r false) c →
    Rq (zc (if t then .BA else .AW) b l (D.map uP ++ r) false) c
  | [], _, _, _, _, k => k
  | x :: D, t, l, r, c, k => by
    have ih := flipScan D t (uP (!x) :: l) r (c := c) (by simpa using k)
    simp only [List.map_cons, List.cons_append]
    cases t <;> cases x <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_false, ite_true] at ih ⊢ <;> (stp; stp; exact ih)

private theorem flipFirst (x : Bool) (l r : List Pr) (b : ℤ) :
    Rq (zc .AU b l (uP (!x) :: r) false) (zc .BA b (uP x :: l) r false) := by
  cases x <;> (stp; stp; exact Rq.refl _)

/-- A delete complements all remaining physical queue bits. -/
theorem mDel (A : List Pr) (rd ur : List Bool) (d : ℕ) (x y : Bool)
    (D : List Bool) (f : ℕ) (b : ℤ) :
    Rq (CurC A rd (false :: ur) (Rr d (x :: y :: D) f) b)
      (Nx A (rd ++ [false]) ur (Rr (d + 1) (y :: D) f) b) := by
  refine (toFront A rd false ur d (x :: y :: D) f b).trans ?_
  have hm : mask (x :: y :: D) = x :: (!y) :: mask D := by
    simp [mask, List.map_map, Function.comp_def]
  simp only [Bool.false_eq_true, ite_false, hm, List.map_cons, List.cons_append]
  stp; stp
  refine (flipFirst y _ _ b).trans ?_
  refine flipScan (mask D) true _ _ ?_
  have k := nextCommand A rd false ur (d+1) y
    (((mask D).map Bool.not).map uP ++ List.replicate f fuelP) b
  have h := fun v r => walkBack .BA (rP v) (by rfl) (by decide)
    A rd false ur (d+1) (mask (y :: D)) r b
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
theorem mHalt (A : List Pr) (rd ur : List Bool) (d : ℕ) (x : Bool) (f : ℕ) (b : ℤ) :
    Rq (CurC A rd (false :: ur) (Rr d [x] f) b)
      (zc .D b (List.replicate (d+1) fuelP ++ blank :: cmdTape A rd false ur)
        (List.replicate f fuelP) true) := by
  refine (toFront A rd false ur d [x] f b).trans ?_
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
    (h : SafeRB ys) {c : GCfg (Fin 49)}
    (k : Rq (zc .BQ b l (q :: (ys.map (fun _ => fuelP)).reverse ++ [fuelP]) true) c) :
    Rq (zc .AW b (ys ++ q :: l) [] false) c := by
  rw [zc_blank, ← zc_blank2]
  stp; stp; stp; stp
  rw [← zc_blank2] at k
  refine kRB ys q _ _ (by rfl) (by decide) h ?_
  simpa using k

/-- With a zero at the front, leave the queue unchanged. -/
theorem mSkip (A : List Pr) (rd ur : List Bool) (d : ℕ) (D : List Bool) (f : ℕ) (b : ℤ) :
    Rq (CurC A rd (true :: ur) (Rr d (false :: D) f) b)
      (Nx A (rd ++ [true]) ur (Rr d (false :: D) f) b) := by
  refine (toFront A rd true ur d (false :: D) f b).trans ?_
  simp only [ite_true, mask, List.map_cons, List.cons_append]
  stp; stp
  refine (walkBack .BF (uP false) (by rfl) (by decide) A rd true ur d [] _ b).trans ?_
  simp only [List.append_assoc]
  exact nextCommand A rd true ur d false _ b

/-- Flip the masked tail and write a physical one. Its logical value
is the parity of the old tail length. -/
theorem mApp (A : List Pr) (rd ur : List Bool) (d : ℕ) (D : List Bool) (f : ℕ) (b : ℤ) :
    Rq (CurC A rd (true :: ur) (Rr d (true :: D) (f + 1)) b)
      (Nx A (rd ++ [true]) ur (Rr d (true :: (D.map Bool.not ++ [!decBit D.length])) f) b) := by
  refine (toFront A rd true ur d (true :: D) (f+1) b).trans ?_
  simp only [ite_true, mask, List.map_cons, List.cons_append, List.replicate_succ]
  stp; stp
  refine flipScan ((mask D).map Bool.not) false _ _ ?_
  simp only [Bool.false_eq_true, ite_false]
  stp; stp
  have k := nextCommand A rd true ur d true
    ((mask D).map uP ++ uP true :: List.replicate f fuelP) b
  have h := walkBack .BF (uP true) (by rfl) (by decide)
    A rd true ur d (true :: mask D) (List.replicate f fuelP) b
  simpa [Rr, mask_app, List.map_map, Function.comp_def] using h.trans (by
    simpa [Rr, mask_app] using k)

/-- If the physical high bit is one, AG starts a new placement after
restoring the separator. -/
theorem rbEnd (A : List Pr) (rd ur : List Bool) (r : List Pr) (b : ℤ)
    (hr : ∃ t, r = fuelP :: t) (hp : (rd ++ true :: ur).head? = some true) :
    Rq (zc .BQ b (cmdTape A rd true ur) (blank :: r) true)
      (zc .D b (blank :: cmdTape A rd true ur) r true) := by
  obtain ⟨t, rfl⟩ := hr
  cases rd with
  | nil =>
    unfold cmdTape
    iterate 6 stp
    exact Rq.refl _
  | cons v vs =>
    have hv : v = true := by simpa using hp
    subst v
    unfold cmdTape
    iterate 6 stp
    exact Rq.refl _

/-- No free pairs remain. Recover the entire queue, including its spent pairs. -/
theorem mExh (A : List Pr) (rd ur : List Bool) (d : ℕ) (D : List Bool) (b : ℤ)
    (hp : (rd ++ true :: ur).head? = some true) :
    Rq (CurC A rd (true :: ur) (Rr d (true :: D) 0) b)
      (zc .D b (blank :: cmdTape A rd true ur)
        (List.replicate (d + 2 + D.length) fuelP) true) := by
  refine (toFront A rd true ur d (true :: D) 0 b).trans ?_
  simp only [ite_true, mask, List.map_cons, List.cons_append, List.replicate_zero]
  stp; stp
  refine flipScan ((mask D).map Bool.not) false _ _ ?_
  simp only [Bool.false_eq_true, ite_false]
  refine Rq.of_l (l' := (((mask D).map uP).reverse ++ [uP true] ++
    List.replicate d fuelP) ++ blank :: cmdTape A rd true ur)
    ?_ (by simp [List.map_map, Function.comp_def])
  refine noSpace _ _ _ ?_ ?_
  · rw [← List.map_reverse, List.append_assoc, List.singleton_append]
    exact safeRB_data (safeRB_ones (fun p hp => by rw [List.eq_of_mem_replicate hp])) _
  rw [map_const_rev, List.cons_append, ← List.replicate_succ']
  refine (rbEnd A rd ur _ b ?_ hp).trans ?_
  · rw [List.replicate_succ]
    exact ⟨_, rfl⟩
  refine Rq.fin rfl ?_
  simp only [List.length_append, List.length_reverse, List.length_map, mask_length,
    List.length_cons, List.length_replicate, List.length_nil]
  congr 1; omega

end BBB.Sub
