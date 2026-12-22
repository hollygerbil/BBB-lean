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

def Rr (m d : ℕ) (D : List Bool) (f : ℕ) : List Pr :=
  List.replicate m fuelP ++ blank :: (List.replicate d fuelP ++
    (D.map uP ++ List.replicate f fuelP))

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
        (D.map uP ++ List.replicate f fuelP) false) :=
  walkFront _ _ (afterOp rd ur) _ _ _ _

/-- At the right end of the data, the return has the same effect whether
the head is in Dn or in the return state B2v. -/
theorem fromFront (A : List Pr) (rd : List Bool) (op : Bool) (ur : List Bool)
    (hp : (rd ++ op :: ur).getLast? = some false) (m d : ℕ) (D : List Bool)
    (z : Bool) (E : List Bool) (f : ℕ) (b : ℤ) (Y : Q) (hY : Y = .Dn ∨ Y = .B2v) :
    Rq (zc Y b ((D.map uP).reverse ++ (List.replicate d fuelP ++ blank ::
        (List.replicate m fuelP ++ Sp :: cmdTape A rd op ur)))
        (uP z :: (E.map uP ++ List.replicate f fuelP)) false)
      (Nx A (rd ++ [op]) ur (Rr m d (D ++ z :: E) f) b) := by
  have h := walkBack Y hY (cmdTape A rd op ur) (E.map uP ++ List.replicate f fuelP)
    D m d z b
  simp only [List.append_assoc] at h
  refine h.trans ?_
  refine Rq.of_r (nextCommand A rd op ur hp _ b (Rr_head _ _ _ _)) ?_
  simp [Rr]

/-- Delete a bit and return to the program when data remains. -/
theorem mDel (A : List Pr) (rd ur : List Bool) (hp : (rd ++ false :: ur).getLast? = some false)
    (m d : ℕ) (x y : Bool) (D : List Bool) (f : ℕ) (b : ℤ) :
    Rq (CurC A rd (false :: ur) (Rr m d (x :: y :: D) f) b)
      (Nx A (rd ++ [false]) ur (Rr m (d + 1) (y :: D) f) b) := by
  refine (toFront A rd false ur m d (x :: y :: D) f b).trans ?_
  simp only [Bool.false_eq_true, ite_false, List.map_cons, List.cons_append]
  stp; stp
  exact fromFront A rd false ur hp m (d+1) [] y D f b .Dn (.inl rfl)

/-- Deleting the last data bit starts the next placement. -/
theorem mHalt (A : List Pr) (rd ur : List Bool) (m d : ℕ) (x : Bool) (f : ℕ) (b : ℤ) :
    Rq (CurC A rd (false :: ur) (Rr m d [x] f) b)
      (zc .PlRv b (List.replicate (d+1) fuelP ++ blank ::
        (List.replicate m fuelP ++ Sp :: cmdTape A rd false ur))
        (List.replicate f fuelP) true) := by
  refine (toFront A rd false ur m d [x] f b).trans ?_
  simp only [Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, List.singleton_append]
  stp; stp
  cases f <;> simp only [List.replicate_zero, List.replicate_succ, zc_blank] <;> stp
  all_goals exact Rq.refl _

theorem map_const_rev (L : List Pr) (a : Pr) :
    (L.map (fun _ => a)).reverse = List.replicate L.length a := by
  simp [List.map_const']

/-- Walk across the tail of the queue. Each step complements one bit and
changes the value to append. The initial mode is also a parameter because
the sweep following a beep joins this walk one pair later. -/
theorem flipScan {b : ℤ} : ∀ (D : List Bool) (t : Bool) (l r : List Pr) {c : GCfg (Fin 56)},
    Rq (zc (if (if decBit D.length then t else !t) then .Ga1 else .Ga0) b
        (((D.map Bool.not).map uP).reverse ++ l) r false) c →
    Rq (zc (if t then .Ga1 else .Ga0) b l (D.map uP ++ r) false) c
  | [], t, l, r, c, k => by
    simpa [decBit] using k
  | x :: D, t, l, r, c, k => by
    have ih := flipScan D (!t) (uP (!x) :: l) r (c := c) (by
      simpa [Parity.decBit_succ] using k)
    simp only [List.map_cons, List.cons_append]
    cases t <;> cases x <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_false, ite_true] at ih ⊢ <;> (stp; stp; exact ih)

/-- Both output states begin rollback at a blank pair. -/
theorem noSpace {b : ℤ} (t : Bool) (ys : List Pr) (q : Pr) (l : List Pr)
    (h : SafeRB ys) {c : GCfg (Fin 56)}
    (k : Rq (zc .RbV b l (q :: (ys.map (fun _ => fuelP)).reverse ++ [blank]) true) c) :
    Rq (zc (if t then .Ga1 else .Ga0) b (ys ++ q :: l) [] false) c := by
  rw [zc_blank]
  cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    (stp; stp; exact kRB ys q _ _ (by rfl) (by decide) h k)

/-- A zero front implies a previous deletion. The value of the last
spent pair is one, so the skip can return via `Ff4`. -/
theorem skipSpent {b : ℤ} {L r : List Pr} (hL : ∃ l, L = fuelP :: l) {c : GCfg (Fin 56)}
    (k : Rq (zc .Dn b L (uP false :: r) false) c) :
    Rq (zc .Ea1 b L (uP false :: r) false) c := by
  obtain ⟨l, rfl⟩ := hL
  stp; stp
  exact k

/-- An appended one also has a live flag, so it can use the same return path. -/
theorem afterOne {b : ℤ} {l r : List Pr} {c : GCfg (Fin 56)}
    (k : Rq (zc .B2v b l (Sp :: r) false) c) :
    Rq (zc .Ff4 b l (Sp :: r) false) c := by
  stp; stp
  exact k

/-- With a zero at the front, leave the queue unchanged. -/
theorem mSkip (A : List Pr) (rd ur : List Bool) (hp : (rd ++ true :: ur).getLast? = some false)
    (m d : ℕ) (hd : 0 < d) (D : List Bool) (f : ℕ) (b : ℤ) :
    Rq (CurC A rd (true :: ur) (Rr m d (false :: D) f) b)
      (Nx A (rd ++ [true]) ur (Rr m d (false :: D) f) b) := by
  refine (toFront A rd true ur m d (false :: D) f b).trans ?_
  simp only [ite_true, List.map_cons, List.cons_append]
  stp; stp
  refine skipSpent ?_ (fromFront A rd true ur hp m d [] false D f b .Dn (.inl rfl))
  cases d with
  | zero => omega
  | succ d => rw [List.replicate_succ]; exact ⟨_, rfl⟩

/-- Flip the tail and use the next pair for its parity. -/
theorem mApp (A : List Pr) (rd ur : List Bool) (hp : (rd ++ true :: ur).getLast? = some false)
    (m d : ℕ) (D : List Bool) (f : ℕ) (b : ℤ) :
    Rq (CurC A rd (true :: ur) (Rr m d (true :: D) (f + 1)) b)
      (Nx A (rd ++ [true]) ur (Rr m d (true :: (D.map Bool.not ++ [!decBit D.length])) f) b) := by
  refine (toFront A rd true ur m d (true :: D) (f+1) b).trans ?_
  simp only [ite_true, List.map_cons, List.cons_append, List.replicate_succ]
  stp; stp
  refine flipScan D false _ _ ?_
  cases he : decBit D.length <;>
  · simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false]
    stp; stp
    try refine afterOne ?_
    first
    | simpa using fromFront A rd true ur hp m d (true :: D.map Bool.not) false [] f b .Dn (.inl rfl)
    | simpa using fromFront A rd true ur hp m d (true :: D.map Bool.not) true [] f b .B2v (.inr rfl)

/-- The first zero pair is the guest boundary. Its left neighbor is
a committed pair or the separator. Both have value one. -/
theorem rbEnd (m : ℕ) (l r : List Pr) {b : ℤ} {c : GCfg (Fin 56)}
    (k : Rq (zc .PlRv b (List.replicate m fuelP ++ Sp :: l) (fuelP :: r) true) c) :
    Rq (zc .RbV b (List.replicate m fuelP ++ Sp :: l) (blank :: r) true) c := by
  cases m <;> simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
    List.cons_append] at k ⊢ <;> (stp; stp; stp; stp; exact k)

/-- No free pairs remain. Recover the entire queue, including its spent pairs. -/
theorem mExh (A : List Pr) (rd ur : List Bool) (m d : ℕ) (D : List Bool) (b : ℤ) :
    Rq (CurC A rd (true :: ur) (Rr m d (true :: D) 0) b)
      (zc .PlRv b (List.replicate m fuelP ++ Sp :: cmdTape A rd true ur)
        (List.replicate (d + 2 + D.length) fuelP) true) := by
  refine (toFront A rd true ur m d (true :: D) 0 b).trans ?_
  simp only [ite_true, List.map_cons, List.cons_append, List.replicate_zero]
  stp; stp
  refine flipScan D false _ _ ?_
  refine Rq.of_l (l' := (((D.map Bool.not).map uP).reverse ++ [uP true] ++
    List.replicate d fuelP) ++ blank :: (List.replicate m fuelP ++ Sp ::
      cmdTape A rd true ur)) ?_ (by simp)
  refine noSpace _ _ _ _ ?_ ?_
  · rw [← List.map_reverse, List.append_assoc, List.singleton_append]
    exact safeRB_data (safeRB_ones (fun p hp => by rw [List.eq_of_mem_replicate hp])) _
  refine rbEnd m _ _ ?_
  rw [← zc_blank2 .PlRv b _ (List.replicate _ fuelP)]
  refine Rq.fin rfl ?_
  rw [map_const_rev]
  simp only [List.append_eq, List.length_append, List.length_reverse, List.length_map,
    List.length_cons, List.length_replicate, List.length_nil]
  rw [← List.cons_append, ← List.replicate_succ]
  congr 2; omega

end Sub
end BBB
