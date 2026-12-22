import BBB.SubPh1

/-!
# The reversed command word of the 45-state machine

A command has flag one until it is executed. All the pairs between
the current command and the live queue have flag zero. A full wrap
restores their flags, then clears the flags of the spent pairs and
the zero separator on its way back. On the initial pass the same
leftward walk skips the high ones and the first zero of the program.
-/

namespace BBB.Sub

/-- Tape to the left of the queue separator, nearest pair first. -/
def cmdTape (A : List Pr) (rd : List Bool) (x : Bool) (ur : List Bool) :=
  rd.map rP ++ uP x :: (ur.map uP ++ fuelP :: A)

/-- At the value of the next command. The empty suffix denotes the
left delimiter, whose zero flag directs the machine to wrap. -/
def CurC (A : List Pr) (rd ur : List Bool) (Rt : List Pr) (b : ℤ) : GCfg (Fin 45) :=
  match ur with
  | [] => zc .BH b A (fuelP :: ((rd.map rP).reverse ++ Rt)) true
  | x :: xs => zc .BH b (xs.map uP ++ fuelP :: A)
      (uP x :: ((rd.map rP).reverse ++ Rt)) true

def Nx (A : List Pr) (rd ur : List Bool) (Rt : List Pr) (b : ℤ) : GCfg (Fin 45) :=
  if ur = [] then CurC A [] rd Rt b else CurC A rd ur Rt b

/-- The program now holds the complement of the decremented counter.
U will restore the separator and turn left. -/
def Tstart (A : List Pr) (P : List Bool) (R : List Pr) (b : ℤ) : GCfg (Fin 45) :=
  zc .U b (P.reverse.map uP ++ fuelP :: A) (uP false :: R) false

/-- The low zeros and the first one are retained. Complementing the
remaining high bits gives the complement of the predecessor. -/
theorem decF (A : List Pr) (j : ℕ) (w : List Bool) (x : Bool) (R : List Pr) (b : ℤ) :
    Rq (zc .O b (fuelP :: A)
      ((List.replicate j false ++ true :: w).map uP ++ blank :: uP x :: R) false)
      (Tstart A (List.replicate j false ++ true :: w.map Bool.not) (uP x :: R) b) := by
  refine Rq.of_r (r' := List.replicate j (uP false) ++ Sp :: (w.map uP ++ blank :: uP x :: R))
    ?_ (by simp)
  refine kR (Xv := .P) id (by decide) (by decide) (by fa) ?_
  stp; stp
  refine kR (Xv := .AX) (fun p => uP (!p.2)) (by decide) (by decide) (by fa) ?_
  iterate 4 stp
  unfold Tstart
  exact Rq.fin (by simp [Function.comp_def]) rfl

/-- A leftward run of T reads ones up to and including the next zero. -/
private theorem rewind {Y : Q} {z : Pr} {w : Bool}
    (hY : δr Y z.1 = some (w, false, .T))
    (hq : Y ≠ .y) (j : ℕ) (q : Pr) (l r : List Pr) (b : ℤ) :
    Rq (zc Y b (List.replicate j Sp ++ uP false :: q :: l) (z :: r) false)
      (zc .BH b l (q :: blank :: (List.replicate j fuelP ++ (w, z.2) :: r)) true) := by
  refine kL (Xv := .T) (X := fun _ => .U) (fun _ => fuelP) (by decide)
    (fun _ => by decide) hY hq (by fa) ?_
  stp; stp
  exact Rq.fin rfl (by simp [blank])

/-- The first live flag stops the rightward sweep. The spent pairs
and the zero separator are restored before dispatch resumes. -/
theorem wrapEnd (A : List Pr) (rd : List Bool) (d : ℕ) (x : Bool)
    (r : List Pr) (b : ℤ) (hn : rd ≠ []) :
    Rq (CurC A rd [] (blank :: (List.replicate d fuelP ++ uP x :: r)) b)
      (CurC A [] rd (blank :: (List.replicate d fuelP ++ uP x :: r)) b) := by
  obtain ⟨y, rd, rfl⟩ := List.exists_cons_of_ne_nil hn
  unfold CurC
  stp; stp; stp
  refine Rq.of_r (r' := ((List.map rP (y :: rd)).reverse ++ blank ::
    List.replicate d fuelP) ++ uP x :: r) ?_ (by simp)
  refine kR (Xv := .BP) (fun p => (true, p.2)) (by decide) (by decide) (by cases y <;> fa) ?_
  refine Rq.of_l (l' := List.replicate d Sp ++ uP false :: uP y ::
    (rd.map uP ++ fuelP :: A)) ?_ (by simp [Function.comp_def, blank])
  exact rewind (w := true) (by rfl) (by decide) d _ _ _ b

theorem normalizeCur (A : List Pr) (rd ur : List Bool) (d : ℕ) (x : Bool)
    (r : List Pr) (b : ℤ) (hn : rd ≠ []) :
    Rq (CurC A rd ur (blank :: (List.replicate d fuelP ++ uP x :: r)) b)
      (Nx A rd ur (blank :: (List.replicate d fuelP ++ uP x :: r)) b) := by
  cases ur with
  | nil => exact wrapEnd A rd d x r b hn
  | cons _ _ => exact Rq.refl _

/-- The initial walk rotates the physical command word past its first zero. -/
theorem startCycle (A : List Pr) (P : List Bool) (j : ℕ) (ur : List Bool)
    (x : Bool) (r : List Pr) (b : ℤ)
    (hp : P.reverse = List.replicate j true ++ false :: ur) :
    Rq (Tstart A P (uP x :: r) b)
      (Nx A (List.replicate j true ++ [false]) ur (blank :: uP x :: r) b) := by
  refine Rq.trans ?_ (normalizeCur A _ ur 0 x r b (by simp))
  unfold Tstart
  rw [hp, List.map_append, List.map_replicate, List.map_cons, List.append_assoc,
    List.cons_append]
  cases ur with
  | nil =>
    refine (rewind (Y := .U) (z := uP false) (w := false)
      (by rfl) (by decide) j fuelP A _ b).trans ?_
    exact Rq.fin rfl (by simp [blank])
  | cons v ur =>
    refine (rewind (Y := .U) (z := uP false) (w := false)
      (by rfl) (by decide) j (uP v) _ _ b).trans ?_
    exact Rq.fin rfl (by simp [blank])

/-- With no zero in the physical word, the walk meets the delimiter
instead. State NN restores the first flag and starts a single delete.
This leaves the first command unmarked for the placement sweep. -/
theorem startAll (A : List Pr) (n : ℕ) (x : Bool) (f : ℕ) (b : ℤ) :
    Rq (Tstart A (List.replicate (n+1) true) (uP x :: List.replicate f fuelP) b)
      (zc .D b (fuelP :: blank :: cmdTape A (List.replicate n true) true [])
        (Dtail f) true) := by
  unfold Tstart
  rw [List.reverse_replicate, List.map_replicate]
  refine kL (Xv := .T) (X := fun _ => .U) (fun _ => fuelP) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  rw [List.map_replicate, List.reverse_replicate, List.replicate_succ, List.cons_append]
  iterate 5 stp
  refine Rq.of_r (r' := (List.replicate n fuelP ++ [blank]) ++
    uP x :: List.replicate f fuelP) ?_ (by simp [blank])
  refine kR (Xv := .AN) id (by decide) (by decide) (by fa) ?_
  stp; stp
  cases f <;> simp only [List.replicate_zero, List.replicate_succ, zc_blank] <;> stp
  all_goals exact Rq.fin (by simp [cmdTape]) rfl

/-- The return walk clears exactly the flag of the executed command. -/
theorem nextCommand (A : List Pr) (rd : List Bool) (op : Bool) (ur : List Bool)
    (d : ℕ) (x : Bool) (r : List Pr) (b : ℤ) :
    Rq (zc .BK b (ur.map uP ++ fuelP :: A)
      (uP op :: ((rd.map rP).reverse ++ blank :: (List.replicate d fuelP ++ uP x :: r))) false)
      (Nx A (rd ++ [op]) ur (blank :: (List.replicate d fuelP ++ uP x :: r)) b) := by
  refine Rq.trans ?_ (normalizeCur A _ ur d x r b (by simp))
  cases ur <;> simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] <;> stp
  all_goals exact Rq.fin rfl (by simp)



/-- Cleanup walks over all pairs except the stop marker 00. -/
inductive SafeRB : List Pr → Prop
  | nil : SafeRB []
  | one (x : Bool) {ys : List Pr} : SafeRB ys → SafeRB ((x, true) :: ys)
  | zero {ys : List Pr} : SafeRB ys → SafeRB ((true, false) :: ys)

theorem safeRB_ones {ys : List Pr} (h : ∀ y ∈ ys, y.2 = true) : SafeRB ys := by
  induction ys with
  | nil => exact .nil
  | cons p ys ih =>
    obtain ⟨x, y⟩ := p
    have : y = true := h (x, y) (by simp)
    subst y
    exact .one x (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem safeRB_data {ys : List Pr} (h : SafeRB ys) :
    ∀ D : List Bool, SafeRB (D.map uP ++ uP true :: ys)
  | [] => .one _ h
  | true :: D => .one _ (safeRB_data h D)
  | false :: D => .zero (safeRB_data h D)

/-- Both rollback and cleanup turn the scanned pairs into fuel. -/
theorem kRB {b : ℤ} (rys : List Pr) {Y : Q} {z : Pr} {w : Bool} (q : Pr) (l r : List Pr)
    (hY : δr Y z.1 = some (w, false, .BQ)) (hYq : Y ≠ .y) (hx : SafeRB rys)
    {c : GCfg (Fin 45)}
    (k : Rq (zc .BQ b l (q :: (rys.map (fun _ => fuelP)).reverse ++ (w, z.2) :: r) true) c) :
    Rq (zc Y b (rys ++ q :: l) (z :: r) false) c := by
  induction hx generalizing Y z w r with
  | nil => exact cFL hY hYq (by simpa using k)
  | one x _ ih =>
    refine cFL hY hYq ?_
    stp
    exact ih (Y := .C) (z := (x, true)) (w := false) ((w, z.2) :: r)
      (by cases x <;> rfl) (by decide) (by simpa using k)
  | zero _ ih =>
    refine cFL hY hYq ?_
    stp
    exact ih (Y := .BS) (z := Sp) (w := false) ((w, z.2) :: r)
      (by rfl) (by decide) (by simpa using k)

end BBB.Sub
