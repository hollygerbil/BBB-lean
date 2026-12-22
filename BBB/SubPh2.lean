import BBB.SubPh1

/-!
# Program order and the return to the next command

The command word is the reversed counter followed by a final zero. The tape holds
the counter in its original order with the extra zero at the right, immediately
before the separator. The flag of the current command is zero. All pairs to its
right, up to the separator, have flag one. On reaching the left boundary, the
head resets the flags before dispatching the final zero.
-/

namespace BBB
namespace Sub

/-- In the split `rd ++ op :: ur`, only the final zero is out of order.
These are the counter values to the left of `op`, nearest first. -/
def beforeOp (rd ur : List Bool) := if ur = [] then rd else ur.dropLast

/-- The marked suffix to the right of `op`, in tape order. -/
def afterOp (rd ur : List Bool) := if ur = [] then [] else rd.reverse ++ [false]

def cmdLeft (A : List Pr) (rd ur : List Bool) :=
  (beforeOp rd ur).map rP ++ Sp :: A.reverse

def cmdTape (A : List Pr) (rd : List Bool) (x : Bool) (ur : List Bool) :=
  ((afterOp rd ur).map uP).reverse ++ rP x :: cmdLeft A rd ur

/-- Dispatch the current command from its value cell. Only a nonempty suffix
is used in a guest run. -/
def CurC (A : List Pr) (rd ur : List Bool) (Rt : List Pr) (b : ℤ) : GCfg (Fin 55) :=
  match ur with
  | [] => zc .Mv b (cmdLeft A rd []) (Sp :: Rt) true
  | x :: xs => zc .Mv b (cmdLeft A rd xs)
      (rP x :: ((afterOp rd xs).map uP ++ Sp :: Rt)) true

def Nx (A : List Pr) (rd ur : List Bool) (Rt : List Pr) (b : ℤ) : GCfg (Fin 55) :=
  if ur = [] then CurC A [] rd Rt b else CurC A rd ur Rt b

theorem cmd_split {P rd ur : List Bool} {x : Bool}
    (h : rd ++ x :: ur = P.reverse ++ [false]) :
    P ++ [false] = (beforeOp rd ur).reverse ++ x :: afterOp rd ur := by
  rcases List.eq_nil_or_concat ur with rfl | ⟨u, y, rfl⟩
  · have h' := congrArg List.reverse h
    simpa [beforeOp, afterOp, eq_comm, and_comm] using h'
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
    have hy : y = false := by
      have hlast := congrArg List.getLast? h
      rw [glast, glast] at hlast
      exact Option.some.inj hlast
    subst y
    have h' := congrArg List.reverse (List.append_cancel_right h)
    simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse] at h'
    rw [← h', List.concat_eq_append]
    simp [beforeOp, afterOp]

/-- The initial sweep runs over zero flags. The trailing zero value forces
the state `WM` at the right separator. -/
theorem toSeparator {b : ℤ} :
    ∀ (w : List Bool) (M : Q) (l r : List Pr), (M = .WM ∨ M = .F2a1) →
    ∀ {c : GCfg (Fin 55)},
      Rq (zc .WM b (rP false :: ((w.map rP).reverse ++ l)) r false) c →
      Rq (zc M b l (w.map rP ++ rP false :: r) false) c
  | [], M, l, r, hM, c, k => by
    rcases hM with rfl | rfl <;> (stp; stp; exact k)
  | x :: xs, M, l, r, hM, c, k => by
    have ih := toSeparator xs (if x then .F2a1 else .WM) (rP x :: l) r
      (by cases x <;> simp) (c := c) (by simpa using k)
    simp only [List.map_cons, List.cons_append]
    rcases hM with rfl | rfl <;> cases x <;> (stp; stp; exact ih)

/-- Scan back through marked pairs and mark the previous command. The new
command is the unmarked pair on its left. -/
theorem seekNext (Y : Q) (hY : Y = .WM ∨ Y = .WL) (ys : List Bool) (x : Bool)
    (z : Pr) (l r : List Pr) (b : ℤ) :
    Rq (zc Y b (((ys.map uP).reverse) ++ rP x :: z :: l) (Sp :: r) false)
      (zc .B3f b l (z :: uP x :: (ys.map uP ++ Sp :: r)) false) := by
  refine kL (Xv := .B4v) (X := fun _ => .B4f) id (by decide)
    (fun _ => by decide) (by rcases hY with rfl|rfl <;> rfl)
    (by rcases hY with rfl|rfl <;> decide) (by fa) ?_
  stp; stp; stp
  exact Rq.fin rfl (by simp)

/-- Reset all flags, including the separator. At the first zero flag
after the separator, reverse direction and restore just the separator. -/
theorem wrapEnd (A : List Pr) (rd : List Bool) (Rt : List Pr) (b : ℤ)
    (h : ∃ v t, Rt = rP v :: t) :
    Rq (zc .B3f b A.reverse (Sp :: ((rd.reverse ++ [false]).map uP ++ Sp :: Rt)) false)
      (CurC A rd [false] Rt b) := by
  obtain ⟨v, t, rfl⟩ := h
  stp; stp
  refine kR (Xv := .WMv) (fun p => (false, p.2)) (by decide) (by decide) (by fa) ?_
  refine Rq.of_l (l' := rP false :: (rd.map rP ++ Sp :: A.reverse)) ?_
    (by simp [Function.comp_def])
  iterate 7 stp
  exact Rq.fin rfl rfl

/-- Starting from the unmarked program at the beginning of a cycle. -/
theorem startCycle (Y : Q) (hY : Y = .WM ∨ Y = .WL) (A : List Pr) (p : List Bool)
    (Rt : List Pr) (b : ℤ) (h : ∃ v t, Rt = rP v :: t) :
    Rq (zc Y b (rP false :: (p.map rP ++ Sp :: A.reverse)) (Sp :: Rt) false)
      (CurC A [] (p ++ [false]) Rt b) := by
  cases p with
  | nil =>
    exact (seekNext Y hY [] false Sp A.reverse Rt b).trans (wrapEnd A [] Rt b h)
  | cons x p =>
    refine (seekNext Y hY [] false (rP x) (p.map rP ++ Sp :: A.reverse) Rt b).trans ?_
    stp
    simp only [List.cons_append, CurC]
    exact Rq.fin (by simp [cmdLeft, beforeOp]) (by simp [afterOp])

/-- Decrement `0^j 1 w`, then interpret the entire result, high bit first. -/
theorem decF (A : List Pr) (j : ℕ) (w : List Bool) (Rt : List Pr) (b : ℤ)
    (h : ∃ v t, Rt = rP v :: t) :
    Rq (zc .Df b (Sp :: A.reverse)
      ((List.replicate j false ++ true :: w ++ [false]).map rP ++ Sp :: Rt) false)
      (CurC A [] ((List.replicate j true ++ false :: w).reverse ++ [false]) Rt b) := by
  refine Rq.of_r (r' := List.replicate j (rP false) ++
    (rP true :: (w.map rP ++ rP false :: Sp :: Rt))) ?_ (by simp)
  refine kR (Xv := .Dv2) (fun p => (p.1, true)) (by decide) (by decide) (by fa) ?_
  stp; stp
  refine toSeparator w .WM _ _ (.inl rfl) ?_
  exact Rq.of_l (startCycle .WM (.inl rfl) A
    (List.replicate j true ++ false :: w).reverse Rt b h) (by simp)

/-- The same return walk serves all three successful queue operations. -/
theorem nextCommand (A : List Pr) (rd : List Bool) (x : Bool) (ur : List Bool)
    (hp : (rd ++ x :: ur).getLast? = some false)
    (Rt : List Pr) (b : ℤ) (h : ∃ v t, Rt = rP v :: t) :
    Rq (zc .WL b (cmdTape A rd x ur) (Sp :: Rt) false)
      (Nx A (rd ++ [x]) ur Rt b) := by
  cases ur with
  | nil =>
    have hx : x = false := by simpa using hp
    subst x
    exact startCycle .WL (.inr rfl) A rd Rt b h
  | cons y ur =>
    simp only [Nx, List.cons_ne_nil, ↓reduceIte]
    cases ur with
    | nil =>
      have hy : y = false := by simpa using hp
      subst y
      refine (seekNext .WL (.inr rfl) (rd.reverse ++ [false]) x Sp A.reverse Rt b).trans ?_
      simpa using wrapEnd A (rd ++ [x]) Rt b h
    | cons z zs =>
      refine (seekNext .WL (.inr rfl) (rd.reverse ++ [false]) x (rP y)
        (cmdLeft A (rd ++ [x]) (z :: zs)) Rt b).trans ?_
      stp
      unfold CurC
      exact Rq.fin rfl (by simp [afterOp])

/-! ## Reset walks -/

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
    (hY : δr Y z.1 = some (w, false, .RbV)) (hYq : Y ≠ .Ff1) (hx : SafeRB rys)
    {c : GCfg (Fin 55)}
    (k : Rq (zc .RbV b l (q :: (rys.map (fun _ => fuelP)).reverse ++ (w, z.2) :: r) true) c) :
    Rq (zc Y b (rys ++ q :: l) (z :: r) false) c := by
  induction hx generalizing Y z w r with
  | nil => exact cFL hY hYq (by simpa using k)
  | one x _ ih =>
    refine cFL hY hYq ?_
    cases x
    · stp; stp; stp
      exact ih (Y := .Kq) (z := Sp) (w := false) ((w, z.2) :: r)
        (by rfl) (by decide) (by simpa using k)
    · stp
      exact ih (Y := .Kq) (z := Sp) (w := false) ((w, z.2) :: r)
        (by rfl) (by decide) (by simpa using k)
  | zero _ ih =>
    refine cFL hY hYq ?_
    stp; stp; stp
    exact ih (Y := .Kq) (z := Sp) (w := false) ((w, z.2) :: r)
      (by rfl) (by decide) (by simpa using k)


end Sub
end BBB
