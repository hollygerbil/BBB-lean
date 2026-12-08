import BBB.SubPh2

/-!
# sub100: microsteps of the guest run

Designed by Claude (Anthropic) under Alon Yuval's direction.

`Rr com d D m` = committed bits, `RS`, `d` dead pairs, data `D`, `m` fuel pairs.
One BCT command from the cursor: delete (continue / halt), `1x` with front `0` (skip),
`1x` with front `1` (append / exhausted: rollback).
-/

namespace BBB
namespace Sub

def Rr (com : List Bool) (d : ℕ) (D : List Bool) (m : ℕ) : List Pr :=
  com.map rP ++ rP false :: (List.replicate d fuelP ++ D.map uP ++ List.replicate m fuelP)

/-- Next cursor: wrap if the program is finished. -/
def Nx (A0 : List Pr) (j : ℕ) (rd ur : List Bool) (Rt : List Pr) (b : ℤ) : GCfg (Fin 84) :=
  if ur = [] then CurC A0 j [] rd Rt b else CurC A0 j rd ur Rt b

theorem concat_of_ne {rd : List Bool} (h : rd ≠ []) : ∃ r0 c0, rd = r0 ++ [c0] := by
  rcases List.eq_nil_or_concat rd with h' | ⟨L, b, h'⟩
  · exact absurd h' h
  · exact ⟨L, b, by simpa using h'⟩

theorem backB {Y : Q} {z : Pr} {w : Bool} (hY : δr Y z.1 = some (w, false, .B1v))
    (hYq : Y ≠ .Ff1) (A0 : List Pr) (j : ℕ) (rd ur : List Bool)
    (hp : (rd ++ ur).getLast? = some false) (hrd : rd ≠ [])
    (Y' R Rt : List Pr) (hY' : ∀ y ∈ Y', y.1 = false) (hRt : Rt = Y' ++ (w, z.2) :: R) (b : ℤ) :
    Rq (zc Y b (Y'.reverse ++ Sp :: ((ur.map uP).reverse ++ (rd.map rP).reverse ++
        (Lft A0 j).reverse)) (z :: R) false)
      (Nx A0 j rd ur Rt b) := by
  subst hRt
  unfold Nx
  obtain ⟨r0, c0, rfl⟩ := concat_of_ne hrd
  by_cases hu : ur = []
  · subst hu
    simp only [if_true]
    have : c0 = false := by simpa using hp
    subst this
    exact Rq.of_l (backW hY hYq A0 j r0 Y' R hY' b) (by simp)
  · obtain ⟨u, last, rfl⟩ := concat_of_ne hu
    have : last = false := by
      rw [show r0 ++ [c0] ++ (u ++ [last]) = (r0 ++ [c0] ++ u) ++ [last] by simp, glast] at hp
      simpa using hp
    subst this
    rw [if_neg hu]
    exact Rq.of_l (backC hY hYq A0 j r0 c0 u Y' R hY' b) (by simp)

/-- The `f = 0` block before the data, split off its last pair. -/
theorem y0_split (com : List Bool) (d : ℕ) :
    ∃ Y0' q2, com.map rP ++ rP false :: List.replicate d fuelP = Y0' ++ [(false, q2)] ∧
      ∀ y ∈ Y0', y.1 = false := by
  rcases d with _ | d
  · exact ⟨com.map rP, false, by simp, by fa⟩
  · exact ⟨com.map rP ++ rP false :: List.replicate d fuelP, true,
      by simp [List.replicate_succ'], by fa⟩

theorem map_f0 {Y : List Pr} (h : ∀ y ∈ Y, y.1 = false) : Y.map (fun y => (false, y.2)) = Y := by
  conv_rhs => rw [← List.map_id Y]
  apply List.map_congr_left
  intro y hy; rw [← h y hy]; rfl

theorem map_const_rev (L : List Pr) (a : Pr) :
    (L.map (fun _ => a)).reverse = List.replicate L.length a := by
  simp [List.map_const']

/-- Delete, data stays nonempty. -/
theorem mDel (A0 : List Pr) (j : ℕ) (rd ur : List Bool)
    (hp : (rd ++ false :: ur).getLast? = some false)
    (com : List Bool) (d : ℕ) (x y : Bool) (D : List Bool) (m : ℕ) (b : ℤ) :
    Rq (CurC A0 j rd (false :: ur) (Rr com d (x :: y :: D) m) b)
      (Nx A0 j (rd ++ [false]) ur (Rr com (d + 1) (y :: D) m) b) := by
  unfold CurC Rr
  stp; stp
  refine Rq.of_r (r' := (ur.map uP ++ [Sp]) ++ ((com.map rP ++ rP false :: List.replicate d fuelP) ++
    (uP x :: uP y :: (D.map uP ++ List.replicate m fuelP)))) ?_ (by simp)
  refine kR' id (by fa) (by decide) (by decide) ?_
  refine cross' (by rfl) (fun c => by cases c <;> rfl) (by rfl) (by decide) (by decide)
    (by decide) (by simp) (by fa) ?_
  stp; stp
  refine Rq.of_l (l' := ((com.map rP ++ rP false :: List.replicate d fuelP) ++ [fuelP]).reverse ++
    Sp :: ((ur.map uP).reverse ++ ((rd ++ [false]).map rP).reverse ++ (Lft A0 j).reverse)) ?_
    (by simp [Function.comp_def, rep_cons])
  exact backB (by rfl) (by decide) A0 j (rd ++ [false]) ur (by simpa using hp) (by simp) _ _ _
    (by fa) (by simp [List.replicate_succ']) b

/-- Delete the last data bit: the guest halts; next code start. -/
theorem mHalt (A0 : List Pr) (j : ℕ) (rd ur : List Bool)
    (com : List Bool) (d : ℕ) (x : Bool) (m : ℕ) (b : ℤ) :
    Rq (CurC A0 j rd (false :: ur) (Rr com d [x] m) b)
      (zc .PlRv b (((com.map rP ++ rP false :: List.replicate (d + 1) fuelP).reverse ++
        Sp :: ((ur.map uP).reverse ++ ((rd ++ [false]).map rP).reverse ++ (Lft A0 j).reverse)))
        (List.replicate m fuelP) true) := by
  unfold CurC Rr
  stp; stp
  refine Rq.of_r (r' := (ur.map uP ++ [Sp]) ++ ((com.map rP ++ rP false :: List.replicate d fuelP) ++
    (uP x :: List.replicate m fuelP))) ?_ (by simp)
  refine kR' id (by fa) (by decide) (by decide) ?_
  refine cross' (by rfl) (fun c => by cases c <;> rfl) (by rfl) (by decide) (by decide)
    (by decide) (by simp) (by fa) ?_
  stp; stp
  rcases m with _ | m
  · simp only [List.replicate_zero]
    rw [zc_blank]; stp; rw [zc_blank]
    exact Rq.fin (by simp [List.replicate_succ', Function.comp_def, rep_cons]) rfl
  · simp only [List.replicate_succ]
    stp
    exact Rq.fin (by simp [List.replicate_succ', Function.comp_def, rep_cons]) rfl

/-- `1x` with front `0`: nothing appended. -/
theorem mSkip (A0 : List Pr) (j : ℕ) (rd ur : List Bool) (c : Bool)
    (hp : (rd ++ true :: c :: ur).getLast? = some false)
    (com : List Bool) (d : ℕ) (D : List Bool) (m : ℕ) (b : ℤ) :
    Rq (CurC A0 j rd (true :: c :: ur) (Rr com d (false :: D) m) b)
      (Nx A0 j (rd ++ [true, c]) ur (Rr com d (false :: D) m) b) := by
  unfold CurC Rr
  stp; stp; stp
  refine Rq.of_r (r' := (rP c) :: ((ur.map uP ++ [Sp]) ++ ((com.map rP ++ rP false ::
    List.replicate d fuelP) ++ (uP false :: (D.map uP ++ List.replicate m fuelP))))) ?_ (by simp)
  cases c <;>
  · stp
    refine kR' id (by fa) (by decide) (by decide) ?_
    refine cross' (by rfl) (fun c => by cases c <;> rfl) (by rfl) (by decide) (by decide)
      (by decide) (by simp) (by fa) ?_
    stp; stp
    refine Rq.of_l (l' := (com.map rP ++ rP false :: List.replicate d fuelP).reverse ++
      Sp :: ((ur.map uP).reverse ++ ((rd ++ [true, _]).map rP).reverse ++ (Lft A0 j).reverse)) ?_
      (by simp [Function.comp_def, rep_cons] <;> rfl)
    exact backB (by rfl) (by decide) A0 j _ ur (by simpa using hp) (by simp) _ _ _
      (by fa) (by simp) b

/-- `1x` with front `1` and a free pair: append `x`. -/
theorem mApp (A0 : List Pr) (j : ℕ) (rd ur : List Bool) (c : Bool)
    (hp : (rd ++ true :: c :: ur).getLast? = some false)
    (com : List Bool) (d : ℕ) (D : List Bool) (m : ℕ) (b : ℤ) :
    Rq (CurC A0 j rd (true :: c :: ur) (Rr com d (true :: D) (m + 1)) b)
      (Nx A0 j (rd ++ [true, c]) ur (Rr com d (true :: (D ++ [c])) m) b) := by
  obtain ⟨Y0', q2, hY0, hY0'⟩ := y0_split com d
  have hT : ∀ T, com.map rP ++ (false, false) :: (List.replicate d (false, true) ++ T) =
      Y0' ++ (false, q2) :: T := by
    intro T; simpa using congrArg (· ++ T) hY0
  unfold CurC Rr
  stp; stp; stp
  refine Rq.of_r (r' := (rP c) :: ((ur.map uP ++ [Sp]) ++ ((Y0' ++ [(false, q2)]) ++
    (uP true :: (D.map uP ++ (fuelP :: List.replicate m fuelP)))))) ?_
    (by rw [← hY0]; simp [List.replicate_succ])
  cases c <;>
  · stp
    refine kR' id (by fa) (by decide) (by decide) ?_
    refine cross' (by rfl) (fun c => by cases c <;> rfl) (by rfl) (by decide) (by decide)
      (by decide) (by simp) (fa_app hY0' (by fa)) ?_
    stp; stp
    refine kR' id (by fa) (by decide) (by decide) ?_
    stp; stp
    refine Rq.of_l (l' := (D.map uP).reverse.reverse.reverse ++ [uP true] ++ (false, q2) ::
      (Y0'.reverse ++ Sp :: ((ur.map uP).reverse ++ ((rd ++ [true, _]).map rP).reverse ++
        (Lft A0 j).reverse))) ?_ (by simp [Function.comp_def, rep_cons, map_f0 hY0'] <;> rfl)
    refine kL (Xv := .B2v) (X := fun _ => .B2f) id (by decide) (fun _ => by decide) (by rfl)
      (by decide) (by fa) ?_
    stp
    refine backB (by rfl) (by decide) A0 j _ ur (by simpa using hp) (by simp) _ _ _
      hY0' ?_ b
    simp only [List.append_assoc]
    rw [hT]; simp

/-- `1x` with front `1` and no free pair: rollback, next code start (rollback flag). -/
theorem mExh (A0 : List Pr) (j : ℕ) (rd ur : List Bool) (c : Bool)
    (com : List Bool) (d : ℕ) (D : List Bool) (b : ℤ) :
    Rq (CurC A0 j rd (true :: c :: ur) (Rr com d (true :: D) 0) b)
      (zc .PlRv b ((com.map rP).reverse ++ Sp :: ((ur.map uP).reverse ++
        ((rd ++ [true, c]).map rP).reverse ++ (Lft A0 j).reverse))
        (List.replicate (d + 2 + D.length) fuelP) true) := by
  unfold CurC Rr
  stp; stp; stp
  refine Rq.of_r (r' := (rP c) :: ((ur.map uP ++ [Sp]) ++ ((com.map rP ++ rP false ::
    List.replicate d fuelP) ++ (uP true :: (D.map uP ++ []))))) ?_ (by simp)
  cases c <;>
  · stp
    refine kR' id (by fa) (by decide) (by decide) ?_
    refine cross' (by rfl) (fun c => by cases c <;> rfl) (by rfl) (by decide) (by decide)
      (by decide) (by simp) (by fa) ?_
    stp; stp
    refine kR' id (by fa) (by decide) (by decide) ?_
    rw [zc_blank]; stp; stp
    refine Rq.of_l (l' := ((D.map uP).reverse ++ [uP true] ++ List.replicate d fuelP) ++
      rP false :: ((com.map rP).reverse ++ Sp :: ((ur.map uP).reverse ++
        ((rd ++ [true, _]).map rP).reverse ++ (Lft A0 j).reverse))) ?_ (by simp [Function.comp_def, rep_cons] <;> rfl)
    refine kL (Xv := .RbV) (X := fun x => cond x.2 .RbF1 .RbF0) (fun _ => fuelP) (by decide)
      (fun x => by cases x.2 <;> decide) (by rfl) (by decide) (by fa) ?_
    stp; stp
    rw [← zc_blank2 .PlRv b _ (List.replicate _ fuelP)]
    refine Rq.fin rfl ?_
    rw [map_const_rev]
    simp only [blank, List.append_eq, List.length_append, List.length_reverse, List.length_map,
      List.length_cons, List.length_replicate, List.length_nil]
    rw [← List.cons_append, ← List.replicate_succ]
    congr 2; omega

end Sub
end BBB
