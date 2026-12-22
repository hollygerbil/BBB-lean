import BBB.SubPh3

/-!
# sub100: query end (merge, rename, quiet end) and the failure walk

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 68-state construction by Codex (OpenAI).

All start from the decrement configuration after the placement (`place`), with `P` all zeros
(the countdown of `P` is over). `qeM`: `C` decremented, `P := merged`. `qeR`: first underflow,
rename. `qeQ`: second underflow, quiet round end. `failW`: the F-walk after a failed placement
(visits the beep state), back to a round start.
-/

namespace BBB
namespace Sub

open V2

theorem dec_inv : ∀ {l l' w : List Bool}, dec l = some (l', w) →
    ∃ j, l = List.replicate j false ++ true :: w ∧ l' = List.replicate j true ++ false :: w
  | [], _, _, h => by simp [dec] at h
  | true :: t, l', w, h => by
    simp [dec] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨0, rfl, rfl⟩
  | false :: t, l', w, h => by
    simp only [dec] at h
    rcases hd : dec t with _ | ⟨q1, q2⟩
    · simp [hd] at h
    · simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨j, h1, h2⟩ := dec_inv hd
      exact ⟨j + 1, by simp [h1, List.replicate_succ], by simp [h2, List.replicate_succ]⟩

theorem dec_none_rep : ∀ {l : List Bool}, dec l = none → l = List.replicate l.length false
  | [], _ => rfl
  | true :: t, h => by simp [dec] at h
  | false :: t, h => by
    simp only [dec, Option.map_eq_none_iff] at h
    simp [List.replicate_succ, ← dec_none_rep h]

theorem eq_rep {L : List Pr} {n : ℕ} (h1 : L.length = n) (h2 : ∀ y ∈ L, y = fuelP) :
    L = List.replicate n fuelP := List.eq_replicate_iff.2 ⟨h1, h2⟩

/-- `P` empty, `C` decremented without underflow: `P := merged`, next code start. -/
theorem qeM (W : Pr) (C : List Bool) (n : ℕ) (Ct : List Bool) (i : ℕ)
    (hC : C.reverse = List.replicate i false ++ true :: Ct) (com : List Bool) (F : ℕ) (b : ℤ) :
    Rq (zc .Df b (Sp :: (C.map uP).reverse ++ [W])
        ((List.replicate n false ++ [false]).map rP ++ Sp :: com.map rP ++ rP false :: Sp ::
          List.replicate F fuelP) false)
      (zc .PlRv b (Sp :: rP false :: ((List.replicate n true ++ [true, true] ++ com).map rP).reverse
        ++ Sp :: ((List.replicate i true ++ false :: Ct).map uP) ++ [W])
        (List.replicate F fuelP) true) := by
  have hCm : (C.map uP).reverse = List.replicate i (uP false) ++ uP true :: (Ct.map uP) := by
    rw [← List.map_reverse, hC]; simp
  rw [hCm]
  refine Rq.of_r (r' := List.replicate (n + 1) (rP false) ++ (Sp :: (com.map rP ++ rP false :: Sp ::
    List.replicate F fuelP))) ?_ (by simp [List.replicate_succ'])
  refine kR' (fun x => (x.1, true)) (by fa) (by decide) (by decide) ?_
  refine Rq.of_l (l' := List.replicate (n + 1) (rP true) ++ Sp :: (List.replicate i (uP false) ++
    uP true :: (Ct.map uP) ++ [W])) ?_ (by simp)
  refine kL (Xv := .Q1v) (X := fun _ => .Q1f) id (by decide) (fun _ => by decide) (by rfl)
    (by decide) (by fa) ?_
  stp
  refine Rq.of_l (l' := List.replicate i (uP false) ++ uP true :: (Ct.map uP ++ [W])) ?_ (by simp)
  refine kC _ _ _ _ (by rfl) (by decide) (fun x hx => List.eq_of_mem_replicate hx) ?_
  stp; stp; stp
  -- After Xf clears the stop bit, the Bk states scan across the ones
  -- remaining in C, the boundary, and finally the read pairs.
  refine Rq.of_r (r' := Sp :: (List.replicate i Sp ++ (((List.replicate (n + 1) (rP true) ++
    rP true :: com.map rP) ++ [rP false]) ++ (Sp :: List.replicate F fuelP)))) ?_
    (by simp [rep_cons])
  stp; stp
  refine kR' id (by fa) (by decide) (by decide) ?_
  refine crossB _ .Bk1f _ _ (.inl rfl) (by fa) ?_
  stp; stp
  rcases F with _ | F
  · simp only [List.replicate_zero]
    rw [zc_blank]; stp; rw [zc_blank]
    exact Rq.fin (by simp [Function.comp_def, List.replicate_succ', rep_cons]) rfl
  · simp only [List.replicate_succ]
    stp
    exact Rq.fin (by simp [Function.comp_def, rep_cons]) rfl

/-- `Dn` on the first fuel pair (or on the END): the next code start. -/
theorem dnF (l : List Pr) (F : ℕ) (b : ℤ) :
    Rq (zc .Dn b l (List.replicate F fuelP) false) (zc .PlRv b l (List.replicate F fuelP) true) := by
  rcases F with _ | F
  · simp only [List.replicate_zero, zc_blank]
    stp; exact Rq.refl _
  · simp only [List.replicate_succ]
    stp; exact Rq.refl _

theorem rep_x (x : Pr) (a b : ℕ) (L : List Pr) :
    x :: (List.replicate a x ++ (List.replicate b x ++ L)) = List.replicate (a + b + 1) x ++ L := by
  rw [← List.append_assoc, List.replicate_append_replicate, ← List.cons_append,
    ← List.replicate_succ, show a + b + 1 = (a + b).succ from rfl]

/-- `P` empty, `C` underflows, rename not yet done: rename, next code start. -/
theorem qeR (c n : ℕ) (com : List Bool) (F : ℕ) (b : ℤ) :
    Rq (zc .Df b (Sp :: List.replicate c (uP false) ++ [(false, false)])
        ((List.replicate n false ++ [false]).map rP ++ Sp :: rP false :: com.map rP ++ rP false :: Sp ::
          List.replicate F fuelP) false)
      (zc .PlRv (b - 2) (Sp :: rP false :: (com.map rP).reverse
        ++ Sp :: List.replicate (c + n + 4) Sp ++ [rP true]) (List.replicate F fuelP) true) := by
  refine Rq.of_r (r' := List.replicate (n + 1) (rP false) ++ (Sp :: rP false :: (com.map rP ++ rP false :: Sp ::
    List.replicate F fuelP))) ?_ (by simp [List.replicate_succ'])
  refine kR' (fun x => (x.1, true)) (by fa) (by decide) (by decide) ?_
  refine Rq.of_l (l' := List.replicate (n + 1) (rP true) ++ Sp :: (List.replicate c (uP false) ++
    [(false, false)])) ?_ (by simp)
  refine kL (Xv := .Q1v) (X := fun _ => .Q1f) id (by decide) (fun _ => by decide) (by rfl)
    (by decide) (by fa) ?_
  stp
  refine Rq.of_l (l' := List.replicate c (uP false) ++ [(false, false)]) ?_ (by simp)
  refine kC _ _ _ _ (by rfl) (by decide) (fun x hx => List.eq_of_mem_replicate hx) ?_
  -- Put the new flag in a fresh pair to the left.
  stp; rw [zc_rebase]; stp; stp; stp; stp
  -- The old flag, C, boundary and program, then the first committed separator,
  -- all become 11. The separator itself serves as the new boundary.
  refine Rq.of_r (r' := List.replicate (c + 1) Sp ++ (List.replicate (n + 2) (rP true) ++
    (rP false :: ((com.map rP ++ [rP false]) ++ (Sp :: List.replicate F fuelP))))) ?_
    (by simp [List.replicate_succ' (n := c), List.replicate_succ' (n := n + 1)])
  refine kR' id (by fa) (by decide) (by decide) ?_
  refine kR' (fun _ => Sp) (by fa) (by decide) (by decide) ?_
  stp; stp
  refine crossB _ .Bk2f _ _ (.inr rfl) (by fa) ?_
  stp; stp
  refine Rq.of_l (by exact dnF _ F (b - 2)) ?_
  simp [Function.comp_def]
  rw [← List.append_assoc, List.replicate_append_replicate,
    show n + 2 + (c + 1) = c + n + 3 by omega,
    List.replicate_succ' (n := c + n + 3), List.append_assoc]
  rfl

theorem rep_snoc (a : Pr) (c : ℕ) : List.replicate c a ++ [a] = a :: List.replicate c a := by
  rw [← List.replicate_succ', List.replicate_succ]

/-- A `00` pair with a blank to its left ends cleanup. The writer starts on
that blank pair. If the old flag was `01`, it first becomes fuel. -/
theorem freshK (x : Bool) (r : List Pr) (b : ℤ) (n : ℕ) (h : r = List.replicate n fuelP) :
    Rq (zc .RbV b [] ((false, x) :: r) true)
      (K (n + 1 + (if x then 1 else 0)) (b - 2 - (if x then 2 else 0))) := by
  subst r
  unfold K
  cases x
  · rw [zc_rebase]
    stp; stp
    simp only [Bool.false_eq_true, ite_false, sub_zero, Nat.add_zero, List.replicate_succ]
    exact Rq.refl _
  · rw [zc_rebase]
    iterate 4 stp
    rw [zc_rebase]
    stp; stp
    simp only [ite_true, List.replicate_succ]
    exact Rq.refl _

/-- `P` empty, `C` underflows, rename done: quiet round end. -/
theorem qeQ (c n : ℕ) (com : List Bool) (F : ℕ) (b : ℤ) :
    Rq (zc .Df b (Sp :: List.replicate c (uP false) ++ [(false, true)])
        ((List.replicate n false ++ [false]).map rP ++ Sp :: com.map rP ++ rP false :: Sp ::
          List.replicate F fuelP) false)
      (K (c + n + com.length + F + 7) (b - 4)) := by
  refine Rq.of_r (r' := List.replicate (n + 1) (rP false) ++ (Sp :: (com.map rP ++ rP false :: Sp ::
    List.replicate F fuelP))) ?_ (by simp [List.replicate_succ'])
  refine kR' (fun x => (x.1, true)) (by fa) (by decide) (by decide) ?_
  refine Rq.of_l (l' := List.replicate (n + 1) (rP true) ++ Sp :: (List.replicate c (uP false) ++
    [(false, true)])) ?_ (by simp)
  refine kL (Xv := .Q1v) (X := fun _ => .Q1f) id (by decide) (fun _ => by decide) (by rfl)
    (by decide) (by fa) ?_
  stp
  refine Rq.of_l (l' := List.replicate c (uP false) ++ [(false, true)]) ?_ (by simp)
  refine kC _ _ _ _ (by rfl) (by decide) (fun x hx => List.eq_of_mem_replicate hx) ?_
  -- `Cf0` on the empty `C` bounces (`kBn`) over the `c + 1` pairs `11`, ending `11..11 10`
  stp
  refine Rq.of_r (r' := (false, true) :: (List.replicate (c + 1) Sp ++ (false, true) ::
    (List.replicate n (rP true) ++ rP true :: com.map rP ++ [rP false] ++
      (Sp :: List.replicate F fuelP)))) ?_ (by simp [List.replicate_succ'])
  refine kBn (c + 1) true [] _ ?_
  refine Rq.of_r (r' := (List.replicate (n + 1) (rP true) ++ rP true :: com.map rP ++ [rP false]) ++
    (Sp :: List.replicate F fuelP)) ?_ (by simp [List.replicate_succ])
  -- v19: `K2v` writes 1 (so the new `Z.v` = 1 for `Fv3`); the F-walk phase 3 detours via `K2v`/`K2f`
  refine cross1 (X2 := .K2f) (X2v := .K2v) (by rfl) (fun c => by cases c <;> rfl) (by decide)
    (by decide) _ _ _ _ (by rfl) (by decide) (by fa) (by simp) ?_
  refine Rq.of_l (l' := fuelP :: fuelP :: (List.replicate (com.length + (n + 1)) fuelP ++
      (true, false) :: List.replicate (c + 1) Sp)) ?_
    (by simp [Function.comp_def, List.map_const', rep_snoc])
  -- v23: `K2f` on 1 -> `Wc2f` -> `Kq` -> `Fv2` -> `Ff2` (was `Fv3` -> `Ff3`)
  stp; stp; stp; stp
  refine kF3 (fuelP :: List.replicate (com.length + (n + 1)) fuelP) true (true, false) _ _ (by fa) ?_
  rw [zc_rebase2]
  refine Rq.of_l (l' := (Sp :: List.replicate c Sp) ++ blank :: []) ?_
    (by simp [List.replicate_succ])
  refine kRB _ _ _ _ (by rfl) (by decide) (fun p hp => .inl (by
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · rw [List.eq_of_mem_replicate hp])) ?_
  rw [show b - 4 = b - 2 - 2 - 0 by omega]
  refine freshK false _ (b - 2) (c + n + com.length + F + 6) ?_
  exact eq_rep (by simp; omega) (by simp)

/-! ## The failure walk (beep) -/

/-- The beep state is visited on the way from `a` to `c`. -/
def Bp (a c : GCfg (Fin 68)) : Prop := ∃ x, Rq a x ∧ x.state = some qb ∧ Ra x c

theorem zc_state (q : Q) (b : ℤ) (l r : List Pr) (s : Bool) :
    (zc q b l r s).state = some (φ q) := by
  cases s
  · rw [zc_f]
  · rw [zc_t]

theorem Rq.bp {a x c : GCfg (Fin 68)} (h : Rq a x) (h' : Bp x c) : Bp a c := by
  obtain ⟨y, h1, h2, h3⟩ := h'
  exact ⟨y, h.trans h1, h2, h3⟩

theorem aVL {q q' : Q} {b : ℤ} {l r : List Pr} {p : Pr} {w : Bool} {c : GCfg (Fin 68)}
    (h : δr q p.2 = some (w, false, q'))
    (k : Ra (zc q' b l ((p.1, w) :: r) false) c) : Ra (zc q b l (p :: r) true) c :=
  Ra.trans ⟨1, _, sVL h⟩ k

/-- Walk hypothesis of the failure walk: every pair becomes fuel. -/
theorem hypF {V X : Q} (h1 : ∀ c, δr V c = some (true, false, X)) {f : Bool}
    (h2 : δr X f = some (false, false, V)) {ys : List Pr} (h : ∀ y ∈ ys, y.1 = f) :
    ∀ x ∈ ys, δr V x.2 = some (((fun _ => fuelP) x).2, false, (fun _ => X) x) ∧
      δr ((fun _ => X) x) x.1 = some (((fun _ => fuelP) x).1, false, V) := by
  intro x hx; refine ⟨h1 x.2, ?_⟩; simp only [h x hx]; exact h2

theorem fst_rP (L : List Bool) : ∀ y ∈ (L.map rP).reverse, y.1 = false := by
  intro y hy; simp only [List.mem_reverse, List.mem_map] at hy; obtain ⟨c, -, rfl⟩ := hy; rfl

theorem fst_uP (L : List Bool) : ∀ y ∈ (L.map uP).reverse, y.1 = true := by
  intro y hy; simp only [List.mem_reverse, List.mem_map] at hy; obtain ⟨c, -, rfl⟩ := hy; rfl

/-- Phases 3-4 of the failure walk, from the first read bit (state `Fv2` on its `v`). -/
theorem failB (x y : Bool) (C T : List Bool) (t : Bool) (j : ℕ) (b : ℤ) :
    Rq (zc .Fv2 b ((T.map rP).reverse ++ (true, y) :: (C.map uP).reverse ++ [(false, x)])
        (rP t :: List.replicate j fuelP) true)
      (K (C.length + T.length + j + 2 + 1 + (if x then 1 else 0))
        (b - 2 - (if x then 2 else 0))) := by
  stp
  refine Rq.of_l (l' := (T.map rP).reverse ++ (true, y) :: ((C.map uP).reverse ++ [(false, x)])) ?_
    (by simp)
  refine kF3 _ true _ _ _ (fst_rP T) ?_
  refine Rq.of_l (l' := (C.map uP).reverse ++ (false, x) :: []) ?_ (by simp)
  refine kRB _ _ _ _ (by rfl) (by decide) (fun p hp => .inl (fst_uP C p hp)) ?_
  exact freshK x _ b _ (eq_rep (by simp; omega) (by simp))

/-- The failure walk from the END (state `Ff1` = beep). -/
theorem failW (x y : Bool) (C T U : List Bool) (t : Bool) (Y0 : List Pr)
    (hY0 : ∀ y ∈ Y0, y.1 = false) (b : ℤ) :
    Ra (zc .Ff1 b (Y0.reverse ++ Sp :: (U.map uP).reverse ++ rP t :: (T.map rP).reverse ++
        (true, y) :: (C.map uP).reverse ++ [(false, x)]) [(false, true)] false)
      (K (C.length + T.length + U.length + Y0.length + 4 + 1 + (if x then 1 else 0))
        (b - 2 - (if x then 2 else 0))) := by
  refine Ra.of_l (l' := Y0.reverse ++ Sp :: ((U.map uP).reverse ++ rP t :: ((T.map rP).reverse ++
    (true, y) :: (C.map uP).reverse ++ [(false, x)]))) ?_ (by simp)
  refine (wLa1 Y0.reverse Sp _ _ (by rfl) (fa_rev hY0)).trans ?_   -- v21: detour on 00 pairs
  refine aVL (by rfl) ?_
  refine (wLa (Xv := .Fv2) (X := fun _ => .Ff2) (fun _ => fuelP) (U.map uP).reverse (rP t) _ _
    (by rfl) (hypF (fun c => by cases c <;> rfl) (by rfl) (fst_uP U))).trans ?_
  refine Rq.ra ?_
  rw [show C.length + T.length + U.length + Y0.length + 4 =
    C.length + T.length + (U.length + Y0.length + 2) + 2 by omega]
  refine Rq.of_r (failB x y C T t (U.length + Y0.length + 2) b) ?_
  refine congrArg (List.cons (rP t)) (eq_rep ?_ ?_)
  · simp; omega
  · simp

/-- **A failed placement** (`fu < 2` fuel pairs left): the beep state is visited and the next
round reuses the END and the old flag as fuel. -/
theorem failCS {s : St} {k fu : ℕ} {b : ℤ} (hk : k ≤ s.P.length) (hfu : fu ≤ 1) :
    Bp (CS s k fu b) (K ((pre s k).length + fu + 1 + (if s.flag then 1 else 0))
      (b - 2 - (if s.flag then 2 else 0))) := by
  obtain ⟨T, t, U, -, hm, -⟩ := marks_split (L := s.P ++ [false]) (k := k) (by simp; omega)
  have hpre : (pre s k).reverse = (s.com.map rP).reverse ++ Sp :: (U.map uP).reverse ++ rP t ::
      (T.map rP).reverse ++ Sp :: (s.C.map uP).reverse ++ [(false, s.flag)] := by
    simp [pre, hm]
  have hlen : (pre s k).length = s.C.length + T.length + U.length + s.com.length + 4 := by
    simp [pre, hm]; omega
  unfold CS
  interval_cases fu
  · have h1 : Rq (zc .PlRv b (pre s k).reverse (List.replicate 0 fuelP) true)
        (zc .Ff1 b (pre s k).reverse [(false, true)] false) := by
      rw [List.replicate_zero, zc_blank]; stp; exact Rq.refl _
    refine ⟨_, h1, zc_state _ _ _ _ _, ?_⟩
    have := failW (s.flag) true s.C T U t (s.com.map rP) (fun y hy => by
      simp only [List.mem_map] at hy; obtain ⟨c, -, rfl⟩ := hy; rfl) b
    rw [List.length_map] at this
    rw [hpre, hlen, add_zero]; exact this
  · have h1 : Rq (zc .PlRv b (pre s k).reverse (List.replicate 1 fuelP) true)
        (zc .Ff1 b ((false, false) :: (pre s k).reverse) [(false, true)] false) := by
      rw [List.replicate_one]; stp; rw [zc_blank]; stp; stp; stp; stp; exact Rq.refl _
    refine ⟨_, h1, zc_state _ _ _ _ _, ?_⟩
    have := failW (s.flag) true s.C T U t (s.com.map rP ++ [rP false]) (fun y hy => by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hy
      rcases hy with ⟨c, -, rfl⟩ | rfl <;> rfl) b
    rw [show (s.com.map rP ++ [rP false]).length = s.com.length + 1 by simp] at this
    rw [hlen, show s.C.length + T.length + U.length + s.com.length + 4 + 1 =
      s.C.length + T.length + U.length + (s.com.length + 1) + 4 by omega]
    exact Ra.of_l this (by rw [hpre]; simp)

end Sub
end BBB
