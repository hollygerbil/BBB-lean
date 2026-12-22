import BBB.SubPh3

/-!
# sub100: query end (merge, rename, quiet end) and the failure walk

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 63-state construction by Codex (OpenAI).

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
    simp only [dec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, rfl, rfl⟩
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

/-- `Dn` on the first fuel pair (or on the END): the next code start. -/
theorem dnF (l : List Pr) (F : ℕ) (b : ℤ) :
    Rq (zc .Dn b l (List.replicate F fuelP) false)
      (zc .PlRv b l (List.replicate F fuelP) true) := by
  rcases F with _ | F
  · simp only [List.replicate_zero, zc_blank]
    stp; exact Rq.refl _
  · simp only [List.replicate_succ]
    stp; exact Rq.refl _

/-- The return sweep at underflow clears the program and its old separator.
Only the far delimiter retains a one. The head reaches the last unary
counter bit, or the flag if the counter is empty. -/
theorem qeL (z : Pr) (l : List Pr) (n : ℕ) (r : List Pr) (b : ℤ) :
    Rq (zc .Df b (Sp :: z :: l)
        ((List.replicate n false ++ [false]).map rP ++ Sp :: r) false)
      (zc .Cv b l (z :: (List.replicate (n + 2) (rP false) ++ rP true :: r)) true) := by
  refine Rq.of_r (r' := List.replicate (n + 1) (rP false) ++ Sp :: r) ?_
    (by simp [List.replicate_succ'])
  refine kR' (fun x => (x.1, true)) (by fa) (by decide) (by decide) ?_
  refine Rq.of_l (l' := List.replicate (n + 1) (rP true) ++ Sp :: z :: l) ?_ (by simp)
  refine kL (Xv := .Q1v) (X := fun _ => .Q1f) (fun _ => rP false) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp; stp
  exact Rq.fin rfl (by simp [List.replicate_succ, rep_cons])

/-- Consuming one unary counter bit promotes it to the new separator.
The new program starts with zeros, then a single one followed by
the committed records. -/
theorem qeM (W : Pr) (Ct : List Bool) (n : ℕ) (com : List Bool) (F : ℕ) (b : ℤ) :
    Rq (zc .Df b (Sp :: Sp :: Ct.map uP ++ [W])
        ((List.replicate n false ++ [false]).map rP ++ Sp :: com.map rP ++ rP false :: Sp ::
          List.replicate F fuelP) false)
      (zc .PlRv b (Sp :: rP false ::
        ((List.replicate n false ++ [false, false, true] ++ com).map rP).reverse ++
        Sp :: Ct.map uP ++ [W]) (List.replicate F fuelP) true) := by
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine (qeL Sp (Ct.map uP ++ [W]) n _ b).trans ?_
  stp; stp; stp
  refine Rq.of_r (r' := ((List.replicate (n + 2) (rP false) ++ rP true :: com.map rP) ++
    [rP false]) ++ (Sp :: List.replicate F fuelP)) ?_ (by simp)
  refine crossB _ .Bk1f _ _ (.inl rfl) (by fa) ?_
  stp; stp
  refine Rq.of_l (by exact dnF _ F b) ?_
  simp [Function.comp_def, List.replicate_succ, rep_cons]

/-- The first underflow sets the flag and fills the cleared pairs with ones.
The old delimiter separates the new counter from the committed program. -/
theorem qeR (n : ℕ) (com : List Bool) (F : ℕ) (b : ℤ) :
    Rq (zc .Df b [Sp, (false, false)]
        ((List.replicate n false ++ [false]).map rP ++ Sp :: com.map rP ++ rP false :: Sp ::
          List.replicate F fuelP) false)
      (zc .PlRv b (Sp :: rP false :: (com.map rP).reverse
        ++ Sp :: List.replicate (n + 2) Sp ++ [rP true]) (List.replicate F fuelP) true) := by
  simp only [List.append_assoc, List.cons_append]
  refine (qeL (false, false) [] n _ b).trans ?_
  stp
  refine kR' (fun _ => Sp) (by fa) (by decide) (by decide) ?_
  iterate 4 stp
  refine Rq.of_r (r' := (com.map rP ++ [rP false]) ++ (Sp :: List.replicate F fuelP)) ?_ (by simp)
  refine crossB _ .Bk1f _ _ (.inl rfl) (by fa) ?_
  stp; stp
  refine Rq.of_l (by exact dnF _ F b) ?_
  simp [Function.comp_def]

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

/-- The second underflow changes the flag into a temporary marker,
then cleans up the old layout and starts another round. -/
theorem qeQ (n : ℕ) (com : List Bool) (F : ℕ) (b : ℤ) :
    Rq (zc .Df b [Sp, (false, true)]
        ((List.replicate n false ++ [false]).map rP ++ Sp :: com.map rP ++ rP false :: Sp ::
          List.replicate F fuelP) false)
      (K (n + com.length + F + 7) (b - 4)) := by
  simp only [List.append_assoc, List.cons_append]
  refine (qeL (false, true) [] n _ b).trans ?_
  iterate 5 stp
  refine Rq.of_r (r' := (List.replicate (n + 2) (rP false) ++ rP true :: com.map rP ++
    [rP false]) ++ (Sp :: List.replicate F fuelP)) ?_ (by simp)
  refine cross1 (X2 := .K2f) (X2v := .K2v) (by rfl) (fun c => by cases c <;> rfl) (by decide)
    (by decide) _ _ _ _ (by rfl) (by decide) (by fa) (by simp) ?_
  refine Rq.of_l (l' := fuelP :: (List.replicate (com.length + (n + 3)) fuelP ++
      [(true, false)])) ?_ (by
    rw [List.replicate_add com.length, List.replicate_succ (n := n + 2)]
    simp [Function.comp_def, List.map_const'])
  stp; stp; stp; stp
  refine kF3 (List.replicate (com.length + (n + 3)) fuelP) true (true, false) _ _ (by fa) ?_
  iterate 4 stp
  rw [zc_rebase]
  stp
  rw [show b - 4 = b - 2 - 2 - 0 by omega]
  refine freshK false _ (b - 2) (n + com.length + F + 6) ?_
  exact eq_rep (by simp; omega) (by simp)

/-! ## The failure walk (beep) -/

/-- The beep state is visited on the way from `a` to `c`. -/
def Bp (a c : GCfg (Fin 63)) : Prop := ∃ x, Rq a x ∧ x.state = some qb ∧ Ra x c

theorem zc_state (q : Q) (b : ℤ) (l r : List Pr) (s : Bool) :
    (zc q b l r s).state = some (φ q) := by
  cases s
  · rw [zc_f]
  · rw [zc_t]

theorem Rq.bp {a x c : GCfg (Fin 63)} (h : Rq a x) (h' : Bp x c) : Bp a c := by
  obtain ⟨y, h1, h2, h3⟩ := h'
  exact ⟨y, h.trans h1, h2, h3⟩

theorem aVL {q q' : Q} {b : ℤ} {l r : List Pr} {p : Pr} {w : Bool} {c : GCfg (Fin 63)}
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
theorem failB (x y : Bool) (C T : List Bool) (t : Bool) (j : ℕ) (b : ℤ)
    (hu : ∀ v ∈ C, v = true) :
    Rq (zc .Fv2 b ((T.map rP).reverse ++ (true, y) :: (C.map uP).reverse ++ [(false, x)])
        (rP t :: List.replicate j fuelP) true)
      (K (C.length + T.length + j + 2 + 1 + (if x then 1 else 0))
        (b - 2 - (if x then 2 else 0))) := by
  stp
  refine Rq.of_l (l' := (T.map rP).reverse ++ (true, y) :: ((C.map uP).reverse ++ [(false, x)])) ?_
    (by simp)
  refine kF3 _ true _ _ _ (fst_rP T) ?_
  refine Rq.of_l (l' := (C.map uP).reverse ++ (false, x) :: []) ?_ (by simp)
  iterate 4 stp
  have hs : ∀ y ∈ (C.map uP).reverse, y.2 = true := by
    intro y hy
    simp only [List.mem_reverse, List.mem_map] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    exact hu v hv
  refine kRB _ _ _ _ (by rfl) (by decide) (safeRB_ones hs) ?_
  exact freshK x _ b _ (eq_rep (by simp; omega) (by simp))

/-- The failure walk from the END (state `Ff1` = beep). -/
theorem failW (x y : Bool) (C T U : List Bool) (t : Bool) (Y0 : List Pr)
    (hY0 : ∀ y ∈ Y0, y.1 = false)
    (hsep : Y0.IsChain (fun a b => a.2 = true ∨ b.2 = true)) (b : ℤ)
    (hu : ∀ v ∈ C, v = true) :
    Ra (zc .Ff1 b (Y0.reverse ++ Sp :: (U.map uP).reverse ++ rP t :: (T.map rP).reverse ++
        (true, y) :: (C.map uP).reverse ++ [(false, x)]) [(false, true)] false)
      (K (C.length + T.length + U.length + Y0.length + 4 + 1 + (if x then 1 else 0))
        (b - 2 - (if x then 2 else 0))) := by
  refine Ra.of_l (l' := Y0.reverse ++ Sp :: ((U.map uP).reverse ++ rP t :: ((T.map rP).reverse ++
    (true, y) :: (C.map uP).reverse ++ [(false, x)]))) ?_ (by simp)
  have hs : (Y0.reverse ++ [Sp]).IsChain (fun a b => a.2 = true ∨ b.2 = true) := by
    rw [← List.reverse_cons, List.isChain_reverse, List.isChain_cons]
    exact ⟨fun _ _ => .inr rfl, hsep.imp fun _ _ h => h.symm⟩
  refine (wLa1 Y0.reverse Sp _ _ (by rfl) (fa_rev hY0) hs).trans ?_
  refine aVL (by rfl) ?_
  refine (wLa (Xv := .Fv2) (X := fun _ => .Ff2) (fun _ => fuelP) (U.map uP).reverse (rP t) _ _
    (by rfl) (hypF (fun c => by cases c <;> rfl) (by rfl) (fst_uP U))).trans ?_
  refine Rq.ra ?_
  rw [show C.length + T.length + U.length + Y0.length + 4 =
    C.length + T.length + (U.length + Y0.length + 2) + 2 by omega]
  refine Rq.of_r (failB x y C T t (U.length + Y0.length + 2) b hu) ?_
  refine congrArg (List.cons (rP t)) (eq_rep ?_ ?_)
  · simp; omega
  · simp

/-- **A failed placement** (`fu < 2` fuel pairs left): the beep state is visited and the next
round reuses the END and the old flag as fuel. -/
theorem failCS {s : St} {k fu : ℕ} {b : ℤ} (hk : k ≤ s.P.length) (hfu : fu ≤ 1)
    (hsep : (true :: s.com ++ [false]).IsChain (fun a b => a = true ∨ b = true))
    (hu : ∀ v ∈ s.C, v = true) :
    Bp (CS s k fu b) (K ((pre s k).length + fu + 1 + (if s.flag then 1 else 0))
      (b - 2 - (if s.flag then 2 else 0))) := by
  obtain ⟨T, t, U, -, hm, -⟩ := marks_split (L := s.P ++ [false]) (k := k) (by simp; omega)
  have hpre : (pre s k).reverse = (s.com.map rP).reverse ++ Sp :: (U.map uP).reverse ++ rP t ::
      (T.map rP).reverse ++ Sp :: (s.C.map uP).reverse ++ [(false, s.flag)] := by
    simp [pre, hm]
  have hlen : (pre s k).length = s.C.length + T.length + U.length + s.com.length + 4 := by
    simp [pre, hm]; omega
  have hs : (s.com.map rP ++ [rP false]).IsChain (fun a b => a.2 = true ∨ b.2 = true) := by
    have h : ((s.com ++ [false]).map rP).IsChain (fun a b => a.2 = true ∨ b.2 = true) :=
      (List.isChain_map rP).mpr hsep.tail
    simpa using h
  unfold CS
  interval_cases fu
  · have h1 : Rq (zc .PlRv b (pre s k).reverse (List.replicate 0 fuelP) true)
        (zc .Ff1 b (pre s k).reverse [(false, true)] false) := by
      rw [List.replicate_zero, zc_blank]; stp; exact Rq.refl _
    refine ⟨_, h1, zc_state _ _ _ _ _, ?_⟩
    have := failW (s.flag) true s.C T U t (s.com.map rP) (fun y hy => by
      simp only [List.mem_map] at hy; obtain ⟨c, -, rfl⟩ := hy; rfl)
        (List.isChain_append.mp hs).1 b hu
    rw [List.length_map] at this
    rw [hpre, hlen, add_zero]; exact this
  · have h1 : Rq (zc .PlRv b (pre s k).reverse (List.replicate 1 fuelP) true)
        (zc .Ff1 b ((false, false) :: (pre s k).reverse) [(false, true)] false) := by
      rw [List.replicate_one]; stp; rw [zc_blank]; stp; stp; stp; stp; exact Rq.refl _
    refine ⟨_, h1, zc_state _ _ _ _ _, ?_⟩
    have := failW (s.flag) true s.C T U t (s.com.map rP ++ [rP false]) (fun y hy => by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hy
      rcases hy with ⟨c, -, rfl⟩ | rfl <;> rfl) hs b hu
    rw [show (s.com.map rP ++ [rP false]).length = s.com.length + 1 by simp] at this
    rw [hlen, show s.C.length + T.length + U.length + s.com.length + 4 + 1 =
      s.C.length + T.length + U.length + (s.com.length + 1) + 4 by omega]
    exact Ra.of_l this (by rw [hpre]; simp)

end Sub
end BBB
