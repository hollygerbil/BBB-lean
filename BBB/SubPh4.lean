import BBB.SubPh3

/-!
# sub100: query end (merge, rename, quiet end) and the failure walk

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 52-state construction by Codex (OpenAI).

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

/-- The scan after a merge or rename passes all read pairs unchanged.
An ending `00` puts the machine in `Bk2f` on the new separator. -/
theorem crossUnderflow {b : ℤ} : ∀ (ys : List Pr) (M : Q) (l r : List Pr),
    (M = .F2d ∨ M = .Bk2f) → (∀ y ∈ ys, y.1 = false) →
    Rq (zc M b l ((ys ++ [rP false]) ++ r) false)
      (zc .Bk2f b ((ys ++ [rP false]).reverse ++ l) r false)
  | [], M, l, r, hM, _ => by
    rcases hM with rfl | rfl <;> (stp; stp; exact Rq.refl _)
  | (f, v) :: ys, M, l, r, hM, hf => by
    have : f = false := hf (f, v) (by simp)
    subst f
    have ih := crossUnderflow (b := b) ys (if v then .F2d else .Bk2f) ((false, v) :: l) r
      (by cases v <;> simp) (fun p hp => hf p (List.mem_cons_of_mem _ hp))
    rcases hM with rfl | rfl <;> cases v <;> (stp; stp; simpa using ih)

/-- Consuming one unary counter bit promotes it to the new separator.
The new program starts with zeros, then a single one followed by
the committed records. -/
theorem qeM (W : Pr) (Ct : List Bool) (n : ℕ) (com : List Bool) (F : ℕ) (b : ℤ) (x : Bool) :
    Rq (zc .Df b (Sp :: Sp :: Ct.map uP ++ [W])
        ((List.replicate n false ++ [false]).map rP ++ Sp :: com.map rP ++ rP false :: (true, x) ::
          List.replicate F fuelP) false)
      (zc .PlRv b (Sp :: rP false ::
        ((List.replicate n false ++ [false, false, true] ++ com).map rP).reverse ++
        Sp :: Ct.map uP ++ [W]) (List.replicate F fuelP) true) := by
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine (qeL Sp (Ct.map uP ++ [W]) n _ b).trans ?_
  stp; stp; stp
  refine Rq.of_r (r' := ((List.replicate (n + 2) (rP false) ++ rP true :: com.map rP) ++
    [rP false]) ++ ((true, x) :: List.replicate F fuelP)) ?_ (by simp)
  refine (crossUnderflow _ .F2d _ _ (.inl rfl) (by fa)).trans ?_
  stp; stp
  refine Rq.of_l (by exact dnF _ F b) ?_
  simp [List.replicate_succ, rep_cons]

/-- The first underflow sets the flag and fills the cleared pairs with ones.
The old delimiter separates the new counter from the committed program. -/
theorem qeR (a : Bool) (l : List Pr) (n : ℕ) (com : List Bool) (F : ℕ) (b : ℤ) (x : Bool) :
    Rq (zc .Df b (Sp :: (a, false) :: l)
        ((List.replicate n false ++ [false]).map rP ++ Sp :: com.map rP ++ rP false :: (true, x) ::
          List.replicate F fuelP) false)
      (zc .PlRv b (Sp :: rP false :: (com.map rP).reverse
        ++ Sp :: List.replicate (n + 2) Sp ++ (a, true) :: l) (List.replicate F fuelP) true) := by
  simp only [List.append_assoc, List.cons_append]
  refine (qeL (a, false) l n _ b).trans ?_
  stp
  refine kR' (fun _ => Sp) (by fa) (by decide) (by decide) ?_
  iterate 4 stp
  refine Rq.of_r (r' := (com.map rP ++ [rP false]) ++
    ((true, x) :: List.replicate F fuelP)) ?_ (by simp)
  refine (crossUnderflow _ .F2d _ _ (.inl rfl) (by fa)).trans ?_
  stp; stp
  refine Rq.of_l (by exact dnF _ F b) ?_
  simp

/-- Cleanup changes the stop marker to `11`. The writer starts one pair to
its left. If the old flag was `01`, it first becomes fuel. -/
theorem freshK (x : Bool) (r : List Pr) (b : ℤ) (n : ℕ) (h : r = List.replicate n fuelP) :
    Rq (zc .RbV b [] ((false, x) :: r) true)
      (K (n + 1 + (if x then 1 else 0)) (b - 2 - (if x then 2 else 0))) := by
  subst r
  unfold K
  cases x
  · rw [zc_rebase]
    stp; stp
    simp only [Bool.false_eq_true, ite_false, sub_zero, Nat.add_zero]
    exact Rq.refl _
  · rw [zc_rebase]
    iterate 4 stp
    rw [zc_rebase]
    stp; stp
    simp only [ite_true]
    exact Rq.refl _

private theorem safeRB_marked : ∀ xs : List Bool, SafeRB (xs.map uP)
  | [] => .nil
  | true :: xs => .one _ (safeRB_marked xs)
  | false :: xs => .zero (safeRB_marked xs)

/-- Turn every flag on and flip each value. The final zero puts the
head in K2f so it can start the return sweep. -/
theorem quietSweep {b : ℤ} : ∀ (xs : List Bool) (q : Q) (l r : List Pr),
    (q = .Cf0 ∨ q = .K2f) →
    Rq (zc q b l ((xs ++ [false]).map rP ++ r) false)
      (zc .K2f b (Sp :: ((xs.map (!·)).reverse.map uP ++ l)) r false)
  | [], q, l, r, h => by
    rcases h with rfl | rfl <;> (stp; stp; exact Rq.refl _)
  | x :: xs, q, l, r, h => by
    have ih := quietSweep (b := b) xs (if x then .Cf0 else .K2f)
      (uP (!x) :: l) r (by cases x <;> simp)
    rcases h with rfl | rfl <;> cases x <;> (stp; stp; simpa using ih)

/-- The second underflow changes the flag into a temporary marker and
cleans up the old layout. The final value bit is left untouched. -/
theorem quietEnd (n : ℕ) (com : List Bool) (x : Bool) (r : List Pr) (b : ℤ) :
    Rq (zc .Df b [Sp, (false, true)]
        ((List.replicate n false ++ [false]).map rP ++ Sp :: com.map rP ++ rP false ::
          (true, x) :: r) false)
      (zc .RbV (b - 2) [] (blank :: (List.replicate (n + com.length + 5) fuelP ++
        (false, x) :: r)) true) := by
  simp only [List.append_assoc, List.cons_append]
  refine (qeL (false, true) [] n _ b).trans ?_
  iterate 3 stp
  let xs := List.replicate (n + 2) false ++ true :: com
  refine Rq.of_r (r' := (xs ++ [false]).map rP ++ (true, x) :: r) ?_ (by simp [xs])
  refine (quietSweep xs .Cf0 _ _ (.inl rfl)).trans ?_
  refine kRB _ (uP false) [] _ (by rfl) (by decide) (.one _ (safeRB_marked _)) ?_
  rw [zc_rebase]
  iterate 4 stp
  refine Rq.fin rfl ?_
  have hlen : xs.length = n + com.length + 3 := by simp [xs]; omega
  simp [hlen, Function.comp_def, List.map_const', List.replicate_succ, rep_cons]

theorem qeQ (n : ℕ) (com : List Bool) (F : ℕ) (b : ℤ) :
    Rq (zc .Df b [Sp, (false, true)]
        ((List.replicate n false ++ [false]).map rP ++ Sp :: com.map rP ++ rP false :: Sp ::
          List.replicate F fuelP) false)
      (K (n + com.length + F + 7) (b - 4)) := by
  refine (quietEnd n com true _ b).trans ?_
  rw [show b - 4 = b - 2 - 2 - 0 by omega]
  refine freshK false _ (b - 2) (n + com.length + F + 6) ?_
  exact eq_rep (by simp; omega) (by simp)

/-- With one fuel pair left the last value was blank and stays blank. -/
theorem qeQshort (n : ℕ) (com : List Bool) (b : ℤ) :
    Rq (zc .Df b [Sp, (false, true)]
        ((List.replicate n false ++ [false]).map rP ++ Sp :: com.map rP ++ rP false ::
          [(true, false)]) false)
      (K (n + com.length + 6) (b - 4)) := by
  refine (quietEnd n com false [] b).trans ?_
  rw [← List.cons_append, zc_blank2, show b - 4 = b - 2 - 2 - 0 by omega]
  exact freshK false _ (b - 2) (n + com.length + 5) rfl

/-! ## The failure walk (beep) -/

/-- The beep state is visited on the way from `a` to `c`. -/
def Bp (a c : GCfg (Fin 52)) : Prop := ∃ x, Rq a x ∧ x.state = some qb ∧ Ra x c

theorem zc_state (q : Q) (b : ℤ) (l r : List Pr) (s : Bool) :
    (zc q b l r s).state = some (φ q) := by
  cases s
  · rw [zc_f]
  · rw [zc_t]

theorem Rq.bp {a x c : GCfg (Fin 52)} (h : Rq a x) (h' : Bp x c) : Bp a c := by
  obtain ⟨y, h1, h2, h3⟩ := h'
  exact ⟨y, h.trans h1, h2, h3⟩

local macro "beepStep" : tactic => `(tactic| first
  | refine Ra.trans ⟨1, _, sFR (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sFL (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sVR (by rfl) rfl⟩ ?_
  | refine Ra.trans ⟨1, _, sVL (by rfl)⟩ ?_)

theorem Bp.ra {a c : GCfg (Fin 52)} (h : Bp a c) : Ra a c := by
  obtain ⟨x, h, -, k⟩ := h
  exact h.ra.trans k

/-- Each committed pair becomes `11`. A one value visits `Ff1`, so the
walk must beep by the time it passes the separator. -/
theorem failCom {b : ℤ} : ∀ (ys : List Bool) (M : Q) (l r : List Pr),
    (M = .Ff1 ∨ M = .Ff2) → ∀ {c : GCfg (Fin 52)},
    Ra (zc .Ff1 b l (Sp :: Sp :: (List.replicate ys.length Sp ++ r)) false) c →
    Bp (zc M b (ys.map rP ++ Sp :: l) (fuelP :: r) false) c
  | [], M, l, r, hM, c, k => by
    rcases hM with rfl | rfl
    · refine ⟨_, Rq.refl _, zc_state _ _ _ _ _, ?_⟩
      beepStep; beepStep; exact k
    · refine ⟨_, ?_, zc_state .Ff1 b l (Sp :: Sp :: r) false, k⟩
      stp; stp; exact Rq.refl _
  | y :: ys, M, l, r, hM, c, k => by
    have ih := failCom ys (if y then .Ff1 else .Ff2) l (Sp :: r)
      (by cases y <;> simp) (c := c) (by simpa [List.replicate_succ'] using k)
    rcases hM with rfl | rfl
    · refine ⟨_, Rq.refl _, zc_state _ _ _ _ _, ?_⟩
      cases y <;> (beepStep; beepStep; exact ih.ra)
    · refine Rq.bp ?_ ih
      cases y <;> (stp; stp; exact Rq.refl _)

/-- On the unread pairs the walk stays in `Ff1` except for a single
`Fv2` step per zero value. -/
theorem failUnread {b : ℤ} : ∀ (xs : List Bool) (M : Q) (l r : List Pr),
    (M = .Ff1 ∨ M = .Fv2) → ∀ {c : GCfg (Fin 52)},
    Ra (zc .Ff1 b l (rP false :: Sp :: (List.replicate xs.length Sp ++ r)) true) c →
    Ra (zc M b (xs.map uP ++ rP false :: l) (Sp :: r) false) c
  | [], M, l, r, hM, c, k => by
    rcases hM with rfl | rfl <;> (beepStep; exact k)
  | x :: xs, M, l, r, hM, c, k => by
    have ih := failUnread xs (if x then .Ff1 else .Fv2) l (Sp :: r)
      (by cases x <;> simp) (c := c) (by simpa [List.replicate_succ'] using k)
    rcases hM with rfl | rfl <;> cases x <;> (beepStep; beepStep; exact ih)

/-- After the last read zero the first bit of every read pair is zero.
The first `11` is the left separator. -/
theorem failRead {b : ℤ} : ∀ (xs : List Bool) (M : Q) (l r : List Pr),
    (M = .Fv2 ∨ M = .PlRv) → ∀ {c : GCfg (Fin 52)},
    Rq (zc .Ff2 b l (Sp :: Sp :: (List.replicate xs.length Sp ++ r)) true) c →
    Rq (zc M b (xs.map rP ++ Sp :: l) (fuelP :: r) false) c
  | [], M, l, r, hM, c, k => by
    rcases hM with rfl | rfl <;> (stp; exact k)
  | x :: xs, M, l, r, hM, c, k => by
    have ih := failRead xs (if x then .PlRv else .Fv2) l (Sp :: r)
      (by cases x <;> simp) (c := c) (by simpa [List.replicate_succ'] using k)
    rcases hM with rfl | rfl <;> cases x <;> (stp; stp; exact ih)

theorem safeRB_zeros {ys : List Pr} (h : SafeRB ys) :
    ∀ n, SafeRB (List.replicate n (uP false) ++ ys)
  | 0 => h
  | n+1 => by
    rw [List.replicate_succ, List.cons_append]
    exact .zero (safeRB_zeros h n)

/-- At the left separator, `PlRv` turns the separator into fuel. The
append scan complements the ones to live zeros. Rollback converts the
entire block and counter to fuel, returning to the flag. -/
theorem failReset (x : Bool) (C : List Bool) (m : ℕ) (b : ℤ) :
    Rq (zc .Ff2 b ((C.map uP).reverse ++ [(false, x)])
        (Sp :: Sp :: List.replicate m Sp) true)
      (K (C.length + m + 4 + (if x then 1 else 0))
        (b - 2 - (if x then 2 else 0))) := by
  iterate 5 stp
  refine Rq.of_r (r' := (List.replicate m true).map uP ++ []) ?_ (by simp)
  refine flipScan (List.replicate m true) false _ _ ?_
  refine Rq.of_l (l' := (List.replicate (m+1) (uP false) ++ fuelP :: (C.map uP).reverse) ++
    [(false, x)]) ?_ (by simp [List.replicate_succ, rep_cons])
  refine noSpace _ _ _ (safeRB_zeros (.one _ ?_) _) ?_
  · rw [← List.map_reverse]
    exact safeRB_marked _
  refine freshK x _ b (C.length + m + 3) ?_
  exact eq_rep (by simp; omega) (by simp)

theorem Bp.of_l {q : Q} {b : ℤ} {l l' r : List Pr} {s : Bool} {c : GCfg (Fin 52)}
    (h : Bp (zc q b l' r s) c) (e : l = l') : Bp (zc q b l r s) c := e ▸ h

/-- The failure walk from the END. -/
theorem failW (m : ℕ) (x : Bool) (C T U Y : List Bool) (b : ℤ) :
    Bp (zc .Ff2 b ((Y.map rP).reverse ++ Sp :: (U.map uP).reverse ++ rP false ::
        (T.map rP).reverse ++ Sp :: (C.map uP).reverse ++ [(false, x)])
        (fuelP :: List.replicate m Sp) false)
      (K (C.length + T.length + U.length + Y.length + 4 + m + 2 + (if x then 1 else 0))
        (b - 2 - (if x then 2 else 0))) := by
  refine Bp.of_l (l' := Y.reverse.map rP ++ Sp :: (U.reverse.map uP ++ rP false ::
    (T.reverse.map rP ++ Sp :: ((C.map uP).reverse ++ [(false, x)])))) ?_
    (by simp [List.map_reverse])
  refine failCom _ _ _ _ (.inr rfl) ?_
  refine failUnread _ _ _ _ (.inl rfl) ?_
  beepStep
  refine Rq.ra ?_
  refine failRead _ _ _ _ (.inl rfl) ?_
  rw [show C.length + T.length + U.length + Y.length + 4 + m + 2 =
    C.length + (T.length + U.length + Y.length + 2 + m) + 4 by omega]
  refine Rq.of_r (failReset x C _ b) ?_
  simp only [List.length_reverse, List.cons.injEq, true_and]
  refine List.eq_replicate_iff.2 ⟨by simp; omega, ?_⟩
  simp

/-- A failed placement visits the beep state and reuses the END and old
flag as fuel. The last read bit is zero at each placement. -/
theorem failCS {s : St} {k : ℕ} {b : ℤ} (hk : k ≤ s.P.length)
    (hmark : ∃ T U, s.P ++ [false] = T ++ false :: U ∧ U.length = k) :
    Bp (CS s k 0 b) (K ((pre s k).length + 2 + (if s.flag then 1 else 0))
      (b - 2 - (if s.flag then 2 else 0))) := by
  obtain ⟨T, U, ht, hu'⟩ := hmark
  have hm : marks (s.P ++ [false]) k = T.map rP ++ rP false :: U.map uP := by
    have ha : s.P ++ [false] = (T ++ [false]) ++ U := by simpa using ht
    have hb : (s.P ++ [false]).length - k = (T ++ [false]).length := by
      have hl := congrArg List.length ht
      simp at hl ⊢
      omega
    rw [marks, hb, ha, List.take_left, List.drop_left]
    simp
  have hpre : (pre s k).reverse = (s.com.map rP).reverse ++ Sp :: (U.map uP).reverse ++ rP false ::
      (T.map rP).reverse ++ Sp :: (s.C.map uP).reverse ++ [(false, s.flag)] := by
    simp [pre, hm]
  have hlen : (pre s k).length = s.C.length + T.length + U.length + s.com.length + 4 := by
    simp [pre, hm]; omega
  unfold CS
  have h1 : Rq (zc .PlRv b (pre s k).reverse (List.replicate 0 fuelP) true)
      (zc .Ff2 b (pre s k).reverse [(false, true)] false) := by
    rw [List.replicate_zero, zc_blank]; stp; exact Rq.refl _
  refine h1.bp ?_
  rw [hpre, hlen]
  exact failW 0 s.flag s.C T U s.com b

end Sub
end BBB
