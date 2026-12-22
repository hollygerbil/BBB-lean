import BBB.SubPh3

/-!
# sub100: query end (merge, rename, quiet end) and the failure walk

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 62-state construction by Codex (OpenAI).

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

/-- On a zero first bit, `Kq` shuttles through `K2v`, `K2f`, and `Wc2f`.
Each shuttle sets the second bit of the next pair to one and advances
one pair to the left. -/
theorem kF3 {b : ℤ} : ∀ (rys : List Pr) (z2 : Bool) (q : Pr) (l r : List Pr),
    (∀ x ∈ rys, x.1 = false) → ∀ {c : GCfg (Fin 62)},
    Rq (zc .Kq b l ((q.1, true) :: (rys.map (fun _ => fuelP)).reverse ++ (false, z2) :: r) false) c →
    Rq (zc .Kq b (rys ++ q :: l) ((false, z2) :: r) false) c
  | [], z2, q, l, r, _, c, k => by
    obtain ⟨q1, q2⟩ := q
    simp only [List.nil_append, List.map_nil, List.reverse_nil] at k ⊢
    cases q2 <;> (stp; stp; stp; stp; exact k)
  | x :: xs, z2, q, l, r, hf, c, k => by
    obtain ⟨x1, x2⟩ := x
    have : x1 = false := hf (x1, x2) (by simp)
    subst this
    have IH := kF3 xs true q l ((false, z2) :: r)
      (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (c := c) (by simpa using k)
    simp only [List.cons_append]
    cases x2 <;> (stp; stp; stp; stp; exact IH)

/-- The second underflow changes the flag into a temporary marker,
then cleans up the old layout and starts another round. -/
theorem qeQ (n : ℕ) (com : List Bool) (F : ℕ) (b : ℤ) :
    Rq (zc .Df b [Sp, (false, true)]
        ((List.replicate n false ++ [false]).map rP ++ Sp :: com.map rP ++ rP false :: Sp ::
          List.replicate F fuelP) false)
      (K (n + com.length + F + 7) (b - 4)) := by
  simp only [List.append_assoc, List.cons_append]
  refine (qeL (false, true) [] n _ b).trans ?_
  iterate 3 stp
  refine Rq.of_r (r' := (List.replicate (n + 2) (rP false) ++ rP true :: com.map rP ++
    [rP false]) ++ (Sp :: List.replicate F fuelP)) ?_ (by simp)
  refine cross1 (X2 := .K2f) (X2v := .K2v) (by rfl) (fun c => by cases c <;> rfl) (by decide)
    (by decide) _ _ _ _ (by rfl) (by decide) (by fa) (by simp) ?_
  refine Rq.of_l (l' := fuelP :: (List.replicate (com.length + (n + 3)) fuelP ++
      [Sp])) ?_ (by
    rw [List.replicate_add com.length, List.replicate_succ (n := n + 2)]
    simp [Function.comp_def, List.map_const'])
  stp; stp
  refine kF3 (List.replicate (com.length + (n + 3)) fuelP) true Sp _ _ (by fa) ?_
  iterate 4 stp
  rw [zc_rebase]
  stp
  rw [show b - 4 = b - 2 - 2 - 0 by omega]
  refine freshK false _ (b - 2) (n + com.length + F + 6) ?_
  exact eq_rep (by simp; omega) (by simp)

/-! ## The failure walk (beep) -/

/-- The beep state is visited on the way from `a` to `c`. -/
def Bp (a c : GCfg (Fin 62)) : Prop := ∃ x, Rq a x ∧ x.state = some qb ∧ Ra x c

theorem zc_state (q : Q) (b : ℤ) (l r : List Pr) (s : Bool) :
    (zc q b l r s).state = some (φ q) := by
  cases s
  · rw [zc_f]
  · rw [zc_t]

theorem Rq.bp {a x c : GCfg (Fin 62)} (h : Rq a x) (h' : Bp x c) : Bp a c := by
  obtain ⟨y, h1, h2, h3⟩ := h'
  exact ⟨y, h.trans h1, h2, h3⟩

local macro "beepStep" : tactic => `(tactic| first
  | refine Ra.trans ⟨1, _, sFR (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sFL (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sVR (by rfl) rfl⟩ ?_
  | refine Ra.trans ⟨1, _, sVL (by rfl)⟩ ?_)

/-- The beep state crosses the committed records and the right separator.
It sets all pairs on the right to `11`. -/
theorem failCom {b : ℤ} : ∀ (ys : List Bool) (l r : List Pr) {c : GCfg (Fin 62)},
    Ra (zc .Ff1 b l (Sp :: Sp :: (List.replicate ys.length Sp ++ r)) false) c →
    Ra (zc .Ff1 b (ys.map rP ++ Sp :: l) (fuelP :: r) false) c
  | [], _, _, _, k => by
    iterate 4 beepStep
    exact k
  | y :: ys, l, r, c, k => by
    have ih := failCom ys l (Sp :: r) (c := c) (by simpa [List.replicate_succ'] using k)
    cases y
    · iterate 6 beepStep
      exact ih
    · iterate 4 beepStep
      exact ih

/-- The beep state crosses the unread pairs. The zero value of the last
read pair stops this pass. -/
theorem failUnread {b : ℤ} : ∀ (xs : List Bool) (l r : List Pr) {c : GCfg (Fin 62)},
    Ra (zc .Ff1 b l (rP false :: Sp :: (List.replicate xs.length Sp ++ r)) true) c →
    Ra (zc .Ff1 b (xs.map uP ++ rP false :: l) (Sp :: r) false) c
  | [], _, _, _, k => by
    beepStep
    exact k
  | x :: xs, l, r, c, k => by
    have ih := failUnread xs l (Sp :: r) (c := c) (by simpa [List.replicate_succ'] using k)
    cases x
    · iterate 4 beepStep
      exact ih
    · iterate 2 beepStep
      exact ih

/-- After a `10` marker has been left beside a value bit of one, the
append scan goes to the right end. Rollback turns this entire region
into fuel and exits at the pair immediately to the left of the marker. -/
theorem failMarker (f : Bool) (l : List Pr) (m : ℕ) (b : ℤ) :
    Rq (zc .Ga0 b ((f, true) :: l) (uP false :: List.replicate m Sp) false)
      (zc .Kq b l ((f, true) :: List.replicate (m + 1) fuelP) false) := by
  refine Rq.of_r (r' := (uP false :: List.replicate m Sp) ++ []) ?_ (by simp)
  refine kR' id (by fa) (by decide) (by decide) ?_
  rw [zc_blank]
  stp; stp
  refine Rq.of_l (l' := List.replicate m Sp ++ uP false :: (f, true) :: l) ?_ (by simp)
  refine kRB _ _ _ _ (by rfl) (by decide)
    (safeRB_ones (fun p hp => by rw [List.eq_of_mem_replicate hp])) ?_
  iterate 7 stp
  rw [← zc_blank2 .Kq b l ((f, true) :: List.replicate _ fuelP)]
  refine Rq.fin rfl ?_
  simp [List.replicate_succ]

/-- The return sweep from the left separator crosses the unary counter
and the flag. -/
theorem failLeft (x : Bool) (C : List Bool) (r : List Pr) (m : ℕ) (b : ℤ)
    (hr : r = List.replicate m fuelP) (hu : ∀ v ∈ C, v = true) :
    Rq (zc .Kq b ((C.map uP).reverse ++ [(false, x)]) (Sp :: r) false)
      (K (C.length + m + 2 + (if x then 1 else 0))
        (b - 2 - (if x then 2 else 0))) := by
  subst r
  iterate 4 stp
  have hs : ∀ y ∈ (C.map uP).reverse, y.2 = true := by
    intro y hy
    simp only [List.mem_reverse, List.mem_map] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    exact hu v hv
  refine kRB _ _ _ _ (by rfl) (by decide) (safeRB_ones hs) ?_
  exact freshK x _ b _ (eq_rep (by simp; omega) (by simp))

/-- A run of zero read bits extends the block of ones. When the preceding
value bit is one (at latest at the separator), the last zero read bit
becomes the marker. The return over the remaining read pairs uses `Kq`. -/
theorem failRead (x : Bool) (C : List Bool) (b : ℤ) (hu : ∀ v ∈ C, v = true) :
    ∀ (T : List Bool) (m : ℕ),
    Ra (zc .Ff1 b (T.map rP ++ Sp :: ((C.map uP).reverse ++ [(false, x)]))
        (rP false :: List.replicate m Sp) true)
      (K (C.length + T.length + m + 3 + (if x then 1 else 0))
        (b - 2 - (if x then 2 else 0)))
  | [], m => by
    iterate 3 beepStep
    refine Rq.ra ((failMarker true _ m b).trans ?_)
    rw [show C.length + [].length + m + 3 = C.length + (m + 1) + 2 by simp; omega]
    exact failLeft x C _ (m + 1) b rfl hu
  | false :: T, m => by
    iterate 6 beepStep
    rw [show C.length + (false :: T).length + m + 3 =
      C.length + T.length + (m + 1) + 3 by simp; omega]
    simpa [List.replicate_succ] using failRead x C b hu T (m + 1)
  | true :: T, m => by
    iterate 3 beepStep
    refine Rq.ra ((failMarker false _ m b).trans ?_)
    rw [List.replicate_succ]
    refine kF3 (T.map rP) true Sp _ _ (by fa) ?_
    rw [show C.length + (true :: T).length + m + 3 =
      C.length + (T.length + m + 2) + 2 by simp; omega]
    exact failLeft x C _ (T.length + m + 2) b (eq_rep (by simp; omega) (by simp)) hu

/-- The failure walk from the END (state `Ff1` = beep). -/
theorem failW (x : Bool) (C T U Y : List Bool) (b : ℤ) (hu : ∀ v ∈ C, v = true) :
    Ra (zc .Ff1 b ((Y.map rP).reverse ++ Sp :: (U.map uP).reverse ++ rP false ::
        (T.map rP).reverse ++ Sp :: (C.map uP).reverse ++ [(false, x)]) [fuelP] false)
      (K (C.length + T.length + U.length + Y.length + 4 + 1 + (if x then 1 else 0))
        (b - 2 - (if x then 2 else 0))) := by
  refine Ra.of_l (l' := Y.reverse.map rP ++ Sp :: (U.reverse.map uP ++ rP false ::
    (T.reverse.map rP ++ Sp :: ((C.map uP).reverse ++ [(false, x)])))) ?_
    (by simp [List.map_reverse])
  refine failCom _ _ _ ?_
  refine failUnread _ _ _ ?_
  have h := failRead x C b hu T.reverse (U.length + (Y.length + 2))
  simp only [List.length_reverse, List.replicate_add U.length, List.append_nil] at h ⊢
  rw [show C.length + T.length + U.length + Y.length + 4 + 1 =
    C.length + T.length + (U.length + (Y.length + 2)) + 3 by omega]
  simpa [List.replicate_succ, rep_cons] using h

/-- A failed placement visits the beep state and reuses the END and old
flag as fuel. The last read bit is zero at each placement. -/
theorem failCS {s : St} {k fu : ℕ} {b : ℤ} (hk : k ≤ s.P.length) (hfu : fu ≤ 1)
    (hmark : ∃ T U, s.P ++ [false] = T ++ false :: U ∧ U.length = k)
    (hu : ∀ v ∈ s.C, v = true) :
    Bp (CS s k fu b) (K ((pre s k).length + fu + 1 + (if s.flag then 1 else 0))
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
  interval_cases fu
  · have h1 : Rq (zc .PlRv b (pre s k).reverse (List.replicate 0 fuelP) true)
        (zc .Ff1 b (pre s k).reverse [(false, true)] false) := by
      rw [List.replicate_zero, zc_blank]; stp; exact Rq.refl _
    refine ⟨_, h1, zc_state _ _ _ _ _, ?_⟩
    rw [hpre, hlen, add_zero]
    exact failW s.flag s.C T U s.com b hu
  · have h1 : Rq (zc .PlRv b (pre s k).reverse (List.replicate 1 fuelP) true)
        (zc .Ff1 b ((false, false) :: (pre s k).reverse) [(false, true)] false) := by
      rw [List.replicate_one]; stp; rw [zc_blank]; stp; stp; stp; stp; exact Rq.refl _
    refine ⟨_, h1, zc_state _ _ _ _ _, ?_⟩
    have h := failW s.flag s.C T U (s.com ++ [false]) b hu
    rw [show (s.com ++ [false]).length = s.com.length + 1 by simp] at h
    rw [hlen, show s.C.length + T.length + U.length + s.com.length + 4 + 1 =
      s.C.length + T.length + U.length + (s.com.length + 1) + 4 by omega]
    exact Ra.of_l h (by rw [hpre]; simp)

end Sub
end BBB
