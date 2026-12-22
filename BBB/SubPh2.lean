import BBB.SubPh1

/-!
# sub100: the cursor configuration; decrement, marking, the walk back to the cursor

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 61-state construction by Codex (OpenAI).

`Lft A0 j` = `A0 | LB1 | j ones (read) | stop bit 0` (everything left of the program),
`CurC A0 j rd ur Rt b`: state `Cur` on the `f` of the first unread program pair; the program is
`rd ++ ur` (`rd` read, `ur` unread), then `S`, then `Rt` (committed, run, fuel).
-/

namespace BBB
namespace Sub

def Lft (A0 : List Pr) (j : ℕ) : List Pr := A0 ++ Sp :: List.replicate j (rP true) ++ [rP false]

def CurC (A0 : List Pr) (j : ℕ) (rd ur : List Bool) (Rt : List Pr) (b : ℤ) : GCfg (Fin 61) :=
  zc .Cur b ((rd.map rP).reverse ++ (Lft A0 j).reverse) (ur.map uP ++ Sp :: Rt) false

theorem Lft_rev (A0 : List Pr) (j : ℕ) :
    (Lft A0 j).reverse = rP false :: (List.replicate j (rP true) ++ Sp :: A0.reverse) := by
  simp [Lft]

/-- Mark the whole program unread, walk back, cursor on its first pair. -/
theorem markL (A0 : List Pr) (j : ℕ) (p : List Bool) (Rt : List Pr) (b : ℤ) :
    Rq (zc .WM b (Lft A0 j).reverse (p.map rP ++ Sp :: Rt) false) (CurC A0 j [] p Rt b) := by
  unfold CurC
  refine kR (X := .WM) (Xv := .WMv) (fun x => (true, x.2)) (by decide) (by decide) (by fa) ?_
  refine Rq.of_l (l' := (p.map uP).reverse ++ rP false ::
    (List.replicate j (rP true) ++ Sp :: A0.reverse)) ?_ (by simp [Lft])
  refine kL (Xv := .B4v) (X := fun _ => .B4f) id (by decide) (fun _ => by decide) (by rfl)
    (by decide) (by fa) ?_
  stp; stp; stp
  exact Rq.fin (by simp [Lft]) (by simp)

/-- Decrement finds the first `1` of `P = 0^j 1 w`: cursor on the first pair of `w ++ [Z]`. -/
theorem decF (A0 : List Pr) (j : ℕ) (w : List Bool) (Rt : List Pr) (b : ℤ) :
    Rq (zc .Df b (Sp :: A0.reverse)
      ((List.replicate j false ++ true :: w ++ [false]).map rP ++ Sp :: Rt) false)
      (CurC A0 j [] (w ++ [false]) Rt b) := by
  refine Rq.of_r (r' := List.replicate j (rP false) ++
    (rP true :: ((w ++ [false]).map rP ++ Sp :: Rt))) ?_ (by simp)
  refine kR (X := .Df) (Xv := .Dv2) (fun x => (x.1, true)) (by decide) (by decide) (by fa) ?_
  stp; stp
  refine Rq.of_l (l' := (Lft A0 j).reverse) (markL A0 j (w ++ [false]) Rt b) ?_
  simp [Lft]

/-! ## The walk back (v17): cell-level, states `B2v`, `B1v`, `B1f` (no `B2f`)

`B2v` skips `1` cells; on a `0` it steps right and `B1v` looks at the cell it came from.
`B1v` skips `0` cells; `B1f` checks the cell left of a `1`: `1 1` is `S`, otherwise back to `B2v`.
Over data pairs (`f = 1`) the walker stays in `B2v`; over `f = 0` pairs it ends a pair in `B1v`
iff the pair is `RS = 00`. So it stops at `S` when the pair right of `S` is `RS`. -/

theorem zc_app_blank (q : Q) (b : ℤ) (l r : List Pr) (s : Bool) :
    zc q b l (r ++ [blank]) s = zc q b l r s := by
  simp only [zc, ← List.append_assoc, tapeOf_blank]

/-- One data pair (`f = 1`) in mode `B2v`; the pair to its right has `f = 1`. -/
theorem stepD {b : ℤ} (p' : Pr) (l : List Pr) (d : Bool) (a : Pr) (r : List Pr) (ha : a.1 = true)
    {c : GCfg (Fin 61)} (k : Rq (zc .B2v b l (p' :: (true, d) :: a :: r) true) c) :
    Rq (zc .B2v b (p' :: l) ((true, d) :: a :: r) true) c := by
  obtain ⟨a1, a2⟩ := a
  simp only at ha; subst ha
  cases d
  · stp; stp; stp; stp; exact k
  · stp; stp; exact k

/-- One `f = 0` pair in mode `B1v` or `B2v`; it ends in `B1v` iff the pair is `00`. -/
theorem stepZ {b : ℤ} {M : Q} (hM : M = .B1v ∨ M = .B2v) (p' : Pr) (l : List Pr) (v : Bool)
    (r : List Pr) {c : GCfg (Fin 61)}
    (k : Rq (zc (if v then .B2v else .B1v) b l (p' :: (false, v) :: r) true) c) :
    Rq (zc M b (p' :: l) ((false, v) :: r) true) c := by
  rcases hM with rfl | rfl <;> cases v <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] at k
  · stp; stp; exact k
  · stp; stp; exact k
  · stp
    rcases r with _ | ⟨⟨a1, a2⟩, r⟩
    · rw [zc_blank]
      stp; stp; stp
      rw [show ((p' :: (false, false) :: [(false, blank.2)] : List Pr)) =
        [p', (false, false)] ++ [blank] from rfl, zc_app_blank]
      exact k
    · cases a1
      · stp; stp; stp; exact k
      · stp; stp; stp; stp; stp; exact k
  · stp; stp; stp; stp; exact k

/-- Walk over data pairs (nearest first `x :: xs`) in mode `B2v`. -/
theorem walkD {b : ℤ} : ∀ (xs : List Pr) (x q : Pr) (l : List Pr) (a : Pr) (r : List Pr),
    (∀ y ∈ x :: xs, y.1 = true) → a.1 = true → ∀ {c : GCfg (Fin 61)},
    Rq (zc .B2v b l (q :: (x :: xs).reverse ++ a :: r) true) c →
    Rq (zc .B2v b (xs ++ q :: l) (x :: a :: r) true) c
  | [], x, q, l, a, r, hf, ha, c, k => by
    obtain ⟨x1, d⟩ := x
    have : x1 = true := hf (x1, d) (by simp)
    subst this
    exact stepD q l d a r ha (by simpa using k)
  | y :: ys, x, q, l, a, r, hf, ha, c, k => by
    obtain ⟨x1, d⟩ := x
    have : x1 = true := hf (x1, d) (by simp)
    subst this
    refine stepD y (ys ++ q :: l) d a r ha ?_
    exact walkD ys y q l (true, d) (a :: r) (fun z hz => hf z (List.mem_cons_of_mem _ hz)) rfl
      (by simpa using k)

/-- Walk over `f = 0` pairs (nearest first `x :: xs`) whose farthest pair is `00`. -/
theorem walkZ {b : ℤ} : ∀ (xs : List Pr) (x q : Pr) (l r : List Pr) (M : Q),
    (M = .B1v ∨ M = .B2v) → (∀ y ∈ x :: xs, y.1 = false) →
    (x :: xs).getLast? = some (false, false) → ∀ {c : GCfg (Fin 61)},
    Rq (zc .B1v b l (q :: (x :: xs).reverse ++ r) true) c →
    Rq (zc M b (xs ++ q :: l) (x :: r) true) c
  | [], x, q, l, r, M, hM, _, hl, c, k => by
    have : x = (false, false) := by simpa using hl
    subst this
    exact stepZ hM q l false r (by simpa using k)
  | y :: ys, x, q, l, r, M, hM, hf, hl, c, k => by
    obtain ⟨x1, v⟩ := x
    have : x1 = false := hf (x1, v) (by simp)
    subst this
    refine stepZ hM y (ys ++ q :: l) v r ?_
    exact walkZ ys y q l ((false, v) :: r) _ (by cases v <;> simp)
      (fun z hz => hf z (List.mem_cons_of_mem _ hz)) (by simpa using hl) (by simpa using k)

/-- Entering the walk back in mode `B1v` from `Y` at the `f` of `z`, over `f = 0` pairs `rys`
(nearest first) whose farthest pair is `00` (or none), to `S`. -/
theorem kB {Y M : Q} {z : Pr} {w : Bool} {b : ℤ} (hY : δr Y z.1 = some (w, false, M))
    (hYq : Y ≠ .Ff1) {rys : List Pr} {q : Pr} {l r : List Pr} {c : GCfg (Fin 61)}
    (hM : M = .B1v ∨ (M = .B2v ∧ rys ≠ []))
    (hf : ∀ x ∈ rys, x.1 = false) (hl : rys = [] ∨ rys.getLast? = some (false, false))
    (k : Rq (zc .B1v b l (q :: rys.reverse ++ (w, z.2) :: r) true) c) :
    Rq (zc Y b (rys ++ q :: l) (z :: r) false) c := by
  rcases rys with _ | ⟨x, xs⟩
  · rcases hM with rfl | ⟨-, hne⟩
    · exact cFL hY hYq (by simpa using k)
    · exact absurd rfl hne
  · refine cFL hY hYq ?_
    refine walkZ xs x q l ((w, z.2) :: r) M (hM.imp id (fun h => h.1)) hf ?_ k
    rcases hl with h | h
    · simp at h
    · exact h

/-- Entering the walk back in mode `B2v` (after an append, `Y = Ef` writes `f := 1`) over data
pairs `rys` (nearest first, nonempty). -/
theorem kD {Y : Q} {z : Pr} {b : ℤ} (hY : δr Y z.1 = some (true, false, .B2v))
    (hYq : Y ≠ .Ff1) {rys : List Pr} {q : Pr} {l r : List Pr} {c : GCfg (Fin 61)}
    (hne : rys ≠ []) (hf : ∀ x ∈ rys, x.1 = true)
    (k : Rq (zc .B2v b l (q :: rys.reverse ++ (true, z.2) :: r) true) c) :
    Rq (zc Y b (rys ++ q :: l) (z :: r) false) c := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact cFL hY hYq (walkD xs x q l (true, z.2) r hf rfl k)

/-- From `B1v` at `S.v`: back to the cursor, program not finished (`Z` unread). -/
theorem backC0 (A0 : List Pr) (j : ℕ) (r0 : List Bool) (c0 : Bool) (u : List Bool)
    (Rt : List Pr) (b : ℤ) :
    Rq (zc .B1v b (((u ++ [false]).map uP).reverse ++ ((r0 ++ [c0]).map rP).reverse ++
        (Lft A0 j).reverse) (Sp :: Rt) true)
      (CurC A0 j (r0 ++ [c0]) (u ++ [false]) Rt b) := by
  unfold CurC
  stp
  refine Rq.of_l (l' := uP false :: ((u.map uP).reverse ++ rP c0 ::
    ((r0.map rP).reverse ++ (Lft A0 j).reverse))) ?_ (by simp)
  -- B1f at S.f -> B3v/B3f at Z (unread): bounce right (WLv at Z.v, WM at S.f), back to B4v/B4f
  stp; stp; stp; stp; stp; stp
  refine kL (Xv := .B4v) (X := fun _ => .B4f) id (by decide) (fun _ => by decide) (by rfl)
    (by decide) (by fa) ?_
  stp; stp; stp
  exact Rq.fin (by simp) (by simp)

/-- From `B1v` at `S.v`: back to the cursor at a cycle end (`Z` read): wrap, mark. -/
theorem backW0 (A0 : List Pr) (j : ℕ) (r0 : List Bool) (Rt : List Pr) (b : ℤ) :
    Rq (zc .B1v b (((r0 ++ [false]).map rP).reverse ++ (Lft A0 j).reverse) (Sp :: Rt) true)
      (CurC A0 j [] (r0 ++ [false]) Rt b) := by
  stp
  refine Rq.of_l (l' := rP false :: (((r0.map rP).reverse ++ rP false ::
    List.replicate j (rP true)) ++ Sp :: A0.reverse)) ?_ (by simp [Lft])
  stp; stp
  refine kL (Xv := .B3v) (X := fun _ => .B3f) id (by decide) (fun _ => by decide) (by rfl)
    (by decide) (by fa) ?_
  stp; stp; stp
  refine Rq.of_r (r' := List.replicate j (rP true) ++ (rP false :: ((r0 ++ [false]).map rP ++
    Sp :: Rt))) ?_ (by simp)
  refine kR (X := .WL) (Xv := .WLv) id (by decide) (by decide) (by fa) ?_
  stp; stp
  refine Rq.of_l (l' := (Lft A0 j).reverse) (markL A0 j (r0 ++ [false]) _ b) ?_
  simp [Lft]

theorem getLast_rev_head {Y' : List Pr} (h : Y' = [] ∨ Y'.head? = some (false, false)) :
    Y'.reverse = [] ∨ Y'.reverse.getLast? = some (false, false) := by
  rcases h with rfl | h
  · simp
  · right; rw [List.getLast?_reverse]; exact h

/-- Back to the cursor, program not finished (`Z` unread). -/
theorem backC {Y M : Q} {z : Pr} {w : Bool} (hY : δr Y z.1 = some (w, false, M))
    (hYq : Y ≠ .Ff1) (A0 : List Pr) (j : ℕ) (r0 : List Bool) (c0 : Bool) (u : List Bool)
    (Y' R : List Pr) (hM : M = .B1v ∨ (M = .B2v ∧ Y' ≠ [])) (hY' : ∀ y ∈ Y', y.1 = false)
    (hl : Y' = [] ∨ Y'.head? = some (false, false)) (b : ℤ) :
    Rq (zc Y b (Y'.reverse ++ Sp :: (((u ++ [false]).map uP).reverse ++
        ((r0 ++ [c0]).map rP).reverse ++ (Lft A0 j).reverse)) (z :: R) false)
      (CurC A0 j (r0 ++ [c0]) (u ++ [false]) (Y' ++ (w, z.2) :: R) b) := by
  refine kB hY hYq (hM.imp id (fun h => ⟨h.1, by simpa using h.2⟩)) (fa_rev hY') (getLast_rev_head hl) ?_
  refine Rq.of_r (r' := Sp :: (Y' ++ (w, z.2) :: R)) (backC0 A0 j r0 c0 u _ b) (by simp)

/-- Back to the cursor at a cycle end (`Z` read): wrap, mark, cursor on the first pair. -/
theorem backW {Y M : Q} {z : Pr} {w : Bool} (hY : δr Y z.1 = some (w, false, M))
    (hYq : Y ≠ .Ff1) (A0 : List Pr) (j : ℕ) (r0 : List Bool)
    (Y' R : List Pr) (hM : M = .B1v ∨ (M = .B2v ∧ Y' ≠ [])) (hY' : ∀ y ∈ Y', y.1 = false)
    (hl : Y' = [] ∨ Y'.head? = some (false, false)) (b : ℤ) :
    Rq (zc Y b (Y'.reverse ++ Sp :: (((r0 ++ [false]).map rP).reverse ++ (Lft A0 j).reverse))
        (z :: R) false)
      (CurC A0 j [] (r0 ++ [false]) (Y' ++ (w, z.2) :: R) b) := by
  refine kB hY hYq (hM.imp id (fun h => ⟨h.1, by simpa using h.2⟩)) (fa_rev hY') (getLast_rev_head hl) ?_
  refine Rq.of_r (r' := Sp :: (Y' ++ (w, z.2) :: R)) (backW0 A0 j r0 _ b) (by simp)

/-! ## Scanning the unread suffix and the committed data -/

/-- A delete skips the unread program, using the same two states as the query-end
walk in the other alignment. The final `11` ensures the exit state is `Bk2v`. -/
theorem walkF {b : ℤ} : ∀ (ys : List Pr) (M : Q) (l r : List Pr), (M = .F1d ∨ M = .Bk2v) →
    (∀ p ∈ ys, p.1 = true) → ∀ {c : GCfg (Fin 61)},
    Rq (zc .Bk2v b ((ys ++ [Sp]).reverse ++ l) r false) c →
    Rq (zc M b l ((ys ++ [Sp]) ++ r) false) c
  | [], M, l, r, hM, _, c, k => by
    simp only [List.nil_append, List.reverse_cons, List.reverse_nil, List.singleton_append] at k ⊢
    rcases hM with rfl | rfl <;> (stp; stp; exact k)
  | y :: ys, M, l, r, hM, hf, c, k => by
    obtain ⟨y1, v⟩ := y
    have : y1 = true := hf (y1, v) (by simp)
    subst this
    have IH := walkF ys (if v then .Bk2v else .F1d) ((true, v) :: l) r (by cases v <;> simp)
      (fun p hp => hf p (List.mem_cons_of_mem _ hp)) (c := c) (by simpa using k)
    simp only [List.cons_append]
    rcases hM with rfl | rfl <;> cases v <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] at IH <;> (stp; stp; exact IH)

/-- On read pairs, `Bk1f` and `Bk2f` both enter `F1d`. A terminating `00`
always leads to `Bk2f`. -/
theorem crossB {b : ℤ} : ∀ (ys : List Pr) (M : Q) (l r : List Pr), (M = .Bk1f ∨ M = .Bk2f) →
    (∀ y ∈ ys, y.1 = false) → ∀ {c : GCfg (Fin 61)},
    Rq (zc .Bk2f b (((ys ++ [(false, false)]).map (fun y => (false, y.2))).reverse ++ l) r false) c →
    Rq (zc M b l ((ys ++ [(false, false)]) ++ r) false) c
  | [], M, l, r, hM, _, c, k => by
    simp only [List.nil_append, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.singleton_append] at k ⊢
    rcases hM with rfl | rfl <;> (stp; stp; exact k)
  | y :: ys, M, l, r, hM, hf, c, k => by
    obtain ⟨y1, v⟩ := y
    have : y1 = false := hf (y1, v) (by simp)
    subst this
    have IH := crossB ys (if v then .Bk1f else .Bk2f) ((false, v) :: l) r (by cases v <;> simp)
      (fun p hp => hf p (List.mem_cons_of_mem _ hp)) (c := c) (by simpa using k)
    simp only [List.cons_append]
    rcases hM with rfl | rfl <;> cases v <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] at IH <;> (stp; stp; exact IH)

/-! ## Counter decrement and reset walks -/

/-- The right-to-left cleanup sees each zero data bit together with
another live pair on its left. The front of a queue that overflows is one. -/
inductive SafeRB : List Pr → Prop
  | nil : SafeRB []
  | one (x : Bool) {ys : List Pr} : SafeRB ys → SafeRB ((x, true) :: ys)
  | two (y : Bool) {ys : List Pr} : SafeRB ys → SafeRB ((true, false) :: (true, y) :: ys)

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
  | [false] => .two true h
  | false :: y :: D => .two y (safeRB_data h D)

/-- Both rollback and cleanup turn the scanned pairs into fuel. A live zero
takes a detour that restores its marker using the next live pair. -/
theorem kRB {b : ℤ} (rys : List Pr) {Y : Q} {z : Pr} {w : Bool} (q : Pr) (l r : List Pr)
    (hY : δr Y z.1 = some (w, false, .RbV)) (hYq : Y ≠ .Ff1) (hx : SafeRB rys)
    {c : GCfg (Fin 61)}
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
      exact ih (Y := .RbF1) (z := Sp) (w := false) ((w, z.2) :: r)
        (by rfl) (by decide) (by simpa using k)
  | two y _ ih =>
    refine cFL hY hYq ?_
    iterate 7 stp
    exact ih (Y := .Kq) (z := Sp) (w := false) (fuelP :: (w, z.2) :: r)
      (by rfl) (by decide) (by simpa using k)

/-- Like `cross`, with `X2v` writing 1 on every `v`. -/
theorem cross1 {X2 X2v : Q} {wf : Bool} {b : ℤ} (h2 : δr X2 false = some (wf, true, X2v))
    (hv : ∀ c, δr X2v c = some (true, true, X2)) (q2 : X2 ≠ .Ff1) (q3 : X2v ≠ .Ff1) :
    ∀ (Y0 : List Pr) (M : Q) (l r : List Pr), δr M false = some (wf, true, X2v) → M ≠ .Ff1 →
    (∀ y ∈ Y0, y.1 = false) → Y0 ≠ [] → ∀ {c : GCfg (Fin 61)},
    Rq (zc X2 b ((Y0.map (fun _ => (wf, true))).reverse ++ l) r false) c →
    Rq (zc M b l (Y0 ++ r) false) c
  | [], _, _, _, _, _, _, hne, _, _ => absurd rfl hne
  | y :: ys, M, l, r, hM, hMq, hf, _, c, k => by
    obtain ⟨y1, y2⟩ := y
    have : y1 = false := hf (y1, y2) (by simp)
    subst this
    refine cFR hM hMq ?_
    refine cVR (hv y2) q3 ?_
    rcases ys with _ | ⟨y', ys'⟩
    · simpa using k
    · exact cross1 h2 hv q2 q3 (y' :: ys') X2 _ r h2 q2
        (fun z hz => hf z (List.mem_cons_of_mem _ hz)) (by simp) (by simpa using k)

/-- The append scan skips the unread command pairs. A zero value
uses the wrap state `WLv`, and the final separator returns to `F1a0`. -/
theorem walkApp {b : ℤ} : ∀ (ur : List Bool) (M : Q) (l r : List Pr),
    (M = .F1a0 ∨ M = .WLv) → ∀ {c : GCfg (Fin 61)},
    Rq (zc .F1a0 b ((ur.map uP ++ [Sp]).reverse ++ l) r false) c →
    Rq (zc M b l ((ur.map uP ++ [Sp]) ++ r) false) c
  | [], M, l, r, hM, c, k => by
    simp only [List.map_nil, List.nil_append, List.reverse_cons, List.reverse_nil,
      List.singleton_append] at k ⊢
    rcases hM with rfl | rfl <;> (stp; stp; exact k)
  | x :: xs, M, l, r, hM, c, k => by
    have IH := walkApp xs (if x then .F1a0 else .WLv) (uP x :: l) r (by cases x <;> simp)
      (c := c) (by simpa using k)
    simp only [List.map_cons, List.cons_append]
    rcases hM with rfl | rfl <;> cases x <;> (stp; stp; exact IH)

/-- The last `00` resets the parity bit, regardless of committed data. -/
theorem crossCommitted {b : ℤ} : ∀ (com : List Bool) (M : Q) (l r : List Pr),
    (M = .F1a0 ∨ M = .F2a0 ∨ M = .F2a1) → ∀ {c : GCfg (Fin 61)},
    Rq (zc .F2a1 b (rP false :: ((com.map rP).reverse ++ l)) r false) c →
    Rq (zc M b l (com.map rP ++ rP false :: r) false) c
  | [], M, l, r, hM, c, k => by
    simp only [List.map_nil, List.reverse_nil, List.nil_append] at k ⊢
    rcases hM with rfl | rfl | rfl <;> (stp; stp; exact k)
  | x :: xs, M, l, r, hM, c, k => by
    let N : Q := if M = .F2a1 ∧ x then .F2a0 else .F2a1
    have IH := crossCommitted xs N (rP x :: l) r (by unfold N; split <;> simp)
      (c := c) (by simpa using k)
    simp only [List.map_cons, List.cons_append]
    rcases hM with rfl | rfl | rfl <;> cases x <;> (stp; stp; exact IH)

/-- Each dead pair is `01`. Two such pairs restore the state, so the
state at the first live pair tells whether the deletion count is even. -/
theorem crossDead {b : ℤ} : ∀ (d : ℕ) (l r : List Pr) {c : GCfg (Fin 61)},
    Rq (zc (if decBit d then .F2a1 else .F2a0) b (List.replicate d fuelP ++ l) r false) c →
    Rq (zc .F2a1 b l (List.replicate d fuelP ++ r) false) c
  | 0, _, _, _, k => k
  | 1, l, r, c, k => by
    simp only [List.replicate_one, List.singleton_append] at k ⊢
    stp; stp; exact k
  | d + 2, l, r, c, k => by
    have he : decBit (d + 2) = decBit d := by simp [decBit]
    simp only [List.replicate_succ, List.cons_append]
    stp; stp; stp; stp
    exact crossDead d _ _ (by simpa [he, List.replicate_succ'] using k)

theorem crossApp {b : ℤ} (com : List Bool) (d : ℕ) (l r : List Pr) {c : GCfg (Fin 61)}
    (k : Rq (zc (if decBit d then .F2a1 else .F2a0) b
      ((com.map rP ++ rP false :: List.replicate d fuelP).reverse ++ l) r false) c) :
    Rq (zc .F1a0 b l ((com.map rP ++ rP false :: List.replicate d fuelP) ++ r) false) c := by
  rw [List.append_assoc, List.cons_append]
  exact crossCommitted com .F1a0 _ _ (.inl rfl) (crossDead d _ _ (by simpa using k))

end Sub
end BBB
