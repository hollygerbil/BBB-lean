import BBB.SubFail

/-! # Placement and the failure walk -/

namespace BBB.Sub

/-- The beep state is visited on the way from `a` to `c`. -/
def Bp (a c : GCfg (Fin 49)) : Prop := ∃ x, Rq a x ∧ x.state = some qb ∧ Ra x c

theorem zc_state (q : Q) (b : ℤ) (l r : List Pr) (s : Bool) :
    (zc q b l r s).state = some (φ q) := by
  cases s
  · rw [zc_f]
  · rw [zc_t]

theorem Rq.bp {a x c : GCfg (Fin 49)} (h : Rq a x) (h' : Bp x c) : Bp a c := by
  obtain ⟨y, h1, h2, h3⟩ := h'
  exact ⟨y, h.trans h1, h2, h3⟩

local macro "beepStep" : tactic => `(tactic| first
  | refine Ra.trans ⟨1, _, sFR (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sFL (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sVR (by rfl) rfl⟩ ?_
  | refine Ra.trans ⟨1, _, sVL (by rfl)⟩ ?_)

theorem Bp.ra {a c : GCfg (Fin 49)} (h : Bp a c) : Ra a c := by
  obtain ⟨x, h, -, k⟩ := h
  exact h.ra.trans k


/-- The rightward sweep flips each value, then adds a new pair. -/
theorem sweepAW (l : List Pr) (b : ℤ) (h : ∀ q ∈ l, q ≠ blank) :
    ∀ (xs : List Bool), Rq (zc .AW b l (xs.map uP) false)
      (K (l.length + xs.length + 2) (b - 4)) := by
  intro xs
  induction xs generalizing l with
  | nil =>
    rw [List.map_nil, zc_blank]
    stp; stp
    rw [zc_blank]
    stp
    change Rq (zc .BQ b l ([Sp] ++ [(false,false)]) true) _
    rw [zc_blank2]
    exact resetBQ l b Sp 0 (by decide) h
  | cons x xs ih =>
    have ha : ∀ q ∈ uP (!x) :: l, q ≠ blank := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | ht
      · simp [blank]
      · exact h q ht
    have hs := ih (uP (!x) :: l) ha
    rw [List.length_cons, show l.length + 1 + xs.length = l.length + (xs.length+1) by omega] at hs
    cases x <;> stp <;> stp <;> exact hs

/-- A zero flag is read on every spent pair and on every processed
command. The first one flag belongs to the terminating delete. -/
private theorem markFailed (l : List Pr) (b : ℤ) (h : ∀ q ∈ l, q ≠ blank) :
    ∀ (xs : List Bool) (x : Bool) (r : List Bool),
      Ra (zc .y b (xs.map rP ++ uP false :: l) (rP x :: r.map uP) false)
        (K (xs.length + l.length + r.length + 4) (b - 4))
  | [], x, r => by
    beepStep; beepStep; beepStep; beepStep
    have hs := sweepAW (Sp :: l) b (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | ht
      · decide
      · exact h q ht) (x :: r)
    rw [List.length_cons, List.length_cons, show l.length + 1 + (r.length + 1) + 2 =
      ([] : List Bool).length + l.length + r.length + 4 by simp; omega] at hs
    exact hs.ra
  | a :: xs, x, r => by
    have hs := markFailed l b h xs a (x :: r)
    rw [List.length_cons, show xs.length + l.length + (r.length + 1) + 4 =
      xs.length + 1 + l.length + r.length + 4 by omega] at hs
    cases a <;> beepStep <;> beepStep <;> exact hs

theorem failD (xs : List Bool) (l : List Pr) (b : ℤ) (h : ∀ q ∈ l, q ≠ blank) :
    Bp (zc .D b (xs.map rP ++ uP false :: l) [] true)
      (K (xs.length + l.length + 4) (b - 4)) := by
  rw [zc_blank]
  refine ⟨zc .y b (xs.map rP ++ uP false :: l) [fuelP] false, ?_, zc_state _ _ _ _ _, ?_⟩
  · stp; exact Rq.refl _
  exact markFailed l b h xs true []


/-! ## Next placement -/

/-- Reuse a committed record. The machine sets the spent prefix and
the boundary to 11, restores the command flags, and finds the left
delimiter. It enters state Z1 on its value. -/
private theorem toLeft (A : List Pr) (rd ur : List Bool) (v : Bool)
    (n : ℕ) (x : Bool) (r : List Pr) (b : ℤ) :
    Rq (zc .D b (List.replicate n fuelP ++ blank :: (rd.map rP ++
      uP v :: (ur.map uP ++ fuelP :: A))) (fuelP :: rP x :: r) true)
    (zc .Z1 b A (fuelP :: ((rd ++ v :: ur).reverse.map uP ++
      List.replicate (n+1) Sp ++ blank :: uP x :: r)) true) := by
  stp; stp; stp
  refine kL (Xv := .H) (X := fun _ => .HD) (fun _ => Sp) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp
  refine kL (Xv := .J) (X := fun _ => .K) (fun p => uP p.2) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp
  refine kL (Xv := .L) (X := fun _ => .M) id (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp; stp
  exact Rq.fin rfl (by
    simp [blank, List.map_reverse, Function.comp_def, List.replicate_succ',
      List.append_assoc, rep_cons])

theorem placed (flag : Bool) (c : ℕ) (P rd ur : List Bool) (v : Bool)
    (n : ℕ) (x : Bool) (F : ℕ) (b : ℤ)
    (hp : P.reverse.map Bool.not ++ [false] = rd ++ v :: ur) :
    Rq (zc .D b (List.replicate n fuelP ++ blank :: (rd.map rP ++
      uP v :: (ur.map uP ++ fuelP :: leftPart flag c)))
      (fuelP :: rP x :: List.replicate F fuelP) true)
      (ready flag c (P ++ List.replicate (n+1) false) x F b) := by
  refine (toLeft _ rd ur v n x _ b).trans ?_
  rw [← hp]
  simp only [List.reverse_append, List.reverse_singleton,
    List.map_reverse, List.reverse_reverse, List.map_cons, List.append_assoc, List.cons_append]
  stp; stp; stp
  unfold ready
  exact Rq.fin rfl (by simp [List.append_assoc])

end BBB.Sub
