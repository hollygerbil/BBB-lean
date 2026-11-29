import BBB.Arith

/-!
# A structured counter language with total semantics

`Stmt` has `inc`, `dec`, `clr`, `add x y` (`x += y`), sequencing, bounded repetition
`rep x b` (run `b` `r x` times, consuming `x`) and `ifz x s t`. Because all loops are
bounded, the semantics `sem` is a total function on register files, so programs can be
reasoned about as ordinary Lean functions.

`comp S d s : NProg` compiles a statement whose registers are `< S`, using scratch
registers `S + 3d, S + 3d + 1, S + 3d + 2` at `ifz`-nesting depth `d`.
`comp_eval`: if all registers `≥ S + 3d` are zero, `comp S d s` evaluates to `sem s`.
-/

namespace BBB

inductive Stmt where
  | inc (x : ℕ)
  | dec (x : ℕ)
  | clr (x : ℕ)
  | add (x y : ℕ)
  | seq (s t : Stmt)
  | rep (x : ℕ) (b : Stmt)
  | ifz (x : ℕ) (s t : Stmt)
  deriving DecidableEq

namespace Stmt

open NProg

abbrev Regs := ℕ → ℕ

/-- Total semantics. -/
def sem : Stmt → Regs → Regs
  | .inc x, r => Function.update r x (r x + 1)
  | .dec x, r => Function.update r x (r x - 1)
  | .clr x, r => Function.update r x 0
  | .add x y, r => Function.update r x (r x + r y)
  | .seq s t, r => sem t (sem s r)
  | .rep x b, r => (fun r' => sem b (Function.update r' x (r' x - 1)))^[r x] r
  | .ifz x s t, r => if r x = 0 then sem s r else sem t r

/-- Registers written by a statement. -/
def W : Stmt → ℕ → Prop
  | .inc x, z => z = x
  | .dec x, z => z = x
  | .clr x, z => z = x
  | .add x _, z => z = x
  | .seq s t, z => s.W z ∨ t.W z
  | .rep x b, z => z = x ∨ b.W z
  | .ifz _ s t, z => s.W z ∨ t.W z

instance : ∀ (s : Stmt) (z : ℕ), Decidable (s.W z)
  | .inc x, z => inferInstanceAs (Decidable (z = x))
  | .dec x, z => inferInstanceAs (Decidable (z = x))
  | .clr x, z => inferInstanceAs (Decidable (z = x))
  | .add x _, z => inferInstanceAs (Decidable (z = x))
  | .seq s t, z => have := inst s z; have := inst t z; inferInstanceAs (Decidable (_ ∨ _))
  | .rep x b, z => have := inst b z; inferInstanceAs (Decidable (_ ∨ _))
  | .ifz _ s t, z => have := inst s z; have := inst t z; inferInstanceAs (Decidable (_ ∨ _))
where inst := fun s z => (instDecidableW s z : Decidable (W s z))

/-- Well-formedness w.r.t. `S` user registers. -/
def Ok (S : ℕ) : Stmt → Prop
  | .inc x => x < S
  | .dec x => x < S
  | .clr x => x < S
  | .add x y => x < S ∧ y < S ∧ x ≠ y
  | .seq s t => s.Ok S ∧ t.Ok S
  | .rep x b => x < S ∧ b.Ok S ∧ ¬ b.W x
  | .ifz x s t => x < S ∧ s.Ok S ∧ t.Ok S

instance (S : ℕ) : ∀ s : Stmt, Decidable (s.Ok S)
  | .inc x => inferInstanceAs (Decidable (x < S))
  | .dec x => inferInstanceAs (Decidable (x < S))
  | .clr x => inferInstanceAs (Decidable (x < S))
  | .add x y => inferInstanceAs (Decidable (_ ∧ _))
  | .seq s t => have := inst s; have := inst t; inferInstanceAs (Decidable (_ ∧ _))
  | .rep x b => have := inst b; inferInstanceAs (Decidable (_ ∧ _))
  | .ifz x s t => have := inst s; have := inst t; inferInstanceAs (Decidable (_ ∧ _))
where inst := fun s => (instDecidableOk S s : Decidable (Ok S s))

/-- Compilation to counter programs. -/
def comp (S : ℕ) : ℕ → Stmt → NProg
  | _, .inc x => .inc x
  | _, .dec x => .dec x
  | _, .clr x => NProg.clr x
  | d, .add x y => copy y x (S + 3 * d + 2)
  | d, .seq s t => .seq (comp S d s) (comp S d t)
  | d, .rep x b => .loop x (.seq (.dec x) (comp S d b))
  | d, .ifz x s t => .seq (copy x (S + 3 * d) (S + 3 * d + 2))
      (NProg.ite (S + 3 * d) (S + 3 * d + 1) (comp S (d + 1) t) (comp S (d + 1) s))

/-! ## Frame properties -/

theorem sem_frame : ∀ (s : Stmt) (r : Regs) (z : ℕ), ¬ s.W z → sem s r z = r z
  | .inc x, r, z, h => Function.update_of_ne h _ _
  | .dec x, r, z, h => Function.update_of_ne h _ _
  | .clr x, r, z, h => Function.update_of_ne h _ _
  | .add x _, r, z, h => Function.update_of_ne h _ _
  | .seq s t, r, z, h => by
    simp only [W, not_or] at h; simp only [sem]; rw [sem_frame t _ z h.2, sem_frame s r z h.1]
  | .rep x b, r, z, h => by
    simp only [W, not_or] at h
    simp only [sem]
    generalize r x = m
    induction m generalizing r with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, ih, sem_frame b _ z h.2, Function.update_of_ne h.1]
  | .ifz x s t, r, z, h => by
    simp only [W, not_or] at h; simp only [sem]
    split_ifs
    · exact sem_frame s r z h.1
    · exact sem_frame t r z h.2

theorem W_lt {S : ℕ} : ∀ {s : Stmt}, s.Ok S → ∀ {z}, s.W z → z < S
  | .inc _x, h, _z, hz => hz ▸ h
  | .dec _x, h, _z, hz => hz ▸ h
  | .clr _x, h, _z, hz => hz ▸ h
  | .add _x _, h, _z, hz => hz ▸ h.1
  | .seq _s _t, h, _z, hz => hz.elim (W_lt h.1) (W_lt h.2)
  | .rep _x _b, h, _z, hz => hz.elim (fun e => e ▸ h.1) (W_lt h.2.1)
  | .ifz _x _s _t, h, _z, hz => hz.elim (W_lt h.2.1) (W_lt h.2.2)

theorem sem_hi {S : ℕ} {s : Stmt} (h : s.Ok S) (r : Regs) {z : ℕ} (hz : S ≤ z) :
    sem s r z = r z :=
  sem_frame s r z fun hw => absurd (W_lt h hw) (by omega)

theorem writes_comp {S : ℕ} : ∀ {d : ℕ} {s : Stmt}, s.Ok S → ∀ {z}, (comp S d s).Writes z →
    z < S ∨ S + 3 * d ≤ z
  | d, .inc x, h, z, hz => Or.inl (hz ▸ h)
  | d, .dec x, h, z, hz => Or.inl (hz ▸ h)
  | d, .clr x, h, z, hz => Or.inl (by simp [comp, NProg.clr, Writes] at hz; exact hz ▸ h)
  | d, .add x y, h, z, hz => by
    simp only [comp, writes_copy] at hz; rcases hz with rfl | rfl | rfl
    · exact Or.inl h.2.1
    · exact Or.inl h.1
    · exact Or.inr (by omega)
  | d, .seq s t, h, z, hz => hz.elim (writes_comp h.1) (writes_comp h.2)
  | d, .rep x b, h, z, hz => by
    simp only [comp, Writes] at hz
    rcases hz with rfl | hz
    · exact Or.inl h.1
    · exact writes_comp h.2.1 hz
  | d, .ifz x s t, h, z, hz => by
    simp only [comp, Writes, NProg.ite, NProg.clr, writes_copy] at hz
    rcases hz with (rfl | rfl | rfl) | (rfl | ((rfl | rfl | hz) | (rfl | hz)))
    · exact Or.inl h.1
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · rcases writes_comp (d := d + 1) h.2.2 hz with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · rcases writes_comp (d := d + 1) h.2.1 hz with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by omega)

/-! ## Compiler correctness -/

/-- Scratch registers from depth `d` on are zero. -/
def Clear (S d : ℕ) (r : Regs) : Prop := ∀ z, S + 3 * d ≤ z → r z = 0

theorem comp_eval {S : ℕ} : ∀ (s : Stmt) (d : ℕ) (r : Regs), s.Ok S → Clear S d r →
    (comp S d s).Eval r (sem s r)
  | .inc x, d, r, _, _ => Eval.inc x r
  | .dec x, d, r, _, _ => Eval.dec x r
  | .clr x, d, r, _, _ => NProg.clr_eval x _ r rfl
  | .add x y, d, r, h, hc => by
    obtain ⟨hx, hy, hxy⟩ := h
    exact copy_eval (Ne.symm hxy) (by omega) (by omega) r (hc _ (by omega))
  | .seq s t, d, r, h, hc => by
    refine .seq (comp_eval s d r h.1 hc) (comp_eval t d _ h.2 fun z hz => ?_)
    rw [sem_hi h.1 r (by omega)]; exact hc z hz
  | .rep x b, d, r, h, hc => by
    obtain ⟨hx, hb, hbx⟩ := h
    show (NProg.loop x (.seq (.dec x) (comp S d b))).Eval r
      ((fun r' => sem b (Function.update r' x (r' x - 1)))^[r x] r)
    generalize hm : r x = m
    induction m generalizing r with
    | zero => exact .loopZ hm
    | succ m ih =>
      have hc1 : Clear S d (Function.update r x (r x - 1)) := fun z hz => by
        rw [Function.update_of_ne (by omega)]; exact hc z hz
      have e1 := comp_eval b d _ hb hc1
      set r1 := sem b (Function.update r x (r x - 1))
      have hr1 : r1 x = m := by
        simp only [r1]; rw [sem_frame b _ x hbx]; simp; omega
      have hc2 : Clear S d r1 := fun z hz => by
        simp only [r1]; rw [sem_hi hb _ (by omega)]; exact hc1 z hz
      refine .loopS (by omega) (.seq (Eval.dec x r) e1) ?_
      rw [Function.iterate_succ_apply]
      exact ih r1 hc2 hr1
  | .ifz x s t, d, r, h, hc => by
    obtain ⟨hx, hs, ht⟩ := h
    have hf : r (S + 3 * d) = 0 := hc _ (by omega)
    have hg : r (S + 3 * d + 1) = 0 := hc _ (by omega)
    have ht0 : r (S + 3 * d + 2) = 0 := hc _ (by omega)
    have e1 := copy_eval (i := x) (j := S + 3 * d) (t := S + 3 * d + 2) (by omega) (by omega)
      (by omega) r ht0
    rw [hf, zero_add] at e1
    set r' := Function.update r (S + 3 * d) (r x)
    have hc' : Clear S (d + 1) r := fun z hz => hc z (by omega)
    have nwf : ∀ (u : Stmt), u.Ok S → ¬ (comp S (d + 1) u).Writes (S + 3 * d) := fun u hu hw => by
      rcases writes_comp hu hw with h1 | h1 <;> omega
    have nwg : ∀ (u : Stmt), u.Ok S → ¬ (comp S (d + 1) u).Writes (S + 3 * d + 1) :=
      fun u hu hw => by rcases writes_comp hu hw with h1 | h1 <;> omega
    refine .seq e1 ?_
    simp only [sem]
    by_cases h0 : r x = 0
    · rw [ite_eq_left h0]
      have er : r' = r := by
        simp only [r', h0]; rw [← hf]; exact Function.update_eq_self _ _
      rw [er]
      exact ite_eval_neg (by omega) (nwg s hs) hf hg (comp_eval s (d + 1) r hs hc')
    · rw [ite_eq_right h0]
      have er : Function.update r' (S + 3 * d) 0 = r := by
        simp only [r', Function.update_idem]; rw [← hf]; exact Function.update_eq_self _ _
      refine ite_eval_pos (by omega) (nwf t ht) (nwg t ht) (by simp [r', h0]) ?_ ?_
      · simp only [r']; rw [Function.update_of_ne (by omega)]; exact hg
      · rw [er]; exact comp_eval t (d + 1) r ht hc'

/-! ## Depth and size -/

/-- `ifz`-nesting depth. -/
def depth : Stmt → ℕ
  | .seq s t => max (depth s) (depth t)
  | .rep _ b => depth b
  | .ifz _ s t => max (depth s) (depth t) + 1
  | _ => 0


theorem bmono {p : NProg} {R R' : ℕ} (h : p.Bounded R) (hR : R ≤ R') : p.Bounded R' := by
  induction p with
  | inc i => exact lt_of_lt_of_le h hR
  | dec i => exact lt_of_lt_of_le h hR
  | seq p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | loop i b ih => exact ⟨lt_of_lt_of_le h.1 hR, ih h.2⟩

theorem comp_bounded {S : ℕ} : ∀ (s : Stmt) (d : ℕ), s.Ok S →
    (comp S d s).Bounded (S + 3 * (d + depth s) + 3)
  | .inc x, d, h => by simp only [comp, Bounded]; exact by have : x < S := h; omega
  | .dec x, d, h => by simp only [comp, Bounded]; exact by have : x < S := h; omega
  | .clr x, d, h => by
    simp only [comp, NProg.clr, Bounded]; have : x < S := h; omega
  | .add x y, d, h => by
    obtain ⟨hx, hy, -⟩ := h
    simp only [comp, copy, addTo, incs, Bounded, depth]; omega
  | .seq s t, d, h => by
    have h1 := comp_bounded s d h.1
    have h2 := comp_bounded t d h.2
    exact ⟨bmono h1 (by simp only [depth]; omega), bmono h2 (by simp only [depth]; omega)⟩
  | .rep x b, d, h => by
    have h1 := comp_bounded b d h.2.1
    exact ⟨by have := h.1; omega, by simp only [Bounded]; exact ⟨by have := h.1; omega,
      bmono h1 (by simp only [depth]; omega)⟩⟩
  | .ifz x s t, d, h => by
    obtain ⟨hx, hs, ht⟩ := h
    have h1 := comp_bounded s (d + 1) hs
    have h2 := comp_bounded t (d + 1) ht
    simp only [comp, copy, addTo, incs, NProg.ite, NProg.clr, Bounded, depth]
    refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩, by omega,
      ⟨by omega, ⟨by omega, by omega⟩, by omega, bmono h2 (by omega)⟩, by omega, by omega,
      bmono h1 (by omega)⟩

/-! ## Boolean checkers (kernel-reducible) -/

def wB : Stmt → ℕ → Bool
  | .inc x, z => z == x
  | .dec x, z => z == x
  | .clr x, z => z == x
  | .add x _, z => z == x
  | .seq s t, z => wB s z || wB t z
  | .rep x b, z => z == x || wB b z
  | .ifz _ s t, z => wB s z || wB t z

theorem W_of_wB : ∀ {s : Stmt} {z : ℕ}, s.W z → wB s z = true
  | .inc x, z, h => by simp [W, wB] at *; exact h
  | .dec x, z, h => by simp [W, wB] at *; exact h
  | .clr x, z, h => by simp [W, wB] at *; exact h
  | .add x _, z, h => by simp [W, wB] at *; exact h
  | .seq s t, z, h => by
    simp only [W] at h; simp only [wB, Bool.or_eq_true]
    exact h.imp W_of_wB W_of_wB
  | .rep x b, z, h => by
    simp only [W] at h; simp only [wB, Bool.or_eq_true, beq_iff_eq]
    exact h.imp id W_of_wB
  | .ifz _ s t, z, h => by
    simp only [W] at h; simp only [wB, Bool.or_eq_true]
    exact h.imp W_of_wB W_of_wB

def okB (S : ℕ) : Stmt → Bool
  | .inc x => decide (x < S)
  | .dec x => decide (x < S)
  | .clr x => decide (x < S)
  | .add x y => decide (x < S) && decide (y < S) && !(x == y)
  | .seq s t => okB S s && okB S t
  | .rep x b => decide (x < S) && okB S b && !(wB b x)
  | .ifz x s t => decide (x < S) && okB S s && okB S t

theorem Ok_of_okB {S : ℕ} : ∀ {s : Stmt}, okB S s = true → s.Ok S
  | .inc x, h => by simpa [okB, Ok] using h
  | .dec x, h => by simpa [okB, Ok] using h
  | .clr x, h => by simpa [okB, Ok] using h
  | .add x y, h => by simp [okB, Ok] at h ⊢; omega
  | .seq s t, h => by
    simp only [okB, Bool.and_eq_true] at h; exact ⟨Ok_of_okB h.1, Ok_of_okB h.2⟩
  | .rep x b, h => by
    simp only [okB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact ⟨h.1.1, Ok_of_okB h.1.2, fun hw => by rw [W_of_wB hw] at h; exact absurd h.2 (by simp)⟩
  | .ifz x s t, h => by
    simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, Ok_of_okB h.1.2, Ok_of_okB h.2⟩

end Stmt

end BBB
