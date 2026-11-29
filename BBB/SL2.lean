import BBB.Arith

/-!
# Structured counter language, version 2 (cheaper primitives, fewer scratch registers)

Compared to `SL.lean`: destructive moves `mv x y` (`x += y, y := 0`) and `mv2 x y`
(`x += 2y, y := 0`), a destructive test `ifzD x s t` (`x := 0` before the else branch),
and a single shared temporary `S` (used by `add` and by the `ifz` copy). The `ifz` flags
at nesting depth `d` are `S + 1 + 2d` and `S + 2 + 2d`.
-/

namespace BBB

inductive St where
  | inc (x : ℕ)
  | nop
  | dec (x : ℕ)
  | clr (x : ℕ)
  | add (x y : ℕ)
  | mv (x y : ℕ)
  | mv2 (x y : ℕ)
  | seq (s t : St)
  | rep (x : ℕ) (b : St)
  | ifz (x : ℕ) (s t : St)
  | ifzD (x : ℕ) (s t : St)
  deriving DecidableEq

namespace St

open NProg Function

abbrev Regs := ℕ → ℕ

def sem : St → Regs → Regs
  | .inc x, r => update r x (r x + 1)
  | .nop, r => r
  | .dec x, r => update r x (r x - 1)
  | .clr x, r => update r x 0
  | .add x y, r => update r x (r x + r y)
  | .mv x y, r => update (update r y 0) x (r x + r y)
  | .mv2 x y, r => update (update r y 0) x (r x + 2 * r y)
  | .seq s t, r => sem t (sem s r)
  | .rep x b, r => (fun r' => sem b (update r' x (r' x - 1)))^[r x] r
  | .ifz x s t, r => if r x = 0 then sem s r else sem t r
  | .ifzD x s t, r => if r x = 0 then sem s r else sem t (update r x 0)

def W : St → ℕ → Prop
  | .inc x, z => z = x
  | .nop, _ => False
  | .dec x, z => z = x
  | .clr x, z => z = x
  | .add x y, z => z = x ∨ z = y
  | .mv x y, z => z = x ∨ z = y
  | .mv2 x y, z => z = x ∨ z = y
  | .seq s t, z => s.W z ∨ t.W z
  | .rep x b, z => z = x ∨ b.W z
  | .ifz x s t, z => z = x ∨ s.W z ∨ t.W z
  | .ifzD x s t, z => z = x ∨ s.W z ∨ t.W z

def Ok (S : ℕ) : St → Prop
  | .inc x => x < S
  | .nop => True
  | .dec x => x < S
  | .clr x => x < S
  | .add x y => x < S ∧ y < S ∧ x ≠ y
  | .mv x y => x < S ∧ y < S ∧ x ≠ y
  | .mv2 x y => x < S ∧ y < S ∧ x ≠ y
  | .seq s t => s.Ok S ∧ t.Ok S
  | .rep x b => x < S ∧ b.Ok S ∧ ¬ b.W x
  | .ifz x s t => x < S ∧ s.Ok S ∧ t.Ok S
  | .ifzD x s t => x < S ∧ s.Ok S ∧ t.Ok S ∧ ¬ t.W x

def comp (S : ℕ) : ℕ → St → NProg
  | _, .inc x => .inc x
  | _, .nop => .seq (.inc S) (.dec S)
  | _, .dec x => .dec x
  | _, .clr x => NProg.clr x
  | _, .add x y => copy y x S
  | _, .mv x y => addTo y x []
  | _, .mv2 x y => addTo y x [x]
  | d, .seq s t => .seq (comp S d s) (comp S d t)
  | d, .rep x b => .loop x (.seq (.dec x) (comp S d b))
  | d, .ifz x s t => .seq (copy x (S + 1) S)
      (NProg.ite (S + 1) (S + 2) (comp S d t) (comp S d s))
  | d, .ifzD x s t => NProg.ite x (S + 2) (comp S d t) (comp S d s)

def depth : St → ℕ
  | .seq s t => max (depth s) (depth t)
  | .rep _ b => depth b
  | .ifz _ s t => max (depth s) (depth t) + 1
  | .ifzD _ s t => max (depth s) (depth t) + 1
  | _ => 0

/-! ## Frame properties -/

theorem sem_frame : ∀ (s : St) (r : Regs) (z : ℕ), ¬ s.W z → sem s r z = r z
  | .inc x, r, z, h => update_of_ne h _ _
  | .nop, r, z, h => rfl
  | .dec x, r, z, h => update_of_ne h _ _
  | .clr x, r, z, h => update_of_ne h _ _
  | .add x _, r, z, h => by simp only [W, not_or] at h; exact update_of_ne h.1 _ _
  | .mv x y, r, z, h => by
    simp only [W, not_or] at h; simp only [sem]; rw [update_of_ne h.1, update_of_ne h.2]
  | .mv2 x y, r, z, h => by
    simp only [W, not_or] at h; simp only [sem]; rw [update_of_ne h.1, update_of_ne h.2]
  | .seq s t, r, z, h => by
    simp only [W, not_or] at h; simp only [sem]; rw [sem_frame t _ z h.2, sem_frame s r z h.1]
  | .rep x b, r, z, h => by
    simp only [W, not_or] at h
    simp only [sem]
    generalize r x = m
    induction m generalizing r with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, ih, sem_frame b _ z h.2, update_of_ne h.1]
  | .ifz x s t, r, z, h => by
    simp only [W, not_or] at h; simp only [sem]
    split_ifs
    · exact sem_frame s r z h.2.1
    · exact sem_frame t r z h.2.2
  | .ifzD x s t, r, z, h => by
    simp only [W, not_or] at h; simp only [sem]
    split_ifs
    · exact sem_frame s r z h.2.1
    · rw [sem_frame t _ z h.2.2, update_of_ne h.1]

theorem W_lt {S : ℕ} : ∀ {s : St}, s.Ok S → ∀ {z}, s.W z → z < S
  | .inc _x, h, _z, hz => hz ▸ h
  | .nop, _h, _z, hz => hz.elim
  | .dec _x, h, _z, hz => hz ▸ h
  | .clr _x, h, _z, hz => hz ▸ h
  | .add _x _, h, _z, hz => hz.elim (fun e => e ▸ h.1) (fun e => e ▸ h.2.1)
  | .mv _x _y, h, _z, hz => hz.elim (fun e => e ▸ h.1) (fun e => e ▸ h.2.1)
  | .mv2 _x _y, h, _z, hz => hz.elim (fun e => e ▸ h.1) (fun e => e ▸ h.2.1)
  | .seq _s _t, h, _z, hz => hz.elim (W_lt h.1) (W_lt h.2)
  | .rep _x _b, h, _z, hz => hz.elim (fun e => e ▸ h.1) (W_lt h.2.1)
  | .ifz _x _s _t, h, _z, hz => hz.elim (fun e => e ▸ h.1) (fun h' => h'.elim (W_lt h.2.1) (W_lt h.2.2))
  | .ifzD _x _s _t, h, _z, hz => hz.elim (fun e => e ▸ h.1) (fun h' => h'.elim (W_lt h.2.1) (W_lt h.2.2.1))

theorem sem_hi {S : ℕ} {s : St} (h : s.Ok S) (r : Regs) {z : ℕ} (hz : S ≤ z) :
    sem s r z = r z :=
  sem_frame s r z fun hw => absurd (W_lt h hw) (by omega)

/-! ## Compiler correctness -/

/-- All registers `≥ S` (temporary and flags) are zero. -/
def Clear (S : ℕ) (_d : ℕ) (r : Regs) : Prop := ∀ z, S ≤ z → r z = 0

theorem Clear.of_sem {S d : ℕ} {s : St} (hs : s.Ok S) {r : Regs} (h : Clear S d r) :
    Clear S d (sem s r) := fun z hz => by rw [sem_hi hs r hz]; exact h z hz

theorem ecast {p : NProg} {r r1 r2 : Regs} (h : p.Eval r r1) (e : r1 = r2) : p.Eval r r2 := e ▸ h

/-- `ite` with semantic side conditions (then-branch). -/
theorem ite_pos' {f g : ℕ} {p q : NProg} (hfg : f ≠ g) {r r1 : Regs} (hrf : r f ≠ 0)
    (hrg : r g = 0) (hp : p.Eval (update r f 0) r1) (h1f : r1 f = 0) (h1g : r1 g = 0) :
    (NProg.ite f g p q).Eval r r1 := by
  refine .seq (.inc g r) (.seq ?_ (.loopZ h1g))
  refine .loopS (by rw [update_of_ne hfg]; exact hrf) (.seq (clr_eval f _ _ rfl)
    (.seq (.dec g _) (ecast (r1 := r1) ?_ rfl))) (.loopZ h1f)
  convert hp using 1
  funext z
  simp only [update_apply]
  split_ifs <;> subst_vars <;> simp_all

/-- `ite` with semantic side conditions (else-branch). -/
theorem ite_neg' {f g : ℕ} {p q : NProg} (hfg : f ≠ g) {r r2 : Regs} (hrf : r f = 0)
    (hrg : r g = 0) (hq : q.Eval r r2) (h2g : r2 g = 0) : (NProg.ite f g p q).Eval r r2 := by
  refine .seq (.inc g r) (.seq (.loopZ (by rw [update_of_ne hfg]; exact hrf)) ?_)
  refine .loopS (by simp) (.seq (.dec g _) ?_) (.loopZ h2g)
  convert hq using 1
  funext z; simp only [update_apply]; split_ifs <;> subst_vars <;> simp_all

theorem comp_eval {S : ℕ} : ∀ (s : St) (d : ℕ) (r : Regs), s.Ok S → Clear S d r →
    (comp S d s).Eval r (sem s r)
  | .inc x, d, r, _, _ => Eval.inc x r
  | .nop, d, r, _, _ => ecast (.seq (Eval.inc S r) (Eval.dec S _)) (by simp [sem])
  | .dec x, d, r, _, _ => Eval.dec x r
  | .clr x, d, r, _, _ => NProg.clr_eval x _ r rfl
  | .add x y, d, r, h, hc => by
    obtain ⟨hx, hy, hxy⟩ := h
    exact copy_eval (Ne.symm hxy) (by omega) (by omega) r (hc S le_rfl)
  | .mv x y, d, r, h, hc => by
    obtain ⟨hx, hy, hxy⟩ := h
    refine ecast (addTo_eval y x [] (by simp; omega) _ r rfl) ?_
    funext z; simp only [addToSpec, sem, update_apply, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> subst_vars <;> omega
  | .mv2 x y, d, r, h, hc => by
    obtain ⟨hx, hy, hxy⟩ := h
    refine ecast (addTo_eval y x [x] (by simp; omega) _ r rfl) ?_
    funext z; simp only [addToSpec, sem, update_apply, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> subst_vars <;> omega
  | .seq s t, d, r, h, hc => .seq (comp_eval s d r h.1 hc) (comp_eval t d _ h.2 (hc.of_sem h.1))
  | .rep x b, d, r, h, hc => by
    obtain ⟨hx, hb, hbx⟩ := h
    show (NProg.loop x (.seq (.dec x) (comp S d b))).Eval r
      ((fun r' => sem b (update r' x (r' x - 1)))^[r x] r)
    generalize hm : r x = m
    induction m generalizing r with
    | zero => exact .loopZ hm
    | succ m ih =>
      have hc1 : Clear S d (update r x (r x - 1)) := fun z hz => by
        rw [update_of_ne (by omega)]; exact hc z hz
      have e1 := comp_eval b d _ hb hc1
      set r1 := sem b (update r x (r x - 1))
      have hr1 : r1 x = m := by
        simp only [r1]; rw [sem_frame b _ x hbx]; simp; omega
      refine .loopS (by omega) (.seq (Eval.dec x r) e1) ?_
      rw [Function.iterate_succ_apply]
      exact ih r1 (hc1.of_sem hb) hr1
  | .ifz x s t, d, r, h, hc => by
    obtain ⟨hx, hs, ht⟩ := h
    have hf : r (S + 1) = 0 := hc _ (by omega)
    have hg : r (S + 2) = 0 := hc _ (by omega)
    have e1 := copy_eval (i := x) (j := S + 1) (t := S) (by omega) (by omega) (by omega) r
      (hc S le_rfl)
    rw [hf, zero_add] at e1
    refine .seq e1 ?_
    simp only [sem]
    by_cases h0 : r x = 0
    · rw [ite_eq_left h0]
      have er : update r (S + 1) (r x) = r := by rw [h0, ← hf]; exact update_eq_self _ _
      rw [er]
      exact ite_neg' (by omega) hf hg (comp_eval s d r hs hc) (by rw [sem_hi hs r (by omega)]; exact hg)
    · rw [ite_eq_right h0]
      have er : update (update r (S + 1) (r x)) (S + 1) 0 = r := by
        rw [update_idem, ← hf]; exact update_eq_self _ _
      refine ite_pos' (by omega) (by simp [h0]) (by rw [update_of_ne (by omega)]; exact hg) ?_
        (by rw [sem_hi ht r (by omega)]; exact hf) (by rw [sem_hi ht r (by omega)]; exact hg)
      rw [er]; exact comp_eval t d r ht hc
  | .ifzD x s t, d, r, h, hc => by
    obtain ⟨hx, hs, ht, htx⟩ := h
    have hg : r (S + 2) = 0 := hc _ (by omega)
    simp only [sem]
    by_cases h0 : r x = 0
    · rw [ite_eq_left h0]
      exact ite_neg' (by omega) h0 hg (comp_eval s d r hs hc) (by rw [sem_hi hs r (by omega)]; exact hg)
    · rw [ite_eq_right h0]
      have hc2 : Clear S d (update r x 0) := fun z hz => by
        rw [update_of_ne (by omega)]; exact hc z hz
      exact ite_pos' (by omega) h0 hg (comp_eval t d _ ht hc2)
        (by rw [sem_frame t _ x htx]; simp)
        (by rw [sem_hi ht _ (by omega), update_of_ne (by omega)]; exact hg)

theorem bmono {p : NProg} {R R' : ℕ} (h : p.Bounded R) (hR : R ≤ R') : p.Bounded R' := by
  induction p with
  | inc i => exact lt_of_lt_of_le h hR
  | dec i => exact lt_of_lt_of_le h hR
  | seq p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | loop i b ih => exact ⟨lt_of_lt_of_le h.1 hR, ih h.2⟩

theorem comp_bounded {S : ℕ} : ∀ (s : St) (d : ℕ), s.Ok S → (comp S d s).Bounded (S + 3)
  | .inc x, d, h => by simp only [comp, Bounded]; have : x < S := h; omega
  | .nop, d, h => by simp only [comp, Bounded]; omega
  | .dec x, d, h => by simp only [comp, Bounded]; have : x < S := h; omega
  | .clr x, d, h => by simp only [comp, NProg.clr, Bounded]; have : x < S := h; omega
  | .add x y, d, h => by
    obtain ⟨hx, hy, -⟩ := h; simp only [comp, copy, addTo, incs, Bounded]; omega
  | .mv x y, d, h => by
    obtain ⟨hx, hy, -⟩ := h; simp only [comp, addTo, incs, Bounded]; omega
  | .mv2 x y, d, h => by
    obtain ⟨hx, hy, -⟩ := h; simp only [comp, addTo, incs, Bounded]; omega
  | .seq s t, d, h => ⟨comp_bounded s d h.1, comp_bounded t d h.2⟩
  | .rep x b, d, h => ⟨by have := h.1; omega, by simp only [Bounded]; exact ⟨by have := h.1; omega,
      comp_bounded b d h.2.1⟩⟩
  | .ifz x s t, d, h => by
    obtain ⟨hx, hs, ht⟩ := h
    have h1 := comp_bounded s d hs
    have h2 := comp_bounded t d ht
    simp only [comp, copy, addTo, incs, NProg.ite, NProg.clr, Bounded]
    exact ⟨⟨⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩, by omega,
      ⟨by omega, ⟨by omega, by omega⟩, by omega, h2⟩, by omega, by omega, h1⟩
  | .ifzD x s t, d, h => by
    obtain ⟨hx, hs, ht, -⟩ := h
    have h1 := comp_bounded s d hs
    have h2 := comp_bounded t d ht
    simp only [comp, NProg.ite, NProg.clr, Bounded]
    exact ⟨by omega, ⟨by omega, ⟨by omega, by omega⟩, by omega, h2⟩, by omega, by omega, h1⟩

/-! ## Boolean checkers (kernel-reducible) -/

def wB : St → ℕ → Bool
  | .inc x, z => z == x
  | .nop, _ => false
  | .dec x, z => z == x
  | .clr x, z => z == x
  | .add x y, z => z == x || z == y
  | .mv x y, z => z == x || z == y
  | .mv2 x y, z => z == x || z == y
  | .seq s t, z => wB s z || wB t z
  | .rep x b, z => z == x || wB b z
  | .ifz x s t, z => z == x || wB s z || wB t z
  | .ifzD x s t, z => z == x || wB s z || wB t z

theorem W_of_wB : ∀ {s : St} {z : ℕ}, s.W z → wB s z = true
  | .inc x, z, h => by simp [W, wB] at *; exact h
  | .nop, z, h => h.elim
  | .dec x, z, h => by simp [W, wB] at *; exact h
  | .clr x, z, h => by simp [W, wB] at *; exact h
  | .add x y, z, h => by simp [W, wB] at *; exact h
  | .mv x y, z, h => by simp [W, wB] at *; exact h
  | .mv2 x y, z, h => by simp [W, wB] at *; exact h
  | .seq s t, z, h => by
    simp only [W] at h; simp only [wB, Bool.or_eq_true]; exact h.imp W_of_wB W_of_wB
  | .rep x b, z, h => by
    simp only [W] at h; simp only [wB, Bool.or_eq_true, beq_iff_eq]; exact h.imp id W_of_wB
  | .ifz x s t, z, h => by
    simp only [W] at h; simp only [wB, Bool.or_eq_true, beq_iff_eq]
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (W_of_wB h))
    · exact Or.inr (W_of_wB h)
  | .ifzD x s t, z, h => by
    simp only [W] at h; simp only [wB, Bool.or_eq_true, beq_iff_eq]
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (W_of_wB h))
    · exact Or.inr (W_of_wB h)

def okB (S : ℕ) : St → Bool
  | .inc x => decide (x < S)
  | .nop => true
  | .dec x => decide (x < S)
  | .clr x => decide (x < S)
  | .add x y => decide (x < S) && decide (y < S) && !(x == y)
  | .mv x y => decide (x < S) && decide (y < S) && !(x == y)
  | .mv2 x y => decide (x < S) && decide (y < S) && !(x == y)
  | .seq s t => okB S s && okB S t
  | .rep x b => decide (x < S) && okB S b && !(wB b x)
  | .ifz x s t => decide (x < S) && okB S s && okB S t
  | .ifzD x s t => decide (x < S) && okB S s && okB S t && !(wB t x)

theorem Ok_of_okB {S : ℕ} : ∀ {s : St}, okB S s = true → s.Ok S
  | .inc x, h => by simpa [okB, Ok] using h
  | .nop, _ => trivial
  | .dec x, h => by simpa [okB, Ok] using h
  | .clr x, h => by simpa [okB, Ok] using h
  | .add x y, h => by simp [okB, Ok] at h ⊢; omega
  | .mv x y, h => by simp [okB, Ok] at h ⊢; omega
  | .mv2 x y, h => by simp [okB, Ok] at h ⊢; omega
  | .seq s t, h => by
    simp only [okB, Bool.and_eq_true] at h; exact ⟨Ok_of_okB h.1, Ok_of_okB h.2⟩
  | .rep x b, h => by
    simp only [okB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact ⟨h.1.1, Ok_of_okB h.1.2, fun hw => by rw [W_of_wB hw] at h; exact absurd h.2 (by simp)⟩
  | .ifz x s t, h => by
    simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, Ok_of_okB h.1.2, Ok_of_okB h.2⟩
  | .ifzD x s t, h => by
    simp only [okB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact ⟨h.1.1.1, Ok_of_okB h.1.1.2, Ok_of_okB h.1.2,
      fun hw => by rw [W_of_wB hw] at h; exact absurd h.2 (by simp)⟩

end St

end BBB
