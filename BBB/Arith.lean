import BBB.NProg

/-!
# Layer 3a (cont.): arithmetic macros — comparison, multiplication, pairing

All registers named in a macro are assumed pairwise distinct; scratch registers
must be 0 on entry and are 0 on exit. Results are stated as explicit register files.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BBB
namespace NProg

/-- Close an equality of register files by case analysis on the register. -/
macro "regs_ext" : tactic =>
  `(tactic| ((try funext x); (try simp only [Function.update_apply, addToSpec, List.count_cons, List.count_nil, beq_iff_eq]); (try split_ifs) <;> (try subst_vars) <;> (try omega) <;> (try simp [*]) <;> (try omega) <;> (try ring) <;> (try simp_all)))

/-- `loop t (dec t; dec f)`: `f -= t`, `t := 0`. -/
theorem decPair_eval {t f : ℕ} (htf : t ≠ f) :
    ∀ (m : ℕ) (r : Regs), r t = m →
      (NProg.loop t (.seq (.dec t) (.dec f))).Eval r
        (Function.update (Function.update r t 0) f (r f - r t))
  | 0, r, hm => by
    have : Function.update (Function.update r t 0) f (r f - r t) = r := by regs_ext
    rw [this]; exact .loopZ hm
  | m + 1, r, hm => by
    refine .loopS (by omega) (.seq (.dec t r) (.dec f _)) ?_
    have := decPair_eval htf m _ (show (Function.update (Function.update r t (r t - 1)) f
      (Function.update r t (r t - 1) f - 1)) t = m by regs_ext)
    convert this using 1
    regs_ext

/-- `f := b - a` (truncated); so `f ≠ 0 ↔ a < b`. Scratch `f t1 t2`. -/
def ltF (a b f t1 t2 : ℕ) : NProg :=
  .seq (copy a t1 t2) (.seq (copy b f t2) (.loop t1 (.seq (.dec t1) (.dec f))))

theorem ltF_eval {a b f t1 t2 : ℕ} (_hab : a ≠ b) (haf : a ≠ f) (ha1 : a ≠ t1) (ha2 : a ≠ t2)
    (hbf : b ≠ f) (hb1 : b ≠ t1) (hb2 : b ≠ t2) (hf1 : f ≠ t1) (hf2 : f ≠ t2) (h12 : t1 ≠ t2)
    (r : Regs) (hf : r f = 0) (h1 : r t1 = 0) (h2 : r t2 = 0) :
    (ltF a b f t1 t2).Eval r (Function.update r f (r b - r a)) := by
  have e1 := copy_eval ha1 ha2 h12 r h2
  have e2 := copy_eval hbf hb2 hf2 _ (by regs_ext : Function.update r t1 (r t1 + r a) t2 = 0)
  have e3 := decPair_eval (Ne.symm hf1) _
    (Function.update (Function.update r t1 (r t1 + r a)) f
      (Function.update r t1 (r t1 + r a) f + Function.update r t1 (r t1 + r a) b)) rfl
  refine .seq e1 (.seq e2 ?_)
  convert e3 using 1
  regs_ext

theorem writes_copy {i j t x : ℕ} : (copy i j t).Writes x ↔ x = i ∨ x = j ∨ x = t := by
  simp [copy, addTo, Writes, writes_incs]; tauto

theorem writes_ltF {a b f t1 t2 x : ℕ} :
    (ltF a b f t1 t2).Writes x ↔ x = a ∨ x = b ∨ x = f ∨ x = t1 ∨ x = t2 := by
  simp [ltF, Writes, writes_copy]; tauto

/-- `loop t (dec t; copy a c s)`: `c += t * a`, `t := 0`. -/
theorem mulLoop_eval {t a c s : ℕ} (hta : t ≠ a) (htc : t ≠ c) (hts : t ≠ s) (hac : a ≠ c)
    (has : a ≠ s) (hcs : c ≠ s) :
    ∀ (m : ℕ) (r : Regs), r t = m → r s = 0 →
      (NProg.loop t (.seq (.dec t) (copy a c s))).Eval r
        (Function.update (Function.update r t 0) c (r c + r t * r a))
  | 0, r, hm, _ => by
    have : Function.update (Function.update r t 0) c (r c + r t * r a) = r := by regs_ext
    rw [this]; exact .loopZ hm
  | m + 1, r, hm, hs => by
    have hc := copy_eval hac has hcs (Function.update r t (r t - 1)) (by regs_ext)
    refine .loopS (by omega) (.seq (.dec t r) hc) ?_
    have := mulLoop_eval hta htc hts hac has hcs m (Function.update (Function.update r t (r t - 1)) c
      (Function.update r t (r t - 1) c + Function.update r t (r t - 1) a)) (by regs_ext) (by regs_ext)
    convert this using 1
    funext x; simp only [Function.update_apply]
    split_ifs <;> (try subst_vars) <;> simp_all <;> ring

/-- `c += a * b`, keeping `a, b`. Scratch `t1 t2`. -/
def mulAdd (a b c t1 t2 : ℕ) : NProg :=
  .seq (copy b t1 t2) (.loop t1 (.seq (.dec t1) (copy a c t2)))

theorem mulAdd_eval {a b c t1 t2 : ℕ} (hac : a ≠ c) (ha1 : a ≠ t1) (ha2 : a ≠ t2)
    (hbc : b ≠ c) (hb1 : b ≠ t1) (hb2 : b ≠ t2) (hc1 : c ≠ t1) (hc2 : c ≠ t2) (h12 : t1 ≠ t2)
    (r : Regs) (h1 : r t1 = 0) (h2 : r t2 = 0) :
    (mulAdd a b c t1 t2).Eval r (Function.update r c (r c + r a * r b)) := by
  have e1 := copy_eval hb1 hb2 h12 r h2
  have e2 := mulLoop_eval (Ne.symm ha1) (Ne.symm hc1) h12 hac ha2 hc2 _ _ rfl
    (by regs_ext : Function.update r t1 (r t1 + r b) t2 = 0)
  refine .seq e1 ?_
  convert e2 using 1
  funext x; simp only [Function.update_apply]
  split_ifs <;> (try subst_vars) <;> simp_all <;> ring

theorem writes_mulAdd {a b c t1 t2 x : ℕ} :
    (mulAdd a b c t1 t2).Writes x ↔ x = a ∨ x = b ∨ x = c ∨ x = t1 ∨ x = t2 := by
  simp [mulAdd, Writes, writes_copy]; tauto

/-! ## Pairing -/

theorem nw_then {a b c t1 t2 x : ℕ} (h : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ t1 ∧ x ≠ t2) :
    ¬ (NProg.seq (mulAdd b b c t1 t2) (copy a c t2)).Writes x := by
  simp only [Writes, writes_mulAdd, writes_copy]; omega

theorem nw_else {a b c t1 t2 x : ℕ} (h : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ t1 ∧ x ≠ t2) :
    ¬ (NProg.seq (mulAdd a a c t1 t2) (.seq (copy a c t2) (copy b c t2))).Writes x := by
  simp only [Writes, writes_mulAdd, writes_copy]; omega

/-- `a := Nat.pair a b`, `b := 0`. Scratch `c f g t1 t2`. -/
def pairInto (a b c f g t1 t2 : ℕ) : NProg :=
  .seq (ltF a b f t1 t2)
    (.seq (ite f g (.seq (mulAdd b b c t1 t2) (copy a c t2))
                   (.seq (mulAdd a a c t1 t2) (.seq (copy a c t2) (copy b c t2))))
      (.seq (clr a) (.seq (clr b) (addTo c a []))))

theorem pairInto_eval {a b c f g t1 t2 : ℕ}
    (hd : [a, b, c, f, g, t1, t2].Nodup) (r : Regs)
    (hc : r c = 0) (hf : r f = 0) (hg : r g = 0) (h1 : r t1 = 0) (h2 : r t2 = 0) :
    (pairInto a b c f g t1 t2).Eval r
      (Function.update (Function.update r a (Nat.pair (r a) (r b))) b 0) := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hd
  obtain ⟨⟨hab, hac, haf, hag, ha1, ha2⟩, ⟨hbc, hbf, hbg, hb1, hb2⟩, ⟨hcf, hcg, hc1, hc2⟩,
    ⟨hfg, hf1, hf2⟩, ⟨hg1, hg2⟩, h12⟩ := hd
  have eL := ltF_eval hab haf ha1 ha2 hbf hb1 hb2 hf1 hf2 h12 r hf h1 h2
  -- the tail: clear a, b, move c into a
  have tail : ∀ (s : Regs), s c = Nat.pair (r a) (r b) →
      (NProg.seq (clr a) (.seq (clr b) (addTo c a []))).Eval s
        (Function.update (Function.update (Function.update s a (Nat.pair (r a) (r b))) b 0) c 0) := by
    intro s hs
    refine .seq (clr_eval a _ _ rfl) (.seq (clr_eval b _ _ rfl) ?_)
    have := addTo_eval c a [] (by simp [Ne.symm hac]) _ (Function.update (Function.update s a 0) b 0) rfl
    convert this using 1
    regs_ext
  by_cases hlt : r a < r b
  · -- then-branch
    have eT1 := mulAdd_eval hbc hb1 hb2 hbc hb1 hb2 hc1 hc2 h12 r h1 h2
    have eT2 := copy_eval hac ha2 hc2 _ (by regs_ext : Function.update r c (r c + r b * r b) t2 = 0)
    have eI := ite_eval_pos (p := .seq (mulAdd b b c t1 t2) (copy a c t2)) (q := .seq (mulAdd a a c t1 t2) (.seq (copy a c t2) (copy b c t2)))
      hfg (nw_then ⟨Ne.symm haf, Ne.symm hbf, Ne.symm hcf, hf1, hf2⟩)
      (nw_then ⟨Ne.symm hag, Ne.symm hbg, Ne.symm hcg, hg1, hg2⟩)
      (by simp; omega) (by regs_ext : Function.update r f (r b - r a) g = 0)
      (by rw [show Function.update (Function.update r f (r b - r a)) f 0 = r by regs_ext]
          exact .seq eT1 eT2)
    have := Eval.seq eL (.seq eI (tail _ (by
      simp [Function.update_apply, hac, Nat.pair, hlt, hc]; try ring)))
    convert this using 1 <;> first | rfl | regs_ext
  · -- else-branch
    have eE1 := mulAdd_eval hac ha1 ha2 hac ha1 ha2 hc1 hc2 h12 r h1 h2
    have eE2 := copy_eval hac ha2 hc2 _ (by regs_ext : Function.update r c (r c + r a * r a) t2 = 0)
    have eE3 := copy_eval hbc hb2 hc2 _ (by regs_ext :
      Function.update (Function.update r c (r c + r a * r a)) c
        (Function.update r c (r c + r a * r a) c + Function.update r c (r c + r a * r a) a) t2 = 0)
    have eI := ite_eval_neg (p := .seq (mulAdd b b c t1 t2) (copy a c t2))
      (q := .seq (mulAdd a a c t1 t2) (.seq (copy a c t2) (copy b c t2)))
      hfg (nw_else ⟨Ne.symm hag, Ne.symm hbg, Ne.symm hcg, hg1, hg2⟩)
      (by simp; omega) (by regs_ext : Function.update r f (r b - r a) g = 0)
      (by rw [show Function.update r f (r b - r a) = r by regs_ext]
          exact .seq eE1 (.seq eE2 eE3))
    have := Eval.seq eL (.seq eI (tail _ (by
      simp [Function.update_apply, hac, hbc, Nat.pair, hlt, hc, Ne.symm hab]; try ring)))
    convert this using 1 <;> first | rfl | regs_ext

/-! ## Unpairing by iteration -/

/-- Successor in the `Nat.pair` enumeration. -/
def nextP (x y : ℕ) : ℕ × ℕ :=
  if x < y then (if x + 1 < y then (x + 1, y) else (y, 0))
  else (if y < x then (x, y + 1) else (0, x + 1))

theorem pair_nextP (x y : ℕ) : Nat.pair (nextP x y).1 (nextP x y).2 = Nat.pair x y + 1 := by
  unfold nextP
  by_cases h1 : x < y
  · by_cases h2 : x + 1 < y
    · simp [h1, h2, Nat.pair]; omega
    · have : y = x + 1 := by omega
      subst this; simp [Nat.pair]; ring
  · by_cases h3 : y < x
    · simp [h1, h3, Nat.pair, show ¬ x < y + 1 by omega]; ring
    · have : x = y := by omega
      subst this; simp [Nat.pair]; ring

theorem unpair_succ (k : ℕ) :
    Nat.unpair (k + 1) = nextP (Nat.unpair k).1 (Nat.unpair k).2 := by
  have h := pair_nextP (Nat.unpair k).1 (Nat.unpair k).2
  rw [Nat.pair_unpair] at h
  rw [← h, Nat.unpair_pair]

/-- One enumeration step on registers `x y`. -/
def nextProg (x y f g t1 t2 t3 f2 g2 : ℕ) : NProg :=
  .seq (ltF x y f t1 t2) (ite f g
    (.seq (copy x t3 t2) (.seq (.inc t3) (.seq (ltF t3 y f2 t1 t2) (.seq (clr t3)
      (ite f2 g2 (.inc x) (.seq (clr x) (addTo y x [])))))))
    (.seq (ltF y x f2 t1 t2) (ite f2 g2 (.inc y) (.seq (clr y) (.seq (addTo x y []) (.inc y))))))

theorem nw_A2 {x y g : ℕ} (h1 : g ≠ x) (h2 : g ≠ y) :
    ¬ (NProg.seq (clr x) (addTo y x [])).Writes g := by
  simp only [Writes, clr, addTo, incs]; omega

theorem nw_B2 {x y g : ℕ} (h1 : g ≠ x) (h2 : g ≠ y) :
    ¬ (NProg.seq (clr y) (.seq (addTo x y []) (.inc y))).Writes g := by
  simp only [Writes, clr, addTo, incs]; omega

theorem nextA_eval {x y f2 g2 t1 t2 t3 : ℕ}
    (hd : [x, y, t1, t2, t3, f2, g2].Nodup) (r : Regs) (hlt : r x < r y)
    (h1 : r t1 = 0) (h2 : r t2 = 0) (h3 : r t3 = 0) (hf2 : r f2 = 0) (hg2 : r g2 = 0) :
    (NProg.seq (copy x t3 t2) (.seq (.inc t3) (.seq (ltF t3 y f2 t1 t2) (.seq (clr t3)
      (ite f2 g2 (.inc x) (.seq (clr x) (addTo y x []))))))).Eval r
      (Function.update (Function.update r x (nextP (r x) (r y)).1) y (nextP (r x) (r y)).2) := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hd
  obtain ⟨⟨hxy, hx1, hx2, hx3, hxf2, hxg2⟩, ⟨hy1, hy2, hy3, hyf2, hyg2⟩,
    ⟨h12, h13, h1f2, h1g2⟩, ⟨h23, h2f2, h2g2⟩, ⟨h3f2, h3g2⟩, hf2g2⟩ := hd
  -- register file after `copy; inc; ltF; clr`
  have e1 := copy_eval hx3 hx2 (Ne.symm h23) r h2
  have e2 := Eval.inc t3 (Function.update r t3 (r t3 + r x))
  have e3 := ltF_eval (Ne.symm hy3) h3f2 (Ne.symm h13) (Ne.symm h23) hyf2 hy1 hy2
    (Ne.symm h1f2) (Ne.symm h2f2) h12
    (Function.update (Function.update r t3 (r t3 + r x)) t3
      (Function.update r t3 (r t3 + r x) t3 + 1)) (by regs_ext) (by regs_ext) (by regs_ext)
  have e4 := clr_eval t3 _ (Function.update (Function.update (Function.update r t3
      (r t3 + r x)) t3 (Function.update r t3 (r t3 + r x) t3 + 1)) f2
      (Function.update (Function.update r t3 (r t3 + r x)) t3
        (Function.update r t3 (r t3 + r x) t3 + 1) y -
       Function.update (Function.update r t3 (r t3 + r x)) t3
        (Function.update r t3 (r t3 + r x) t3 + 1) t3)) rfl
  have h4 : Function.update (Function.update (Function.update (Function.update r t3
      (r t3 + r x)) t3 (Function.update r t3 (r t3 + r x) t3 + 1)) f2
      (Function.update (Function.update r t3 (r t3 + r x)) t3
        (Function.update r t3 (r t3 + r x) t3 + 1) y -
       Function.update (Function.update r t3 (r t3 + r x)) t3
        (Function.update r t3 (r t3 + r x) t3 + 1) t3)) t3 0 =
      Function.update r f2 (r y - (r x + 1)) := by regs_ext
  rw [h4] at e4
  refine .seq e1 (.seq e2 (.seq e3 (.seq e4 ?_)))
  clear e1 e2 e3 e4 h4
  by_cases hlt2 : r x + 1 < r y
  · have := ite_eval_pos (q := .seq (clr x) (addTo y x [])) hf2g2
      (by simp [Writes]; omega) (by simp [Writes]; omega)
      (by simp; omega) (by regs_ext) (Eval.inc x (Function.update (Function.update r f2
        (r y - (r x + 1))) f2 0))
    convert this using 1
    simp only [nextP, hlt, hlt2, ite_true]
    regs_ext
  · have := ite_eval_neg (p := .inc x) (q := .seq (clr x) (addTo y x [])) hf2g2 (nw_A2 (Ne.symm hxg2) (Ne.symm hyg2))
      (by simp; omega) (by regs_ext)
      (.seq (clr_eval x _ _ rfl) (addTo_eval y x [] (by simp [Ne.symm hxy]) _
        (Function.update (Function.update r f2 (r y - (r x + 1))) x 0) rfl))
    convert this using 1
    simp only [nextP, hlt, hlt2, ite_true, ite_false]
    regs_ext

theorem nextB_eval {x y f2 g2 t1 t2 : ℕ}
    (hd : [x, y, t1, t2, f2, g2].Nodup) (r : Regs) (hlt : ¬ r x < r y)
    (h1 : r t1 = 0) (h2 : r t2 = 0) (hf2 : r f2 = 0) (hg2 : r g2 = 0) :
    (NProg.seq (ltF y x f2 t1 t2) (ite f2 g2 (.inc y) (.seq (clr y) (.seq (addTo x y []) (.inc y))))).Eval r
      (Function.update (Function.update r x (nextP (r x) (r y)).1) y (nextP (r x) (r y)).2) := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hd
  obtain ⟨⟨hxy, hx1, hx2, hxf2, hxg2⟩, ⟨hy1, hy2, hyf2, hyg2⟩,
    ⟨h12, h1f2, h1g2⟩, ⟨h2f2, h2g2⟩, hf2g2⟩ := hd
  have e1 := ltF_eval (Ne.symm hxy) hyf2 hy1 hy2 hxf2 hx1 hx2 (Ne.symm h1f2) (Ne.symm h2f2) h12
    r hf2 h1 h2
  refine .seq e1 ?_
  clear e1
  by_cases hlt3 : r y < r x
  · have := ite_eval_pos (q := .seq (clr y) (.seq (addTo x y []) (.inc y))) hf2g2
      (by simp [Writes]; omega) (by simp [Writes]; omega)
      (by simp; omega) (by regs_ext) (Eval.inc y (Function.update (Function.update r f2
        (r x - r y)) f2 0))
    convert this using 1
    simp only [nextP, hlt, hlt3, ite_true, ite_false]
    regs_ext
  · have := ite_eval_neg (p := .inc y) (q := .seq (clr y) (.seq (addTo x y []) (.inc y))) hf2g2 (nw_B2 (Ne.symm hxg2) (Ne.symm hyg2))
      (by simp; omega) (by regs_ext)
      (.seq (clr_eval y _ _ rfl) (.seq (addTo_eval x y [] (by simp [hxy]) _
        (Function.update (Function.update r f2 (r x - r y)) y 0) rfl)
        (Eval.inc y _)))
    convert this using 1
    simp only [nextP, hlt, hlt3, ite_false]
    regs_ext

theorem nw_A {x y f2 g2 t1 t2 t3 z : ℕ}
    (h : z ≠ x ∧ z ≠ y ∧ z ≠ t1 ∧ z ≠ t2 ∧ z ≠ t3 ∧ z ≠ f2 ∧ z ≠ g2) :
    ¬ (NProg.seq (copy x t3 t2) (.seq (.inc t3) (.seq (ltF t3 y f2 t1 t2) (.seq (clr t3)
      (ite f2 g2 (.inc x) (.seq (clr x) (addTo y x []))))))).Writes z := by
  simp only [Writes, copy, ltF, clr, ite, addTo, incs]; omega

theorem nw_B {x y f2 g2 t1 t2 z : ℕ}
    (h : z ≠ x ∧ z ≠ y ∧ z ≠ t1 ∧ z ≠ t2 ∧ z ≠ f2 ∧ z ≠ g2) :
    ¬ (NProg.seq (ltF y x f2 t1 t2) (ite f2 g2 (.inc y)
      (.seq (clr y) (.seq (addTo x y []) (.inc y))))).Writes z := by
  simp only [Writes, copy, ltF, clr, ite, addTo, incs]; omega

theorem nextProg_eval {x y f g t1 t2 t3 f2 g2 : ℕ}
    (hd : [x, y, f, g, t1, t2, t3, f2, g2].Nodup) (r : Regs)
    (hf : r f = 0) (hg : r g = 0) (h1 : r t1 = 0) (h2 : r t2 = 0) (h3 : r t3 = 0)
    (hf2 : r f2 = 0) (hg2 : r g2 = 0) :
    (nextProg x y f g t1 t2 t3 f2 g2).Eval r
      (Function.update (Function.update r x (nextP (r x) (r y)).1) y (nextP (r x) (r y)).2) := by
  have hdA : [x, y, t1, t2, t3, f2, g2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hd ⊢; tauto
  have hdB : [x, y, t1, t2, f2, g2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hd ⊢; tauto
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hd
  obtain ⟨⟨hxy, hxf, hxg, hx1, hx2, hx3, hxf2, hxg2⟩, ⟨hyf, hyg, hy1, hy2, hy3, hyf2, hyg2⟩,
    ⟨hfg, hf1, hf2', hf3, hff2, hfg2⟩, ⟨hg1, hg2', hg3, hgf2, hgg2⟩,
    ⟨h12, h13, h1f2, h1g2⟩, ⟨h23, h2f2, h2g2⟩, ⟨h3f2, h3g2⟩, hf2g2⟩ := hd
  have eL := ltF_eval hxy hxf hx1 hx2 hyf hy1 hy2 hf1 hf2' h12 r hf h1 h2
  refine .seq eL ?_
  clear eL
  by_cases hlt : r x < r y
  · have eA := nextA_eval hdA r hlt h1 h2 h3 hf2 hg2
    refine ite_eval_pos hfg (nw_A ⟨Ne.symm hxf, Ne.symm hyf, hf1, hf2', hf3, hff2, hfg2⟩)
      (nw_A ⟨Ne.symm hxg, Ne.symm hyg, hg1, hg2', hg3, hgf2, hgg2⟩)
      (by simp; omega) (by regs_ext) ?_
    rw [show Function.update (Function.update r f (r y - r x)) f 0 = r by regs_ext]
    exact eA
  · have eB := nextB_eval hdB r hlt h1 h2 hf2 hg2
    refine ite_eval_neg hfg (nw_B ⟨Ne.symm hxg, Ne.symm hyg, hg1, hg2', hgf2, hgg2⟩)
      (by simp; omega) (by regs_ext) ?_
    rw [show Function.update r f (r y - r x) = r by regs_ext]
    exact eB

/-- `(x, y) := Nat.unpair v`, `v := 0` (with `x = y = 0` initially). -/
def unpairInto (v x y f g t1 t2 t3 f2 g2 : ℕ) : NProg :=
  .loop v (.seq (.dec v) (nextProg x y f g t1 t2 t3 f2 g2))

theorem nw_next {x y f g t1 t2 t3 f2 g2 z : ℕ}
    (h : z ≠ x ∧ z ≠ y ∧ z ≠ f ∧ z ≠ g ∧ z ≠ t1 ∧ z ≠ t2 ∧ z ≠ t3 ∧ z ≠ f2 ∧ z ≠ g2) :
    ¬ (nextProg x y f g t1 t2 t3 f2 g2).Writes z := by
  simp only [nextProg, Writes, copy, ltF, clr, ite, addTo, incs]; omega

theorem unpairLoop_eval {v x y f g t1 t2 t3 f2 g2 : ℕ}
    (hd : [v, x, y, f, g, t1, t2, t3, f2, g2].Nodup) :
    ∀ (m j : ℕ) (r : Regs), r v = m → r x = (Nat.unpair j).1 → r y = (Nat.unpair j).2 →
      r f = 0 → r g = 0 → r t1 = 0 → r t2 = 0 → r t3 = 0 → r f2 = 0 → r g2 = 0 →
      (unpairInto v x y f g t1 t2 t3 f2 g2).Eval r
        (Function.update (Function.update (Function.update r v 0) x (Nat.unpair (j + m)).1) y
          (Nat.unpair (j + m)).2)
  | 0, j, r, hm, hx, hy, _, _, _, _, _, _, _ => by
    have : Function.update (Function.update (Function.update r v 0) x (Nat.unpair (j + 0)).1) y
        (Nat.unpair (j + 0)).2 = r := by simp only [add_zero]; regs_ext
    rw [this]; exact .loopZ hm
  | m + 1, j, r, hm, hx, hy, hf, hg, h1, h2, h3, hf2, hg2 => by
    have hd' := hd
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hd'
    have hdn : [x, y, f, g, t1, t2, t3, f2, g2].Nodup := (List.nodup_cons.mp hd).2
    obtain ⟨⟨hvx, hvy, hvf, hvg, hv1, hv2, hv3, hvf2, hvg2⟩,
      ⟨hxy, hxf, hxg, hx1, hx2, hx3, hxf2, hxg2⟩, ⟨hyf, hyg, hy1, hy2, hy3, hyf2, hyg2⟩,
      ⟨hfg, hf1, hf2', hf3, hff2, hfg2⟩, ⟨hg1, hg2', hg3, hgf2, hgg2⟩,
      ⟨h12, h13, h1f2, h1g2⟩, ⟨h23, h2f2, h2g2⟩, ⟨h3f2, h3g2⟩, hf2g2⟩ := hd'
    have eD : (NProg.dec v).Eval r (Function.update r v m) := by
      have := Eval.dec v r; rwa [show r v - 1 = m by omega] at this
    have eN := nextProg_eval hdn (Function.update r v m) (by regs_ext) (by regs_ext) (by regs_ext)
      (by regs_ext) (by regs_ext) (by regs_ext) (by regs_ext)
    refine .loopS (by omega) (.seq eD eN) ?_
    have hnx : Function.update r v m x = (Nat.unpair j).1 := by regs_ext
    have hny : Function.update r v m y = (Nat.unpair j).2 := by regs_ext
    rw [hnx, hny, ← unpair_succ]
    have := unpairLoop_eval hd m (j + 1)
      (Function.update (Function.update (Function.update r v m) x (Nat.unpair (j + 1)).1) y
        (Nat.unpair (j + 1)).2)
      (by regs_ext) (by regs_ext) (by regs_ext) (by regs_ext) (by regs_ext) (by regs_ext)
      (by regs_ext) (by regs_ext) (by regs_ext) (by regs_ext)
    rw [show j + 1 + m = j + (m + 1) by ring] at this
    convert this using 1 <;> first | rfl | regs_ext

end NProg
end BBB
