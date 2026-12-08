import BBB.IPT

/-!
# The tree compiler with a semantic loop condition

`IPT.compile_correct'` needs `St.Ok S`, whose loop condition is syntactic: the body of
`rep x b` must not write `x` (and `W` counts the source of a copy as written). The 242-state
round reads the code from its own loop counter inside the body (copy and restore). Here the loop
condition is weakened to: the body does not write `x`, OR the body is add-free and leaves `x`
unchanged in every register state. In the proof of the loop lemma the condition is only used to
show that one turn lowers `x` by exactly one, so the generalisation is local.

Designed by Claude (Anthropic) under Alon Yuval's direction. The theorem is stronger than
`compile_correct'` (every `Ok` program is `OkG`).
-/

namespace BBB
namespace IPT

open St Function

/-- No `add` anywhere (then `desugar` is exact for every register state). -/
def AddFree : St → Prop
  | .add _ _ => False
  | .seq s t => AddFree s ∧ AddFree t
  | .rep _ b => AddFree b
  | .ifz _ s t => AddFree s ∧ AddFree t
  | .ifzD _ s t => AddFree s ∧ AddFree t
  | _ => True

/-- The weaker loop condition. -/
def LoopOK (x : ℕ) (b : St) : Prop := ¬ b.W x ∨ (AddFree b ∧ ∀ r, sem b r x = r x)

/-- `St.Ok` with the weaker loop condition. -/
def OkG (S : ℕ) : St → Prop
  | .inc x => x < S
  | .nop => True
  | .dec x => x < S
  | .clr x => x < S
  | .add x y => x < S ∧ y < S ∧ x ≠ y
  | .mv x y => x < S ∧ y < S ∧ x ≠ y
  | .mv2 x y => x < S ∧ y < S ∧ x ≠ y
  | .seq s t => OkG S s ∧ OkG S t
  | .rep x b => x < S ∧ OkG S b ∧ LoopOK x b
  | .ifz x s t => x < S ∧ OkG S s ∧ OkG S t
  | .ifzD x s t => x < S ∧ OkG S s ∧ OkG S t

/-- `Good` with a semantic loop condition (on core programs). -/
def GoodG : St → Prop
  | .inc _ => True
  | .nop => True
  | .dec _ => True
  | .seq s t => GoodG s ∧ GoodG t
  | .rep x b => (∀ r, sem b r x = r x) ∧ GoodG b
  | .ifz _ s t => GoodG s ∧ GoodG t
  | .ifzD _ s t => GoodG s ∧ GoodG t
  | _ => False

/-- The loop lemma with the semantic condition (copy of `spec_loop`; only `hFx` changes). -/
theorem spec_loopG {x : ℕ} {b : St} {u : T} (hb : CS b u) (hP : ∀ r, sem b r x = r x) :
    SpecF (sem (.rep x b)) (loopT x u) := by
  intro t q r q' hs hq
  set F : Regs → Regs := fun r' => sem b (update r' x (r' x - 1)) with hF
  show Reach t ⟨norm q, r⟩ ⟨q', F^[r x] r⟩
  have hl : sub t (q ++ [false]) = some (.leaf (.dnz x)) := by
    unfold loopT at hs; split_ifs at hs <;> exact sub_left t q _ _ hs
  have turn : ∀ r : Regs, r x ≠ 0 → Reach t ⟨norm q, r⟩ ⟨norm q, F r⟩ := by
    intro r h0
    have hd := step_dnz hl r
    rw [norm_false, ite_eq_right h0, brk_false0, Option.map_some] at hd
    rcases hb with ⟨rfl, hid⟩ | ⟨hu0, hu⟩
    · have hr : sub t (q ++ [true]) = some (.leaf (.cont 1)) := by
        unfold loopT at hs; rw [ite_eq_left rfl] at hs; exact sub_right t q _ _ hs
      have hc := step_cont hr (update r x (r x - 1))
      rw [norm_true, cont_true1] at hc
      refine .tail hd (.single ?_)
      rw [hc, hF]; simp only [hid]
    · have hs' : sub t q = some (.cons (.leaf (.dnz x)) (.cons u (.leaf (.cont 2)))) := by
        unfold loopT at hs; rwa [ite_eq_right hu0] at hs
      have hr := sub_right t q _ _ hs'
      have hbody := hu t (q ++ [true] ++ [false]) (update r x (r x - 1)) (q ++ [true] ++ [true])
        (sub_left t _ _ _ hr) (brk_false0 _)
      rw [norm_false, norm_true] at hbody
      have hc := step_cont (sub_right t _ _ _ hr) (sem b (update r x (r x - 1)))
      rw [norm_true, show q ++ [true] ++ [true] = (q ++ [true]) ++ [true] from rfl, cont_true,
        cont_true1] at hc
      exact .tail hd (hbody.trans (.single hc))
  have exit : ∀ r : Regs, r x = 0 → Reach t ⟨norm q, r⟩ ⟨q', r⟩ := by
    intro r h0
    have hd := step_dnz hl r
    rw [norm_false, ite_eq_left h0, brk_false, hq, Option.map_some] at hd
    exact .single hd
  have hFx : ∀ r : Regs, F r x = r x - 1 := by
    intro r
    simp [hF, hP]
  suffices ∀ n (r : Regs), r x = n → Reach t ⟨norm q, r⟩ ⟨q', F^[n] r⟩ from this _ r rfl
  intro n
  induction n with
  | zero => intro r h; exact exit r h
  | succ n ih =>
    intro r h
    rw [Function.iterate_succ_apply]
    exact (turn r (by omega)).trans (ih (F r) (by rw [hFx, h]; rfl))

/-- **Correctness of the tree compiler** for `GoodG` programs. -/
theorem comp_csG : ∀ s : St, GoodG s → CS s (comp s)
  | .inc x, _ => .inr ⟨by simp [comp], spec_inc x⟩
  | .nop, _ => .inl ⟨rfl, fun _ => rfl⟩
  | .dec x, _ => .inr ⟨by simp [comp], spec_dec x⟩
  | .seq s t, ⟨hs, ht⟩ => cs_seq (comp_csG s hs) (comp_csG t ht)
  | .rep x b, ⟨hP, hb⟩ => .inr ⟨loopT_ne _ _, spec_loopG (comp_csG b hb) hP⟩
  | .ifz x s t, ⟨hs, ht⟩ => by
    have hv := (cs_seq (s := .inc x) (.inr ⟨by simp, spec_inc x⟩) (comp_csG t ht)).spec
      (T.c_ne_left _ (by simp))
    refine .inr ⟨branchT_ne _ _ _, (spec_branch hv (comp_csG s hs)).congr fun r => ?_⟩
    simp only [sem]
    split_ifs with h
    · rfl
    · congr 1; funext z; simp only [update_apply]; split_ifs <;> subst_vars <;> omega
  | .ifzD x s t, ⟨hs, ht⟩ => by
    have hl : CS (.rep x .nop) (loopT x .nil) :=
      .inr ⟨loopT_ne _ _, spec_loop (.inl ⟨rfl, fun _ => rfl⟩) (by simp [St.W])⟩
    have hv := (cs_seq hl (comp_csG t ht)).spec (T.c_ne_left _ (loopT_ne _ _))
    refine .inr ⟨branchT_ne _ _ _, (spec_branch hv (comp_csG s hs)).congr fun r => ?_⟩
    simp only [sem_seq, sem_rep_nop]
    simp only [sem]
    split_ifs with h
    · rfl
    · simp
  | .clr _, h => h.elim
  | .add _ _, h => h.elim
  | .mv _ _, h => h.elim
  | .mv2 _ _, h => h.elim

/-! ## Desugaring under `OkG` -/

theorem W_ltG {S : ℕ} : ∀ {s : St} {z : ℕ}, OkG S s → s.W z → z < S
  | .inc _, _, h, hw => by simp only [St.W, OkG] at *; omega
  | .nop, _, _, hw => hw.elim
  | .dec _, _, h, hw => by simp only [St.W, OkG] at *; omega
  | .clr _, _, h, hw => by simp only [St.W, OkG] at *; omega
  | .add _ _, _, h, hw => by simp only [St.W, OkG] at *; omega
  | .mv _ _, _, h, hw => by simp only [St.W, OkG] at *; omega
  | .mv2 _ _, _, h, hw => by simp only [St.W, OkG] at *; omega
  | .seq s t, _, ⟨hs, ht⟩, hw => hw.elim (W_ltG hs) (W_ltG ht)
  | .rep _ b, _, ⟨hx, hb, _⟩, hw => hw.elim (fun h => h ▸ hx) (W_ltG hb)
  | .ifz _ s t, _, ⟨hx, hs, ht⟩, hw => hw.elim (fun h => h ▸ hx) fun h => h.elim (W_ltG hs) (W_ltG ht)
  | .ifzD _ s t, _, ⟨hx, hs, ht⟩, hw =>
    hw.elim (fun h => h ▸ hx) fun h => h.elim (W_ltG hs) (W_ltG ht)

/-- On add-free programs `desugar` is exact for every register state. -/
theorem sem_desugar_af (S : ℕ) : ∀ s : St, OkG S s → AddFree s →
    ∀ r : Regs, sem (desugar S s) r = sem s r
  | .inc _, _, _, _ => rfl
  | .nop, _, _, _ => rfl
  | .dec _, _, _, _ => rfl
  | .clr x, _, _, r => by simp only [desugar, sem_rep_nop, sem_clr]
  | .add _ _, _, h, _ => h.elim
  | .mv x y, ⟨_, _, hxy⟩, _, r => by
    simp only [desugar, sem_mv]
    rw [show sem (.rep y (.inc x)) r = _ from iter_mv 1 (.inc x) (fun r => rfl) hxy _ r rfl]
    simp
  | .mv2 x y, ⟨_, _, hxy⟩, _, r => by
    simp only [desugar, sem_mv2]
    rw [show sem (.rep y (.seq (.inc x) (.inc x))) r = _ from
      iter_mv 2 (.seq (.inc x) (.inc x)) (fun r => by simp only [sem_seq, sem_inc]; simp) hxy _ r rfl]
  | .seq s t, ⟨hs, ht⟩, ⟨as, at'⟩, r => by
    simp only [desugar, sem_seq, sem_desugar_af S s hs as, sem_desugar_af S t ht at']
  | .rep x b, ⟨_, hb, _⟩, ab, r => by
    simp only [desugar, sem]
    have : (fun r' => sem (desugar S b) (update r' x (r' x - 1))) =
        (fun r' => sem b (update r' x (r' x - 1))) := by
      funext r'; exact sem_desugar_af S b hb ab _
    rw [this]
  | .ifz x s t, ⟨_, hs, ht⟩, ⟨as, at'⟩, r => by
    simp only [desugar, sem, sem_desugar_af S s hs as, sem_desugar_af S t ht at']
  | .ifzD x s t, ⟨_, hs, ht⟩, ⟨as, at'⟩, r => by
    simp only [desugar, sem, sem_desugar_af S s hs as, sem_desugar_af S t ht at']

theorem good_desugarG (S : ℕ) : ∀ s : St, OkG S s → GoodG (desugar S s)
  | .inc _, _ => trivial
  | .nop, _ => trivial
  | .dec _, _ => trivial
  | .clr x, _ => ⟨fun r => rfl, trivial⟩
  | .add x y, ⟨_, hy, hxy⟩ =>
    ⟨⟨fun r => sem_frame _ r y (by simp only [St.W]; omega), trivial, trivial⟩,
      ⟨fun r => sem_frame _ r S (by simp only [St.W]; omega), trivial⟩⟩
  | .mv x y, ⟨_, _, hxy⟩ => ⟨fun r => sem_frame _ r y (by simp only [St.W]; omega), trivial⟩
  | .mv2 x y, ⟨_, _, hxy⟩ =>
    ⟨fun r => sem_frame _ r y (by simp only [St.W]; omega), trivial, trivial⟩
  | .seq s t, ⟨hs, ht⟩ => ⟨good_desugarG S s hs, good_desugarG S t ht⟩
  | .rep x b, ⟨hx, hb, hL⟩ => by
    refine ⟨fun r => ?_, good_desugarG S b hb⟩
    rcases hL with hW | ⟨ab, hP⟩
    · exact sem_frame _ r x fun h => (W_desugar S h).elim hW (by omega)
    · rw [sem_desugar_af S b hb ab]; exact hP r
  | .ifz _ s t, ⟨_, hs, ht⟩ => ⟨good_desugarG S s hs, good_desugarG S t ht⟩
  | .ifzD _ s t, ⟨_, hs, ht⟩ => ⟨good_desugarG S s hs, good_desugarG S t ht⟩

theorem sem_desugarG (S : ℕ) : ∀ s : St, OkG S s → ∀ r : Regs, r S = 0 →
    sem (desugar S s) r = sem s r
  | .inc _, _, _, _ => rfl
  | .nop, _, _, _ => rfl
  | .dec _, _, _, _ => rfl
  | .clr x, _, r, _ => by simp only [desugar, sem_rep_nop, sem_clr]
  | .add x y, ⟨hx, hy, hxy⟩, r, h0 => by
    have := sem_desugar S (.add x y) ⟨hx, hy, hxy⟩ r h0
    exact this
  | .mv x y, ⟨hx, hy, hxy⟩, r, h0 => sem_desugar S (.mv x y) ⟨hx, hy, hxy⟩ r h0
  | .mv2 x y, ⟨hx, hy, hxy⟩, r, h0 => sem_desugar S (.mv2 x y) ⟨hx, hy, hxy⟩ r h0
  | .seq s t, ⟨hs, ht⟩, r, h0 => by
    simp only [desugar, sem_seq]
    rw [sem_desugarG S s hs r h0, sem_desugarG S t ht _ (by
      rw [sem_frame s r S (fun h => by have := W_ltG hs h; omega), h0])]
  | .rep x b, ⟨hx, hb, _⟩, r, h0 => by
    simp only [desugar, sem]
    generalize r x = n
    induction n generalizing r with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        sem_desugarG S b hb _ (by rw [update_of_ne (by omega), h0])]
      exact ih _ (by rw [sem_frame b _ S (fun h => by have := W_ltG hb h; omega),
        update_of_ne (by omega), h0])
  | .ifz x s t, ⟨_, hs, ht⟩, r, h0 => by
    simp only [desugar, sem]
    split_ifs
    · exact sem_desugarG S s hs r h0
    · exact sem_desugarG S t ht r h0
  | .ifzD x s t, ⟨hx, hs, ht⟩, r, h0 => by
    simp only [desugar, sem]
    split_ifs
    · exact sem_desugarG S s hs r h0
    · exact sem_desugarG S t ht _ (by rw [update_of_ne (by omega), h0])

/-! ## Right association under `OkG` -/

theorem AddFree_app : ∀ {a c : St}, AddFree a → AddFree c → AddFree (app a c)
  | .seq a b, c, ⟨ha, hb⟩, hc => ⟨ha, AddFree_app hb hc⟩
  | .inc _, _, ha, hc => ⟨ha, hc⟩
  | .nop, _, ha, hc => ⟨ha, hc⟩
  | .dec _, _, ha, hc => ⟨ha, hc⟩
  | .clr _, _, ha, hc => ⟨ha, hc⟩
  | .add _ _, _, ha, _ => ha.elim
  | .mv _ _, _, ha, hc => ⟨ha, hc⟩
  | .mv2 _ _, _, ha, hc => ⟨ha, hc⟩
  | .rep _ _, _, ha, hc => ⟨ha, hc⟩
  | .ifz _ _ _, _, ha, hc => ⟨ha, hc⟩
  | .ifzD _ _ _, _, ha, hc => ⟨ha, hc⟩

theorem AddFree_rassoc : ∀ {s : St}, AddFree s → AddFree (rassoc s)
  | .seq s t, ⟨hs, ht⟩ => AddFree_app (AddFree_rassoc hs) (AddFree_rassoc ht)
  | .rep _ b, hb => AddFree_rassoc (s := b) hb
  | .ifz _ s t, ⟨hs, ht⟩ => ⟨AddFree_rassoc hs, AddFree_rassoc ht⟩
  | .ifzD _ s t, ⟨hs, ht⟩ => ⟨AddFree_rassoc hs, AddFree_rassoc ht⟩
  | .inc _, h => h
  | .nop, h => h
  | .dec _, h => h
  | .clr _, h => h
  | .add _ _, h => h
  | .mv _ _, h => h
  | .mv2 _ _, h => h

theorem OkG_app {S : ℕ} : ∀ {a c : St}, OkG S a → OkG S c → OkG S (app a c)
  | .seq a b, c, ⟨ha, hb⟩, hc => ⟨ha, OkG_app hb hc⟩
  | .inc _, _, ha, hc => ⟨ha, hc⟩
  | .nop, _, ha, hc => ⟨ha, hc⟩
  | .dec _, _, ha, hc => ⟨ha, hc⟩
  | .clr _, _, ha, hc => ⟨ha, hc⟩
  | .add _ _, _, ha, hc => ⟨ha, hc⟩
  | .mv _ _, _, ha, hc => ⟨ha, hc⟩
  | .mv2 _ _, _, ha, hc => ⟨ha, hc⟩
  | .rep _ _, _, ha, hc => ⟨ha, hc⟩
  | .ifz _ _ _, _, ha, hc => ⟨ha, hc⟩
  | .ifzD _ _ _, _, ha, hc => ⟨ha, hc⟩

theorem OkG_rassoc {S : ℕ} : ∀ {s : St}, OkG S s → OkG S (rassoc s)
  | .seq s t, ⟨hs, ht⟩ => OkG_app (OkG_rassoc hs) (OkG_rassoc ht)
  | .rep x b, ⟨hx, hb, hL⟩ => ⟨hx, OkG_rassoc hb, by
      rcases hL with hW | ⟨ab, hP⟩
      · exact .inl (by rwa [W_rassoc])
      · exact .inr ⟨AddFree_rassoc ab, fun r => by rw [sem_rassoc]; exact hP r⟩⟩
  | .ifz x s t, ⟨hx, hs, ht⟩ => ⟨hx, OkG_rassoc hs, OkG_rassoc ht⟩
  | .ifzD x s t, ⟨hx, hs, ht⟩ => ⟨hx, OkG_rassoc hs, OkG_rassoc ht⟩
  | .inc _, h => h
  | .nop, h => h
  | .dec _, h => h
  | .clr _, h => h
  | .add _ _, h => h
  | .mv _ _, h => h
  | .mv2 _ _, h => h

/-- **Correctness of `compile` under `OkG`.** -/
theorem compile_correctG {S : ℕ} {s : St} (hs : OkG S s) :
    (compile S s = .nil ∧ ∀ r, r S = 0 → sem s r = r) ∨
    (compile S s ≠ .nil ∧ ∀ (t : T) (q : List Bool) (r : Regs) (q' : List Bool),
      sub t q = some (compile S s) → brk 0 q = some q' → r S = 0 →
      Reach t ⟨norm q, r⟩ ⟨q', sem s r⟩) := by
  have hr := OkG_rassoc hs
  rcases comp_csG _ (good_desugarG S _ hr) with ⟨h, hid⟩ | ⟨h, hsp⟩
  · exact .inl ⟨h, fun r h0 => by
      rw [← sem_rassoc, ← sem_desugarG S _ hr r h0]; exact hid r⟩
  · exact .inr ⟨h, fun t q r q' h1 h2 h0 => by
      rw [← sem_rassoc, ← sem_desugarG S _ hr r h0]; exact hsp t q r q' h1 h2⟩

/-- Every `Ok` program is `OkG` (the generalisation is conservative). -/
theorem OkG_of_Ok {S : ℕ} : ∀ {s : St}, s.Ok S → OkG S s
  | .inc _, h => h
  | .nop, h => h
  | .dec _, h => h
  | .clr _, h => h
  | .add _ _, h => h
  | .mv _ _, h => h
  | .mv2 _ _, h => h
  | .seq _ _, ⟨hs, ht⟩ => ⟨OkG_of_Ok hs, OkG_of_Ok ht⟩
  | .rep _ _, ⟨hx, hb, hW⟩ => ⟨hx, OkG_of_Ok hb, .inl hW⟩
  | .ifz _ _ _, ⟨hx, hs, ht⟩ => ⟨hx, OkG_of_Ok hs, OkG_of_Ok ht⟩
  | .ifzD _ _ _, ⟨hx, hs, ht, _⟩ => ⟨hx, OkG_of_Ok hs, OkG_of_Ok ht⟩

end IPT
end BBB
