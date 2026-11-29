import BBB.IPT

/-!
# Localised and counted runs of compiled code

A refinement of `IPT.compile_correct'` used for the gap argument of the Turing machine:
a run of `comp s` placed at position `q`

* only executes leaves inside the subtree at `q` (their descent paths extend `q`), and
* performs at least `cntLB s r` steps at a `dnz` leaf with a nonzero register
  (each such step makes the register file move by two cells on the tape).

`cntLB` is a crude lower bound: a loop `rep x b` counts `r x`, sequences add up, everything
else counts zero.
-/

namespace BBB
namespace IPT

open Function St

/-- `1` for a step at a `dnz` leaf whose register is nonzero. -/
def gr (t : T) (c : Cfg) : ℕ :=
  match descend t c.p with
  | (.dnz x, _) => if c.r x = 0 then 0 else 1
  | _ => 0

/-- Quiet runs whose executed leaves lie below `q`, with the number of nonzero `dnz` steps. -/
inductive CR (t : T) (q : List Bool) : Cfg → Cfg → ℕ → Prop
  | refl (c : Cfg) : CR t q c c 0
  | tail {c c1 c2 : Cfg} {n : ℕ} : step t c = some (c1, false) → q <+: (descend t c.p).2 →
      CR t q c1 c2 n → CR t q c c2 (gr t c + n)

theorem CR.trans {t : T} {q : List Bool} {a b c : Cfg} {n m : ℕ} (h1 : CR t q a b n)
    (h2 : CR t q b c m) : CR t q a c (n + m) := by
  induction h1 with
  | refl => simpa using h2
  | tail hs hp _ ih => rw [Nat.add_assoc]; exact .tail hs hp (ih h2)

theorem CR.mono {t : T} {q q' : List Bool} {a b : Cfg} {n : ℕ} (h : CR t q a b n)
    (hq : q' <+: q) : CR t q' a b n := by
  induction h with
  | refl => exact .refl _
  | tail hs hp _ ih => exact .tail hs (hq.trans hp) ih

theorem CR.reach {t : T} {q : List Bool} {a b : Cfg} {n : ℕ} (h : CR t q a b n) :
    Reach t a b := by
  induction h with
  | refl => exact .refl _
  | tail hs _ _ ih => exact .tail hs ih

/-- A single step at a leaf position `q0` below `q`. -/
theorem CR.single {t : T} {q q0 : List Bool} {l : Lf} {r : Regs} {c1 : Cfg}
    (hs : sub t q0 = some (.leaf l)) (hq : q <+: q0) (h : step t ⟨norm q0, r⟩ = some (c1, false)) :
    CR t q ⟨norm q0, r⟩ c1 (gr t ⟨norm q0, r⟩) := by
  have := CR.tail (q := q) h (by rw [descend_leaf hs]; exact hq) (.refl c1)
  simpa using this

theorem gr_leaf {t : T} {q0 : List Bool} {l : Lf} (hs : sub t q0 = some (.leaf l)) (r : Regs) :
    gr t ⟨norm q0, r⟩ = match l with
      | .dnz x => if r x = 0 then 0 else 1
      | _ => 0 := by
  simp only [gr, descend_leaf hs]
  cases l <;> rfl

/-! ## Specifications -/

def SpecC (f : Regs → Regs) (cnt : Regs → ℕ) (u : T) : Prop :=
  ∀ (t : T) (q : List Bool) (r : Regs) (q' : List Bool), sub t q = some u → brk 0 q = some q' →
    ∃ n, cnt r ≤ n ∧ CR t q ⟨norm q, r⟩ ⟨q', f r⟩ n

/-- Lower bound on the nonzero `dnz` steps of the core program `s`. -/
def cntLB : St → Regs → ℕ
  | .seq s t, r => cntLB s r + cntLB t (sem s r)
  | .rep x _, r => r x
  | _, _ => 0

def CSC (s : St) (u : T) : Prop :=
  (u = .nil ∧ (∀ r, sem s r = r) ∧ ∀ r, cntLB s r = 0) ∨ (u ≠ .nil ∧ SpecC (sem s) (cntLB s) u)

theorem prefix_append (q s : List Bool) : q <+: q ++ s := ⟨s, rfl⟩

theorem specC_cons {f g : Regs → Regs} {ca cb : Regs → ℕ} {a b : T} (ha : SpecC f ca a)
    (hb : SpecC g cb b) : SpecC (g ∘ f) (fun r => ca r + cb (f r)) (.cons a b) := by
  intro t q r q' hs hq
  obtain ⟨n1, hn1, h1⟩ := ha t (q ++ [false]) r (q ++ [true]) (sub_left t q a b hs) (brk_false0 q)
  obtain ⟨n2, hn2, h2⟩ := hb t (q ++ [true]) (f r) q' (sub_right t q a b hs)
    (by rw [brk_true]; exact hq)
  rw [norm_false] at h1
  rw [norm_true] at h2
  exact ⟨n1 + n2, Nat.add_le_add hn1 hn2,
    (h1.mono (prefix_append _ _)).trans (h2.mono (prefix_append _ _))⟩

theorem csC_seq {s s' : St} {a b : T} (ha : CSC s a) (hb : CSC s' b) :
    CSC (.seq s s') (T.c a b) := by
  rcases ha with ⟨rfl, hs, hc⟩ | ⟨ha0, ha⟩
  · rw [T.c_nil_left]
    rcases hb with ⟨rfl, hs', hc'⟩ | ⟨hb0, hb⟩
    · exact .inl ⟨rfl, fun r => by simp [sem_seq, hs, hs'], fun r => by simp [cntLB, hc, hc']⟩
    · refine .inr ⟨hb0, fun t q r q' h1 h2 => ?_⟩
      obtain ⟨n, hn, h⟩ := hb t q r q' h1 h2
      exact ⟨n, by simp [cntLB, hc, hs, hn], by simpa [sem_seq, hs] using h⟩
  · rcases hb with ⟨rfl, hs', hc'⟩ | ⟨hb0, hb⟩
    · rw [T.c_nil_right]
      refine .inr ⟨ha0, fun t q r q' h1 h2 => ?_⟩
      obtain ⟨n, hn, h⟩ := ha t q r q' h1 h2
      exact ⟨n, by simp [cntLB, hc', hn], by simpa [sem_seq, hs'] using h⟩
    · rw [T.c_cons ha0 hb0]
      refine .inr ⟨by simp, fun t q r q' h1 h2 => ?_⟩
      obtain ⟨n, hn, h⟩ := specC_cons ha hb t q r q' h1 h2
      exact ⟨n, by simpa [cntLB] using hn, by simpa [sem_seq] using h⟩

theorem specC_inc (x : ℕ) : SpecC (sem (.inc x)) (cntLB (.inc x)) (.leaf (.inc x)) := by
  intro t q r q' hs hq
  refine ⟨_, by simp [cntLB], CR.single hs (List.prefix_refl q) ?_⟩
  simp [step, descend_leaf hs, hq, sem]

theorem specC_dec (x : ℕ) :
    SpecC (sem (.dec x)) (cntLB (.dec x)) (.cons (.leaf (.dnz x)) (.leaf (.brk 0))) := by
  intro t q r q' hs hq
  have hl := sub_left t q _ _ hs
  have hr := sub_right t q _ _ hs
  have hd := step_dnz hl r
  by_cases h0 : r x = 0
  · rw [ite_eq_left h0, brk_false, hq, Option.map_some] at hd
    have := CR.single (q := q) hl (prefix_append _ _) hd
    rw [norm_false] at this
    have hid : sem (.dec x) r = r := by
      simp only [sem, h0]; exact Function.update_eq_self_iff.mpr h0.symm
    exact ⟨_, by simp [cntLB], by rw [hid]; exact this⟩
  · rw [ite_eq_right h0, brk_false0, Option.map_some] at hd
    have c1 := CR.single (q := q) hl (prefix_append _ _) hd
    have hdl := descend_leaf hr
    rw [norm_true] at hdl
    have h2 : step t ⟨q ++ [true], update r x (r x - 1)⟩ = some (⟨q', update r x (r x - 1)⟩, false) := by
      simp [step, hdl, brk_true, hq]
    have c2 := CR.single (q := q) hr (prefix_append _ _) (by rw [norm_true]; exact h2)
    rw [norm_true] at c2
    rw [norm_false] at c1
    exact ⟨_, by simp [cntLB], c1.trans c2⟩

theorem specC_loop {x : ℕ} {b : St} {u : T} (hb : CSC b u) (hW : ¬ b.W x) :
    SpecC (sem (.rep x b)) (cntLB (.rep x b)) (loopT x u) := by
  intro t q r q' hs hq
  set F : Regs → Regs := fun r' => sem b (update r' x (r' x - 1)) with hF
  show ∃ n, r x ≤ n ∧ CR t q ⟨norm q, r⟩ ⟨q', F^[r x] r⟩ n
  have hl : sub t (q ++ [false]) = some (.leaf (.dnz x)) := by
    unfold loopT at hs; split_ifs at hs <;> exact sub_left t q _ _ hs
  have turn : ∀ r : Regs, r x ≠ 0 → ∃ n, 1 ≤ n ∧ CR t q ⟨norm q, r⟩ ⟨norm q, F r⟩ n := by
    intro r h0
    have hd := step_dnz hl r
    rw [norm_false, ite_eq_right h0, brk_false0, Option.map_some] at hd
    have c1 := CR.single (q := q) hl (prefix_append _ _) (by rw [norm_false]; exact hd)
    rw [gr_leaf hl, norm_false] at c1
    simp only [h0, ite_false] at c1
    rcases hb with ⟨rfl, hid, -⟩ | ⟨hu0, hu⟩
    · have hr : sub t (q ++ [true]) = some (.leaf (.cont 1)) := by
        unfold loopT at hs; rw [ite_eq_left rfl] at hs; exact sub_right t q _ _ hs
      have hc := step_cont hr (update r x (r x - 1))
      rw [norm_true, cont_true1] at hc
      have c2 := CR.single (q := q) hr (prefix_append _ _) (by rw [norm_true]; exact hc)
      rw [norm_true] at c2
      have c2' : CR t q ⟨q ++ [true], update r x (r x - 1)⟩ ⟨norm q, F r⟩
          (gr t ⟨q ++ [true], update r x (r x - 1)⟩) := by simpa [hF, hid] using c2
      exact ⟨_, by omega, c1.trans c2'⟩
    · have hs' : sub t q = some (.cons (.leaf (.dnz x)) (.cons u (.leaf (.cont 2)))) := by
        unfold loopT at hs; rwa [ite_eq_right hu0] at hs
      have hr := sub_right t q _ _ hs'
      obtain ⟨n2, -, hbody⟩ := hu t (q ++ [true] ++ [false]) (update r x (r x - 1))
        (q ++ [true] ++ [true]) (sub_left t _ _ _ hr) (brk_false0 _)
      rw [norm_false, norm_true] at hbody
      have hc := step_cont (sub_right t _ _ _ hr) (sem b (update r x (r x - 1)))
      rw [norm_true, show q ++ [true] ++ [true] = (q ++ [true]) ++ [true] from rfl, cont_true,
        cont_true1] at hc
      have c3 := CR.single (q := q) (sub_right t _ _ _ hr) (by simp [List.prefix_append])
        (by rw [norm_true]; exact hc)
      rw [norm_true] at c3
      exact ⟨_, by omega, (c1.trans (hbody.mono (by simp [List.prefix_append]))).trans c3⟩
  have exit : ∀ r : Regs, r x = 0 → ∃ n, CR t q ⟨norm q, r⟩ ⟨q', r⟩ n := by
    intro r h0
    have hd := step_dnz hl r
    rw [norm_false, ite_eq_left h0, brk_false, hq, Option.map_some] at hd
    have := CR.single (q := q) hl (prefix_append _ _) (by rw [norm_false]; exact hd)
    rw [norm_false] at this
    exact ⟨_, this⟩
  have hFx : ∀ r : Regs, F r x = r x - 1 := by
    intro r
    rcases hb with ⟨_, hid, -⟩ | ⟨_, _⟩
    · simp [hF, hid]
    · simp [hF, sem_frame b _ x hW]
  suffices ∀ m (r : Regs), r x = m → ∃ n, m ≤ n ∧ CR t q ⟨norm q, r⟩ ⟨q', F^[m] r⟩ n from
    this _ r rfl
  intro m
  induction m with
  | zero => intro r h; obtain ⟨n, hn⟩ := exit r h; exact ⟨n, Nat.zero_le _, hn⟩
  | succ m ih =>
    intro r h
    rw [Function.iterate_succ_apply]
    obtain ⟨n1, hn1, c1⟩ := turn r (by omega)
    obtain ⟨n2, hn2, c2⟩ := ih (F r) (by rw [hFx, h]; rfl)
    exact ⟨n1 + n2, by omega, c1.trans c2⟩

theorem SpecC.congr {f g : Regs → Regs} {c c' : Regs → ℕ} {u : T} (h : SpecC f c u)
    (hfg : ∀ r, f r = g r) (hc : ∀ r, c' r ≤ c r) : SpecC g c' u := by
  intro t q r q' h1 h2
  obtain ⟨n, hn, hr⟩ := h t q r q' h1 h2
  exact ⟨n, (hc r).trans hn, by rw [← hfg]; exact hr⟩

theorem specC_branch {x : ℕ} {V S : Regs → Regs} {cv cs : Regs → ℕ} {v su : T}
    (hv : SpecC V cv v) (hs : (su = .nil ∧ ∀ r, S r = r) ∨ (su ≠ .nil ∧ SpecC S cs su)) :
    SpecC (fun r => if r x = 0 then S r else V (update r x (r x - 1))) (fun _ => 0)
      (branchT x v su) := by
  intro t q r q' hsub hq
  rcases hs with ⟨rfl, hid⟩ | ⟨hs0, hs⟩
  · rw [branchT, ite_eq_left rfl] at hsub
    have hl := sub_left t q _ _ hsub
    have hd := step_dnz hl r
    rw [norm_false] at hd
    by_cases h0 : r x = 0
    · rw [ite_eq_left h0, brk_false, hq, Option.map_some] at hd
      have c1 := CR.single (q := q) hl (prefix_append _ _) (by rw [norm_false]; exact hd)
      rw [norm_false] at c1
      exact ⟨_, Nat.zero_le _, by simpa [h0, hid] using c1⟩
    · rw [ite_eq_right h0, brk_false0, Option.map_some] at hd
      have c1 := CR.single (q := q) hl (prefix_append _ _) (by rw [norm_false]; exact hd)
      rw [norm_false] at c1
      obtain ⟨n2, -, h2⟩ := hv t (q ++ [true]) (update r x (r x - 1)) q' (sub_right t q _ _ hsub)
        (by rw [brk_true]; exact hq)
      rw [norm_true] at h2
      exact ⟨_, Nat.zero_le _, by simpa [h0] using c1.trans (h2.mono (prefix_append _ _))⟩
  · rw [branchT, ite_eq_right hs0] at hsub
    have hin := sub_left t q _ _ hsub
    have hl := sub_left t _ _ _ hin
    have hd := step_dnz hl r
    rw [norm_false, norm_false] at hd
    by_cases h0 : r x = 0
    · rw [ite_eq_left h0, brk_false, brk_false0, Option.map_some] at hd
      have c1 := CR.single (q := q) hl (by simp [List.prefix_append]) (by
        rw [norm_false, norm_false]; exact hd)
      rw [norm_false, norm_false] at c1
      obtain ⟨n2, -, h2⟩ := hs t (q ++ [true]) r q' (sub_right t q _ _ hsub)
        (by rw [brk_true]; exact hq)
      rw [norm_true] at h2
      exact ⟨_, Nat.zero_le _, by simpa [h0] using c1.trans (h2.mono (prefix_append _ _))⟩
    · rw [ite_eq_right h0, brk_false0, Option.map_some] at hd
      have c1 := CR.single (q := q) hl (by simp [List.prefix_append]) (by
        rw [norm_false, norm_false]; exact hd)
      rw [norm_false, norm_false] at c1
      have hU := sub_right t _ _ _ hin
      obtain ⟨n2, -, h2⟩ := hv t (q ++ [false] ++ [true] ++ [false]) (update r x (r x - 1))
        (q ++ [false] ++ [true] ++ [true]) (sub_left t _ _ _ hU) (brk_false0 _)
      rw [norm_false, norm_true] at h2
      have h3 := step_brk (sub_right t _ _ _ hU) (V (update r x (r x - 1)))
      rw [norm_true, brk_true, brk_true, brk_false, hq, Option.map_some] at h3
      have c3 := CR.single (q := q) (sub_right t _ _ _ hU) (by simp [List.prefix_append])
        (by rw [norm_true]; exact h3)
      rw [norm_true] at c3
      exact ⟨_, Nat.zero_le _, by
        simpa [h0] using (c1.trans (h2.mono (by simp [List.prefix_append]))).trans c3⟩

/-- **Counted correctness of the tree compiler.** -/
theorem comp_csC : ∀ s : St, Good s → CSC s (comp s)
  | .inc x, _ => .inr ⟨by simp [comp], specC_inc x⟩
  | .nop, _ => .inl ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | .dec x, _ => .inr ⟨by simp [comp], specC_dec x⟩
  | .seq s t, ⟨hs, ht⟩ => csC_seq (comp_csC s hs) (comp_csC t ht)
  | .rep x b, ⟨hW, hb⟩ => .inr ⟨loopT_ne _ _, specC_loop (comp_csC b hb) hW⟩
  | .ifz x s t, ⟨hs, ht⟩ => by
    have hv := csC_seq (s := .inc x) (.inr ⟨by simp, specC_inc x⟩) (comp_csC t ht)
    rcases hv with ⟨h, -⟩ | ⟨-, hv⟩
    · exact absurd h (T.c_ne_left _ (by simp))
    have hs' : (comp s = .nil ∧ ∀ r, sem s r = r) ∨ (comp s ≠ .nil ∧ SpecC (sem s) (cntLB s) (comp s)) := by
      rcases comp_csC s hs with ⟨h1, h2, -⟩ | h
      · exact .inl ⟨h1, h2⟩
      · exact .inr h
    refine .inr ⟨branchT_ne _ _ _, (specC_branch hv hs').congr (fun r => ?_) (fun r => by simp [cntLB])⟩
    simp only [sem]
    split_ifs with h
    · rfl
    · congr 1; funext z; simp only [update_apply]; split_ifs <;> subst_vars <;> omega
  | .ifzD x s t, ⟨hs, ht⟩ => by
    have hl : CSC (.rep x .nop) (loopT x .nil) :=
      .inr ⟨loopT_ne _ _, specC_loop (.inl ⟨rfl, fun _ => rfl, fun _ => rfl⟩) (by simp [St.W])⟩
    have hv := csC_seq hl (comp_csC t ht)
    rcases hv with ⟨h, -⟩ | ⟨-, hv⟩
    · exact absurd h (T.c_ne_left _ (loopT_ne _ _))
    have hs' : (comp s = .nil ∧ ∀ r, sem s r = r) ∨ (comp s ≠ .nil ∧ SpecC (sem s) (cntLB s) (comp s)) := by
      rcases comp_csC s hs with ⟨h1, h2, -⟩ | h
      · exact .inl ⟨h1, h2⟩
      · exact .inr h
    refine .inr ⟨branchT_ne _ _ _, (specC_branch hv hs').congr (fun r => ?_) (fun r => by simp [cntLB])⟩
    simp only [sem_seq, sem_rep_nop]
    simp only [sem]
    split_ifs with h
    · rfl
    · simp
  | .clr _, h => h.elim
  | .add _ _, h => h.elim
  | .mv _ _, h => h.elim
  | .mv2 _ _, h => h.elim

/-- **Counted correctness of `compile`.** -/
theorem compile_correctC {S : ℕ} {s : St} (hs : s.Ok S) (hne : compile S s ≠ .nil)
    (t : T) (q : List Bool) (r : Regs) (q' : List Bool) (h1 : sub t q = some (compile S s))
    (h2 : brk 0 q = some q') (h0 : r S = 0) :
    ∃ n, cntLB (desugar S (rassoc s)) r ≤ n ∧ CR t q ⟨norm q, r⟩ ⟨q', sem s r⟩ n := by
  rcases comp_csC _ (good_desugar S _ (Ok_rassoc hs)) with ⟨h, -⟩ | ⟨-, hsp⟩
  · exact absurd h hne
  · obtain ⟨n, hn, hr⟩ := hsp t q r q' h1 h2
    rw [sem_desugar S _ (Ok_rassoc hs) r h0, sem_rassoc] at hr
    exact ⟨n, hn, hr⟩

end IPT
end BBB
