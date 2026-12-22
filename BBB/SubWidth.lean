import BBB.SubChain

/-!
# Bounding finite queries by the last ideal query

Each rollback adds one pair to the tape, so a fuel bound alone does not
bound the width of the program counters. Up to the first rollback of a
halting guest, the two rounds have identical programs and commit equally
many pairs. At that rollback the ideal guest commits enough to cover
the remaining fuel. We can then charge every subsequent rollback in
the query to a distinct predecessor of the finite program.

At the next query, the ideal program is wider by at least the remaining
fuel. Its leading ones ensure enough committed pairs to repeat the same
comparison, even if the finite query and the ideal one now differ.
-/

namespace BBB
namespace Sub

open V2

/-- A finite sequence of steps in a round with bounded fuel. -/
inductive FPath : St → ℕ → St → ℕ → Prop
  | refl (s : St) (g : ℕ) : FPath s g s g
  | next {s s' t : St} {g g' f : ℕ} :
      fstep g s = .next s' g' → FPath s' g' t f → FPath s g t f

theorem FPath.trans {s u t : St} {g g' f : ℕ}
    (h : FPath s g u g') (h' : FPath u g' t f) : FPath s g t f := by
  induction h with
  | refl => exact h'
  | next a _ ih => exact .next a (ih h')

/-! ## Ideal widths -/

/-- Each predecessor commits at least one pair. -/
private theorem commits_ge : ∀ n (P : List Bool), ofBits P = n → n ≤ G P
  | 0, _, _ => Nat.zero_le _
  | n + 1, P, h => by
    obtain ⟨P', w, hd⟩ := dec_some_of (show ofBits P ≠ 0 by omega)
    have hv := (dec_val hd).1
    have := commits_ge n P' (by omega)
    rw [G_some hd]
    unfold usage
    split <;> omega

/-- Even if every counter bit is false, the committed pairs cover the
renaming that replaces a false bit by the program and three separators. -/
private def Large (i : St) : Prop :=
  i.P.length + i.C.length + 1 ≤ i.com.length + G i.P ∧
  4 ≤ i.P.length ∧ i.C.length ≤ i.P.length + 1

private theorem reserve (n : ℕ) (h : 4 ≤ n) : 2 * n + 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

private theorem large_of_high {i : St} (h : High i.P) (hw : 4 ≤ i.P.length)
    (hc : i.C.length ≤ i.P.length + 1) : Large i := by
  have := G_grow h
  have := reserve _ hw
  exact ⟨by omega, hw, hc⟩

private theorem large_start : Large s0 :=
  large_of_high ⟨[false], 4, rfl, by decide, by decide⟩ (by decide) (by decide)

private theorem large_end {i j : St} (h : Large i) (hd : dec i.P = none)
    (hq : qend i = some j) :
    High j.P ∧ i.P.length ≤ j.P.length ∧ j.C.length ≤ j.P.length + 1 := by
  obtain ⟨hl, _, hc⟩ := h
  rw [G_none hd] at hl
  unfold qend at hq
  rcases he : i.C with _ | ⟨x, C'⟩ <;> simp only [he] at hq
  · split at hq
    · contradiction
    cases hq
    refine ⟨⟨[], i.com.length, rfl, Nat.zero_le _, by omega⟩, ?_, ?_⟩ <;> simp <;> omega
  · rw [he, List.length_cons] at hc hl
    cases x <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq <;> cases hq
    · refine ⟨⟨[], i.com.length, rfl, Nat.zero_le _, by omega⟩, ?_, ?_⟩ <;> simp <;> omega
    refine ⟨⟨List.replicate i.P.length false ++ [false, false], i.com.length + 1, ?_, ?_,
      by omega⟩, ?_, ?_⟩
    · simp [merged, normCom, List.replicate_succ]
    · simp; omega
    · simp [merged]
    · simp [merged]; omega

private theorem large_step {i j : St} {c : ℕ} (h : Large i) (ha : istep i = .next j c) :
    Large j ∧ i.P.length ≤ j.P.length := by
  unfold istep at ha
  rcases hd : dec i.P with _ | ⟨P', w⟩ <;> simp only [hd] at ha
  · split at ha
    · rename_i k hq
      cases ha
      obtain ⟨hp, hl, hc⟩ := large_end h hd hq
      exact ⟨large_of_high hp (h.2.1.trans hl) hc, hl⟩
    · contradiction
  obtain ⟨hl,hw,hc⟩ := h
  have hv := (dec_val hd).2
  rw [G_some hd] at hl
  unfold usage at hl
  rcases hh : hr (P'.reverse ++ [false]) with _ | r <;>
    simp only [hh] at ha hl <;> cases ha <;>
    simp [Large, commit, rollback, hv] <;> omega

private theorem large_path {i j : St} (p : IPath i j) (h : Large i) :
    Large j ∧ i.P.length ≤ j.P.length := by
  induction p with
  | refl => exact ⟨h, le_rfl⟩
  | step ha _ ih =>
    obtain ⟨hl,hw⟩ := large_step h ha
    obtain ⟨hj,hw'⟩ := ih hl
    exact ⟨hj, hw.trans hw'⟩

private theorem comparable {i j k : St} (h : IPath i j) (h' : IPath i k) :
    IPath j k ∨ IPath k j := by
  induction h with
  | refl => exact Or.inl h'
  | step ha p ih =>
    cases h' with
    | refl => exact Or.inr (.step ha p)
    | step hb q =>
      rw [ha] at hb
      cases hb
      exact ih q

private theorem last_width {i j : St} (p : IPath i j) (hf : i.flag = true) (hc : i.C = []) :
    j.P.length = i.P.length := by
  induction p with
  | refl => rfl
  | @step i j k c ha _ ih =>
    unfold istep at ha
    rcases hd : dec i.P with _ | ⟨P',w⟩
    · simp [hd, qend, hf, hc] at ha
    simp only [hd] at ha
    split at ha <;> cases ha <;> exact (ih hf hc).trans (dec_val hd).2

/-! ## Comparing the two rounds -/

/-- The extra renaming takes place only in the first query. Since both
rounds start at the same width, it gives them equal unary counters. -/
private def Aligned (c d : List Bool) (x y : ℕ) : Prop :=
  (false ∉ c ∧ false ∉ d) ∨ c = [false] ∧ d = [false] ∧ x = y

/-- The first pass has equal numbers of queries. The second pass may
have fewer in the finite round. Within one query the two states either
agree, or the ideal committed pairs cover all the finite commitments,
remaining fuel and at most one rollback per remaining program. -/
private structure Compared (s : St) (g : ℕ) (i : St) : Prop where
  flag : s.flag = i.flag
  ctr : s.C.length ≤ i.C.length
  first : s.flag = false → s.C.length = i.C.length
  aligned : Aligned s.C i.C s.P.length i.P.length
  width : s.P.length ≤ i.P.length
  mode : (s.P = i.P ∧ s.com.length = i.com.length) ∨
    s.com.length + g + ofBits s.P ≤ i.com.length + G i.P

private theorem compare_guest {s t i : St} {g f : ℕ} {P' w : List Bool}
    (h : Compared s g i) (hd : dec s.P = some (P', w))
    (ha : fstep g s = .next t f) : ∃ j, IPath i j ∧ Compared t f j := by
  have h2 : 2 ≤ g := by
    by_contra! h2
    unfold fstep St.need at ha
    rw [ite_eq_left h2] at ha
    split at ha <;> contradiction
  unfold fstep St.need at ha
  simp only [ite_eq_right (not_lt.mpr h2), hd] at ha
  obtain ⟨hv,hl⟩ := dec_val hd
  have h₁ : Aligned s.C i.C P'.length i.P.length := by rw [hl]; exact h.aligned
  rcases h.mode with ⟨hp,hc⟩ | hb
  · have hi : dec i.P = some (P',w) := hp ▸ hd
    have h₂ : Aligned s.C i.C P'.length P'.length := by
      rw [hl, hp] at h₁ ⊢
      exact h₁
    rcases hh : hr (P'.reverse ++ [false]) with _ | r
    · simp only [hh] at ha
      cases ha
      have hs : istep i = .next (rollback i P') 0 := by simp [istep, hi, hh]
      exact ⟨_, .step hs (.refl _),
        h.flag, h.ctr, h.first, h₂, le_rfl, .inl ⟨rfl, by simp [rollback, hc]⟩⟩
    · have hs : istep i = .next (commit i P' r) (i.need + r) := by simp [istep, hi, hh]
      refine ⟨_, .step hs (.refl _), ?_⟩
      simp only [hh] at ha
      split at ha <;> cases ha
      · exact ⟨h.flag, h.ctr, h.first, h₂, le_rfl, .inl ⟨rfl, by simp [commit, hc]⟩⟩
      · refine ⟨h.flag, h.ctr, h.first, h₂, le_rfl, .inr ?_⟩
        have := commits_ge _ P' rfl
        simp [rollback, commit, hc]
        omega
  · refine ⟨i, .refl i, ?_⟩
    have hw := hl.le.trans h.width
    split at ha
    · split at ha <;> cases ha <;>
        refine ⟨h.flag, h.ctr, h.first, h₁, hw, .inr ?_⟩ <;>
        simp [commit, rollback] <;> omega
    · cases ha
      refine ⟨h.flag, h.ctr, h.first, h₁, hw, .inr ?_⟩
      simp [rollback]
      omega

private theorem pow_fuel (p f : ℕ) : 2 ^ p + f ≤ 2 ^ (p + f) := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [← Nat.add_assoc p f 1, pow_succ]
    have := Nat.one_le_two_pow (n := p + f)
    omega

private theorem compare_fresh {s i : St} {g : ℕ}
    (hs : s.com = []) (hi : i.com = []) (hh : High i.P)
    (hf : s.flag = i.flag) (hc : s.C.length ≤ i.C.length)
    (he : s.flag = false → s.C.length = i.C.length)
    (ha : false ∉ s.C ∧ false ∉ i.C)
    (hp : s.P = i.P ∨ s.P.length + g ≤ i.P.length) : Compared s g i := by
  rcases hp with hp | hp
  · exact ⟨hf, hc, he, .inl ha, by rw [hp], .inl ⟨hp, by rw [hs, hi]⟩⟩
  refine ⟨hf, hc, he, .inl ha, by omega, .inr ?_⟩
  have := (pow_fuel _ _).trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hp).trans (G_grow hh))
  have := ofBits_lt s.P
  rw [hs, hi, List.length_nil]
  omega

/-- At a query boundary the two rounds perform the same kind of
transition. The finite counter can run out first only on the last pass,
in which case it has no successor. -/
private theorem compare_boundary {s t i : St} {g : ℕ}
    (hl : Large i) (hd : dec i.P = none) (hq : qend s = some t)
    (hf : s.flag = i.flag) (hc : s.C.length ≤ i.C.length)
    (he : s.flag = false → s.C.length = i.C.length)
    (hw : s.P.length ≤ i.P.length)
    (ha : Aligned s.C i.C s.P.length i.P.length)
    (hm : (s.P.length = i.P.length ∧ s.com.length = i.com.length) ∨
      s.com.length + g ≤ i.com.length) :
    ∃ j, IPath i j ∧ Compared t g j := by
  unfold qend at hq
  rcases hs : s.C with _ | ⟨x, C⟩ <;> simp only [hs] at hq
  · cases hb : s.flag <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hq
    · cases hq
      have hi : i.C = [] := List.length_eq_zero_iff.mp (by rw [← he hb, hs]; rfl)
      let j : St := ⟨true, List.replicate (i.P.length + 2) true, normCom i, []⟩
      have hj : qend i = some j := by simp [qend, hi, ← hf, hb, j]
      have hn : istep i = .next j i.need := by simp [istep, hd, hj]
      refine ⟨j, .step hn (.refl _),
        compare_fresh rfl rfl (large_end hl hd hj).1 rfl ?_ (by simp) (by simp [j]) ?_⟩
      · simpa [j] using hw
      · rcases hm with ⟨_,hm⟩ | hm
        · left; simp [j, normCom, hm]
        · right; simpa [j] using hm
    · contradiction
  · rw [hs, List.length_cons] at hc
    rcases hi : i.C with _ | ⟨y, D⟩
    · simp [hi] at hc
    rw [hi, List.length_cons] at hc
    rcases ha with ⟨hsu, hiu⟩ | ⟨hsu, hiu, hp⟩
    · simp only [hs, List.mem_cons, not_or] at hsu
      simp only [hi, List.mem_cons, not_or] at hiu
      have hx : x = true := Bool.eq_true_of_ne_false (Ne.symm hsu.1)
      have hy : y = true := Bool.eq_true_of_ne_false (Ne.symm hiu.1)
      simp only [hx, ↓reduceIte] at hq
      cases hq
      let j : St := ⟨i.flag, D, merged i, []⟩
      have hj : qend i = some j := by simp [qend, hi, hy, j]
      have hn : istep i = .next j i.need := by simp [istep, hd, hj]
      refine ⟨j, .step hn (.refl _),
        compare_fresh rfl rfl (large_end hl hd hj).1 hf (Nat.le_of_succ_le_succ hc)
          ?_ ⟨hsu.2, hiu.2⟩ ?_⟩
      · intro hv
        have := he hv
        rw [hs, hi, List.length_cons, List.length_cons] at this
        exact Nat.succ.inj this
      · rcases hm with ⟨hp,hm⟩ | hm
        · left; simp [j, merged, normCom, hp, hm]
        · right; simp [j, merged]; omega
    · obtain ⟨rfl, rfl⟩ := List.cons.inj (hs.symm.trans hsu)
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at hq
      cases hq
      let j : St := ⟨i.flag, List.replicate (i.P.length + 3) true, normCom i, []⟩
      have hj : qend i = some j := by simp [qend, hiu, j]
      have hn : istep i = .next j i.need := by simp [istep, hd, hj]
      refine ⟨j, .step hn (.refl _), compare_fresh rfl rfl (large_end hl hd hj).1 hf
        (by simp [j, hp]) (by simp [j, hp]) (by simp [j]) ?_⟩
      rcases hm with ⟨_,hm⟩ | hm
      · left; simp [j, normCom, hm]
      · right; simpa [j] using hm

private theorem compare_step {s t i : St} {g f : ℕ}
    (hl : Large i) (h : Compared s g i) (ha : fstep g s = .next t f) :
    ∃ j, IPath i j ∧ Compared t f j := by
  rcases hd : dec s.P with _ | ⟨P', w⟩
  · unfold fstep at ha
    split at ha
    · split at ha <;> contradiction
    simp only [hd] at ha
    split at ha
    · rename_i u hq
      cases ha
      obtain ⟨k, p, hd', hf, hc, hw, hm⟩ := countdown _ i rfl
      have hm' : (s.P.length = k.P.length ∧ s.com.length = k.com.length) ∨
          s.com.length + (g - s.need) ≤ k.com.length := by
        rcases h.mode with ⟨hp, hm'⟩ | hm'
        · have hdi : dec i.P = none := by rwa [← hp]
          left
          rw [hw, hm, G_none hdi, hp, hm', Nat.add_zero]
          exact ⟨rfl, rfl⟩
        · right; omega
      obtain ⟨j, p', hj⟩ := compare_boundary (large_path p hl).1 hd' hq
        (h.flag.trans hf.symm) (by rw [hc]; exact h.ctr)
        (by rw [hc]; exact h.first) (by rw [hw]; exact h.width)
        (by rw [hc, hw]; exact h.aligned) hm'
      exact ⟨j, p.trans p', hj⟩
    · contradiction
  exact compare_guest h hd ha

private theorem compare_path {s t : St} {g f : ℕ} (p : FPath s g t f) :
    ∀ {i : St}, Large i → Compared s g i → ∃ j, IPath i j ∧ Compared t f j := by
  induction p with
  | refl => exact fun _ h => ⟨_, .refl _, h⟩
  | next ha _ ih =>
    intro i hl h
    obtain ⟨k, p, hk⟩ := compare_step hl h ha
    obtain ⟨j, p', hj⟩ := ih (large_path p hl).1 hk
    exact ⟨j, p.trans p', hj⟩

/-- At every point of every finite round the program width is at most
the width of the last ideal query. The counter is at most one pair longer. -/
theorem width_bound {z : St} (hz : Final z) {s : St} {g f : ℕ} (hp : FPath s0 g s f) :
    s.P.length ≤ z.P.length ∧ s.C.length ≤ z.P.length + 1 := by
  have h0 : Compared s0 g s0 :=
    ⟨rfl, le_rfl, fun _ => rfl, .inr ⟨rfl, rfl, rfl⟩, le_rfl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨i, hi, h⟩ := compare_path hp large_start h0
  have hw : i.P.length ≤ z.P.length := by
    rcases comparable hi hz.1 with p | p
    · exact (large_path p (large_path hi large_start).1).2
    · exact (last_width p hz.2.2.1 hz.2.2.2).le
  exact ⟨h.width.trans hw, (h.ctr.trans (large_path hi large_start).1.2.2).trans
    (Nat.add_le_add_right hw 1)⟩

end Sub
end BBB
