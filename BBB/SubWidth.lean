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

private theorem not_full {s : St} (h : s.P.getLast? = some false) : ¬ QS s := by
  intro he
  rw [he.1] at h
  contradiction

private theorem guest_step {s t : St} {c : ℕ} {P' w : List Bool}
    (hd : dec s.P = some (P', w)) (ha : istep s = .next t c) :
    ¬ QS t ∧ Φ s + 1 ≤ Φ t ∧ ofBits t.P + 1 = ofBits s.P ∧
      t.flag = s.flag ∧ t.C = s.C := by
  obtain ⟨hv, hl⟩ := dec_val hd
  unfold istep at ha
  simp only [hd] at ha
  split at ha <;> cases ha
  · exact ⟨not_full (by simp [commit, List.replicate_succ']),
      by cases h : s.flag <;> simp [Φ, commit, hl, h],
      by rw [commit_val]; exact hv, rfl, rfl⟩
  · exact ⟨not_full (by simp [rollback]),
      by cases h : s.flag <;> simp [Φ, rollback, hl, h],
      by rw [rollback_val]; exact hv, rfl, rfl⟩

private theorem phi_step {s t : St} {c : ℕ} (ha : istep s = .next t c) : Φ s ≤ Φ t := by
  rcases hd : dec s.P with _ | ⟨P', w⟩
  · unfold istep at ha
    simp only [hd, qend] at ha
    cases hc : s.C with
    | zero =>
      by_cases h : s.flag = .last
      · simp [hc, h] at ha
      simp only [hc, h, ↓reduceIte] at ha
      cases ha
      simp [Φ, hc, Phase.next, h]
      omega
    | succ k =>
      simp only [hc] at ha
      cases ha
      simp [Φ, hc, merged]; omega
  exact (Nat.le_succ _).trans (guest_step hd ha).2.1

private theorem phi_path {i j : St} (h : IPath i j) : Φ i ≤ Φ j := by
  induction h with
  | refl => exact le_rfl
  | step ha _ ih => exact (phi_step ha).trans ih

private theorem final_last {i j : St} (p : IPath i j) (hf : i.flag = .last) (hc : i.C = 0)
    (hq : QS j) : i = j := by
  induction p with
  | refl => rfl
  | @step i j k c ha _ ih =>
    rcases hd : dec i.P with _ | ⟨P', w⟩
    · simp [istep, hd, qend, hf, hc] at ha
    obtain ⟨hn, -, -, hj, ht⟩ := guest_step hd ha
    have he := ih (hj.trans hf) (ht.trans hc) hq
    subst k; contradiction

/-- Every remaining predecessor of a guest query adds at least one
pair before the next query begins. -/
private theorem width_to_query {i z : St} (p : IPath i z) (qz : QS z) :
    i = z ∨ Φ i + ofBits i.P ≤ Φ z := by
  induction p with
  | refl => exact .inl rfl
  | @step i j z c ha p ih =>
    right
    rcases hd : dec i.P with _ | ⟨P', w⟩
    · rw [dec_none_iff.mp hd, Nat.add_zero]
      exact (phi_step ha).trans (phi_path p)
    obtain ⟨hn, hw, hv, -⟩ := guest_step hd ha
    rcases ih qz with rfl | h
    · contradiction
    omega

private theorem before_final {i z : St} (h : IPath s0 i) (q : QS i) (hz : Final z) :
    Φ i ≤ z.P.length + 2 ∧ (i = z ∨ i.P.length + 3 ≤ z.P.length) := by
  obtain ⟨p, qz, hf, hc⟩ := hz
  have eq : Φ z = z.P.length + 2 := by simp [Φ, hc, hf]
  have hip : IPath i z := by
    rcases comparable h p with hp | hp
    · exact hp
    · rw [final_last hp hf hc q]
      exact .refl _
  refine ⟨(phi_path hip).trans_eq eq, ?_⟩
  rcases width_to_query hip qz with h | h
  · exact .inl h
  right
  have big := phi_path p
  rw [eq, show Φ s0 = 8 from rfl] at big
  by_cases hsmall : i.P.length < 3
  · omega
  have hp : 2 ^ 3 ≤ 2 ^ i.P.length := Nat.pow_le_pow_right (by decide) (by omega)
  have := q.val
  rw [eq] at h
  unfold Φ at h
  omega

/-! ## Comparing the finite and ideal runs -/

/-- The programs agree until a halting program runs out of fuel. If
the unary counters also agree, the finite run is still following the
ideal path and we know exactly how much fuel it consumed.

Otherwise the ideal countdown is long enough to pay for every remaining
finite guest and all remaining fuel. At a query boundary the new ideal
program is then wider by at least the remaining fuel. -/
private structure Compared (f : ℕ) (s : St) (g : ℕ) (i : St) : Prop where
  flag : s.flag = i.flag
  ctr : s.C ≤ i.C
  mode : (s.P = i.P ∧ (s.C = i.C → ∃ c, f = c + g ∧ ICost s0 i c)) ∨
    (s.P.length + g + ofBits s.P ≤ i.P.length + G i.P ∧
      (QS s → QS i ∧ s.P.length + g ≤ i.P.length))

private theorem cost_add {i j : St} {c f g g' : ℕ}
    (hp : ∃ k, f = k + g ∧ ICost s0 i k) (ha : istep i = .next j c) (he : g = c + g') :
    ∃ k, f = k + g' ∧ ICost s0 j k := by
  obtain ⟨k, hk, h⟩ := hp
  exact ⟨k + (c + 0), by omega, h.trans (.next ha (.refl _))⟩

private theorem compare_guest {s t i : St} {f g g' : ℕ} {P' w : List Bool}
    (h : Compared f s g i) (hd : dec s.P = some (P', w))
    (ha : fstep g s = .next t g') : ∃ j, IPath i j ∧ Compared f t g' j := by
  unfold fstep St.need at ha
  split at ha
  · contradiction
  simp only [hd] at ha
  split at ha
  · contradiction
  obtain ⟨hv, hl⟩ := dec_val hd
  rcases h.mode with ⟨hp, hc⟩ | ⟨hb, -⟩
  · have hi : dec i.P = some (P', w) := by rw [← hp, hd]
    rcases hh : hr (guest P') with _ | r
    · simp only [hh] at ha
      cases ha
      have hs : istep i = .next (rollback i P') 0 := by simp [istep, hi, hh]
      exact ⟨_, .step hs (.refl _), h.flag, h.ctr,
        .inl ⟨rfl, fun he => cost_add (hc he) hs (by omega)⟩⟩
    · have hs : istep i = .next (commit i P' r) (1 + r) := by simp [istep, hi, hh]
      refine ⟨_, .step hs (.refl _), ?_⟩
      simp only [hh] at ha
      split at ha
      · cases ha
        exact ⟨h.flag, h.ctr, .inl ⟨rfl, fun he => cost_add (hc he) hs (by omega)⟩⟩
      · cases ha
        refine ⟨h.flag, h.ctr, .inr ⟨?_, fun hq => False.elim (not_full ?_ hq)⟩⟩
        · have hg := G_ge _ (commit i P' r).P rfl
          rw [commit_val] at hg
          rw [rollback_val]
          simp only [rollback, commit, List.length_append, List.length_nil, List.length_cons,
            List.length_replicate] at *
          omega
        · simp [rollback]
  · refine ⟨i, .refl i, ?_⟩
    split at ha
    · split at ha <;> cases ha
      · refine ⟨h.flag, h.ctr, .inr ⟨?_, fun hq => False.elim (not_full ?_ hq)⟩⟩
        · rw [commit_val]; simp [commit, hl]; omega
        · simp [commit, List.replicate_succ']
      · refine ⟨h.flag, h.ctr, .inr ⟨?_, fun hq => False.elim (not_full ?_ hq)⟩⟩
        · rw [rollback_val]; simp [rollback, hl]; omega
        · simp [rollback]
    · cases ha
      refine ⟨h.flag, h.ctr, .inr ⟨?_, fun hq => False.elim (not_full ?_ hq)⟩⟩
      · rw [rollback_val]; simp [rollback, hl]; omega
      · simp [rollback]

/-- An ideal round can have extra unary pairs at the promotion.
Exhaust them before changing phase. Each merge increases the width,
so equality of widths is possible only if there were no extra pairs. -/
private theorem advance : ∀ n (i : St), i.C = n → dec i.P = none →
    ∃ k, IPath i k ∧ dec k.P = none ∧ k.flag = i.flag ∧ k.C = 0 ∧
      (i = k ∨ i.P.length < k.P.length)
  | 0, i, hc, hd => ⟨i, .refl _, hd, rfl, hc, .inl rfl⟩
  | n+1, i, hc, hd => by
    let j : St := ⟨i.flag, n, merged i⟩
    have hs : istep i = .next j 0 := by simp [istep, hd, qend, qcost, hc, j]
    obtain ⟨u, p, hd', hf, hc', hw⟩ := countdown _ j rfl
    obtain ⟨k, q, hk, hf', h0, he⟩ := advance n u hc' hd'
    refine ⟨k, .step hs (p.trans q), hk, hf'.trans hf, h0, .inr ?_⟩
    simp only [j, merged, List.length_cons, List.length_replicate] at hw
    rcases he with rfl | he <;> omega

private theorem compare_boundary {s t i : St} {f g : ℕ}
    (pi : IPath s0 i) (hg0 : 0 < g) (hg : qcost s ≤ g) (hd : dec i.P = none) (hq : qend s = some t)
    (hf : s.flag = i.flag) (hc : s.C ≤ i.C)
    (hm : (s.P = i.P ∧ (s.C = i.C → ∃ c, f = c + g ∧ ICost s0 i c)) ∨
      s.P.length + g ≤ i.P.length) :
    ∃ j, IPath i j ∧ Compared f t (g - qcost s) j := by
  unfold qend at hq
  cases hs : s.C with
  | zero =>
    simp only [qcost, hs, ↓reduceIte] at hg ⊢
    simp only [hs] at hq
    split at hq
    · contradiction
    rename_i hb
    cases hq
    obtain ⟨k, p, hd', hf', hc', he⟩ := advance _ i rfl hd
    let j : St := ⟨s.flag.next, k.P.length - 2, [true]⟩
    have hn : istep k = .next j 1 := by simp [istep, hd', qend, qcost, hc', hf', ← hf, hb, j]
    have hi : i.P.length ≤ k.P.length := by rcases he with rfl | he <;> omega
    refine ⟨_, p.trans (.step hn (.refl _)), rfl, ?_, .inl ⟨rfl, ?_⟩⟩
    · change s.P.length - 2 ≤ k.P.length - 2
      rcases hm with ⟨hp, -⟩ | hw
      · rw [hp]; omega
      · omega
    · intro hEq
      change s.P.length - 2 = k.P.length - 2 at hEq
      have hk := phi_path (pi.trans p)
      rw [show Φ s0 = 8 from rfl, Φ, hc', hf', ← hf, ite_eq_right hb] at hk
      rcases hm with ⟨hp, hcost⟩ | hw
      · rw [hp] at hEq
        rcases he with rfl | he
        · exact cost_add (hcost (by omega)) hn (by omega)
        · omega
      · omega
  | succ k =>
    simp only [qcost, hs, Nat.succ_ne_zero, ↓reduceIte, Nat.sub_zero]
    simp only [hs] at hq
    cases hq
    obtain ⟨l, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show i.C ≠ 0 by omega)
    let j : St := ⟨i.flag, l, merged i⟩
    have hn : istep i = .next j 0 := by simp [istep, hd, qend, qcost, hi, j]
    refine ⟨_, .step hn (.refl _), hf, show k ≤ l by omega, ?_⟩
    rcases hm with ⟨hp, hcost⟩ | hw
    · refine .inl ⟨by simp [j, merged, hp], ?_⟩
      intro heq
      change k = l at heq
      exact cost_add (hcost (by omega)) hn (by omega)
    · have hj : QS j := qsMerged (by omega)
      have hl : (merged s).length + g ≤ j.P.length := by simp [j, merged]; omega
      refine .inr ⟨?_, fun _ => ⟨hj, hl⟩⟩
      have h1 : 2 ^ ((merged s).length + 1) ≤ 2 ^ j.P.length :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at h1
      have : 2 ^ 1 ≤ 2 ^ (merged s).length :=
        Nat.pow_le_pow_right (by decide) (by simp [merged])
      have h2 := ofBits_lt (merged s)
      have h3 := G_grow hj
      change (merged s).length + g + ofBits (merged s) ≤ _
      omega

private theorem compare_step {s t i : St} {f g g' : ℕ}
    (pi : IPath s0 i) (h : Compared f s g i) (ha : fstep g s = .next t g') :
    ∃ j, IPath i j ∧ Compared f t g' j := by
  rcases hd : dec s.P with _ | ⟨P', w⟩
  · unfold fstep at ha
    split at ha
    · contradiction
    simp only [hd] at ha
    split at ha
    · rename_i t' hq
      split at ha
      · contradiction
      rename_i hng
      have hg := le_of_not_gt hng
      cases ha
      rcases h.mode with hm | ⟨hm, -⟩
      · have hi : dec i.P = none := by rw [← hm.1, hd]
        exact compare_boundary pi (by omega) hg hi hq h.flag h.ctr (.inl hm)
      · obtain ⟨k, p, hd', hf, hc, hw⟩ := countdown _ i rfl
        obtain ⟨j, p', hj⟩ := compare_boundary (f := f) (pi.trans p) (by omega) hg hd' hq
          (h.flag.trans hf.symm) (by rw [hc]; exact h.ctr)
          (.inr (by omega))
        exact ⟨j, p.trans p', hj⟩
    · contradiction
  exact compare_guest h hd ha

private theorem compare_path {s t : St} {f g g' : ℕ} (p : FPath s g t g') :
    ∀ {i : St}, IPath s0 i → Compared f s g i → ∃ j, IPath i j ∧ Compared f t g' j := by
  induction p with
  | refl => exact fun _ h => ⟨_, .refl _, h⟩
  | next ha _ ih =>
    intro i pi h
    obtain ⟨k, p, hk⟩ := compare_step pi h ha
    obtain ⟨j, p', hj⟩ := ih (pi.trans p) hk
    exact ⟨j, p.trans p', hj⟩

/-- At a query boundary, the finite program is at least three bits shorter
than the final ideal one whenever the finite run has three fuel pairs,
unless it has reached the same final query along the ideal path. -/
theorem query_width {z : St} (hz : Final z) {u : St} {f g : ℕ}
    (hp : FPath s0 f u g) (hu : QS u) :
    Φ u ≤ 2 * z.P.length + 4 ∧
    ((3 ≤ g → u.P.length + 3 ≤ z.P.length) ∨
      (u = z ∧ ∃ c, f = c + g ∧ ICost s0 z c)) := by
  have h0 : Compared f s0 f s0 :=
    ⟨rfl, le_rfl, .inl ⟨rfl, fun _ => ⟨0, by omega, .refl _⟩⟩⟩
  obtain ⟨i, pi, hi⟩ := compare_path hp (.refl _) h0
  have hc := hi.ctr
  have huΦ : Φ u ≤ u.C + u.P.length + 2 := by unfold Φ; split <;> omega
  rcases hi.mode with ⟨hp', hcost⟩ | ⟨-, hb⟩
  · have hq : QS i := by unfold QS; rw [← hp']; exact hu
    obtain ⟨hm, he | he⟩ := before_final pi hq hz
    · subst i
      have hf := hi.flag
      have hz0 := hz.2.2.2
      have he : u.C = z.C := by omega
      have hu' : u = z := by cases u; cases z; simp_all
      exact ⟨by rw [hu']; omega, .inr ⟨hu', hcost he⟩⟩
    · have := congrArg List.length hp'
      exact ⟨by unfold Φ at hm; omega, .inl (by omega)⟩
  · obtain ⟨hq, hw⟩ := hb hu
    obtain ⟨hm, he | he⟩ := before_final pi hq hz
    · subst i
      exact ⟨by unfold Φ at hm; omega, .inl (by omega)⟩
    · exact ⟨by unfold Φ at hm; omega, .inl (by omega)⟩

end Sub
end BBB
