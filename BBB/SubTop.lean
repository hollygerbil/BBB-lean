import BBB.SubCode
import BBB.SubBudget
import BBB.SubTstar
import BBB.SubWriter
import BBB.BeepBound
import BBB.IPSmall

/-!
# Concrete rounds and the lower bound

A round starts at a marker followed by fuel. The writer constructs a
unary counter of four and the empty initial program. The budget is the
number of pairs available to commit guest records. It grows at each
restart, including the restarts after quiet rounds.
-/

namespace BBB
namespace Sub

open V2

theorem rounds {f : ℕ} {s : St} {e : Bool} (h : FEnd f s e) :
    ∀ (a : GCfg (Fin 49)) (b : ℤ), Good s.P → Located s f b a →
    ∃ t f' d, FPath s f t f' ∧ d ≤ 4 ∧
      (if e then Bp else Rq) a (K (Φ t + f' + 6 + d) (b - 4)) := by
  induction h with
  | @beep f s h =>
    intro a b _ hl
    obtain ⟨d, hd, hh⟩ := code_beep hl h
    exact ⟨s, f, d, .refl _ _, hd, hh⟩
  | @quiet f s h =>
    intro a b _ hl
    exact ⟨s, f, 1, .refl _ _, by decide, code_quiet hl h⟩
  | @next f f' s s' e h _ ih =>
    intro a b hg hl
    obtain ⟨hg', a', h1, hl'⟩ := code_next hg hl h
    obtain ⟨t, f'', d, p, hd, h2⟩ := ih a' b hg' hl'
    refine ⟨t, f'', d, .next h p, hd, ?_⟩
    cases e
    · exact h1.trans h2
    · exact h1.bp h2

def Kst (g : ℕ) (b : ℤ) : GCfg (Fin 49) := K (g + 7) b

/-- No mark can be farther to the right of the head than the number
of steps since the start on blank tape. -/
private theorem mark_time (n : ℕ) (a : ℤ) (h : (Mm.step^[n] Mm.init).tape a = true) :
    a ≤ (Mm.step^[n] Mm.init).head + n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    generalize Mm.step^[n] Mm.init = x at *
    unfold GTM.step at h ⊢
    cases hx : x.state <;> simp only [hx] at h ⊢
    · exact (ih h).trans (by omega)
    by_cases ha : a = x.head
    · split_ifs <;> omega
    rw [Function.update_of_ne ha] at h
    have := ih h
    split_ifs <;> omega

theorem budget_time {g t : ℕ} {b : ℤ} (h : Mm.step^[t] Mm.init = Kst g b) : g ≤ t := by
  let L := List.replicate (g + 5) fuelP ++ [Sp, blank]
  have hv := tapeOf_v b L fuelP []
  have hL : L.reverse ++ [fuelP] = blank :: Sp :: List.replicate (g + 7 - 1) fuelP := by
    simp only [L, List.reverse_append, List.reverse_replicate, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append]
    rw [← List.replicate_succ']
    rfl
  rw [hL] at hv
  have hm := mark_time t (b + 2 * L.length + 1) (by
    rw [h]; simpa only [Kst, K, zc, List.nil_append, List.reverse_nil] using hv)
  rw [h] at hm
  simp [Kst, K, zc, L] at hm
  omega

/-- Account for the pairs recovered from the payload and the header. -/
def Growth (g g' : ℕ) : Prop :=
  ∃ t f d, FPath s0 g t f ∧ d ≤ 4 ∧ g' + 7 = Φ t + f + 6 + d

theorem Growth.lt {g g' : ℕ} (h : Growth g g') : g < g' := by
  obtain ⟨t, f, d, p, _, he⟩ := h
  have := p.lower
  have : Φ s0 = 4 := rfl
  omega

theorem round_s0 {g : ℕ} {e : Bool} (hg : 2 ≤ g) (h : FEnd g s0 e) (b : ℤ) :
    ∃ g' b', Growth g g' ∧
    (e = true → ∃ x n, 1 ≤ n ∧ RR (Kst g b) x n false ∧
      x.state = some qb ∧ Ra x (Kst g' b')) ∧
    (e = false → ∃ n, 1 ≤ n ∧ RR (Kst g b) (Kst g' b') n false) := by
  obtain ⟨n, hw⟩ := writer (g-2) b
  rw [show g-2+9 = g+7 by omega] at hw
  have hn : 1 ≤ n := by
    by_contra hl
    have h0 := congrArg GCfg.state hw.1
    rw [show n = 0 by omega] at h0
    simp only [Function.iterate_zero_apply, K, ready, zc] at h0
    exact absurd h0 (by decide)
  have hl : Located s0 g (b-4) (ready false 4 [] true (g-2) (b-4)) := by
    simp [Located, layout, s0, hg, show g ≠ 0 by omega]
  obtain ⟨t, f', d, p, hd, hR⟩ := rounds h _ _ good_initial hl
  let g' := Φ t + f' + 6 + d - 7
  have he : g' + 7 = Φ t + f' + 6 + d := by have := p.lower; unfold g'; omega
  refine ⟨g', b-4-4, ⟨t, f', d, p, hd, he⟩, ?_⟩
  rw [← he] at hR
  cases e
  · obtain ⟨m, h2⟩ := hR
    exact ⟨by simp, fun _ => ⟨n + m, by omega, hw.trans' h2⟩⟩
  · obtain ⟨x, ⟨m, h2⟩, hx, h3⟩ := hR
    exact ⟨fun _ => ⟨x, n + m, by omega, hw.trans' h2, hx, h3⟩, by simp⟩

/-- Reach a budget at least as large as the target. Keep a witness
for the last jump across the target, to control the overshoot. -/
theorem starts (target : ℕ) :
    ∃ g t b, 2 ≤ g ∧ target ≤ g ∧ Mm.step^[t] Mm.init = Kst g b ∧
      (g = 3 ∨ ∃ i, i < target ∧ Growth i g) := by
  induction target with
  | zero =>
    obtain ⟨n, _, h⟩ := preRound
    exact ⟨3, n, -13, by decide, by decide, h.1, .inl rfl⟩
  | succ k ih =>
    obtain ⟨g, t, b, hg, hu, hs, hp⟩ := ih
    by_cases hkg : k < g
    · refine ⟨g, t, b, hg, hkg, hs, ?_⟩
      rcases hp with hp | ⟨i, hi, hp⟩
      · exact .inl hp
      · exact .inr ⟨i, by omega, hp⟩
    obtain ⟨e, he⟩ := fterm s0 g
    obtain ⟨g', b', hr, i1, i2⟩ := round_s0 hg he b
    have := hr.lt
    cases e
    · obtain ⟨n, _, h⟩ := i2 rfl
      exact ⟨g', n + t, b', by omega, by omega, by
        rw [Function.iterate_add_apply, hs, h.1], .inr ⟨g, by omega, hr⟩⟩
    · obtain ⟨x, n, _, h1, -, ⟨n2, _, h2⟩⟩ := i1 rfl
      exact ⟨g', (n2 + n) + t, b', by omega, by omega, by
        rw [Function.iterate_add_apply, hs, Function.iterate_add_apply, h1.1, h2.1],
        .inr ⟨g, by omega, hr⟩⟩

/-- Every round at or above the ideal budget is quiet. -/
theorem quiet_after {T : ℕ} (hT : IReach s0 T) :
    ∀ j g t b, T ≤ g → Mm.step^[t] Mm.init = Kst g b →
      ∀ τ < j, (Mm.step^[τ + t] Mm.init).state ≠ some qb
  | 0 => by intros; omega
  | j + 1 => by
    intro g t b hg hs τ hτ
    obtain ⟨g', a, hr, _, hq⟩ := round_s0 ((need_le hT).trans hg) (quiet_of hT g hg) b
    have hl := hr.lt
    obtain ⟨n, hn, h⟩ := hq rfl
    by_cases hτn : τ < n
    · rw [Function.iterate_add_apply, hs]
      intro hc
      have := h.2.2 ⟨τ, hτn, hc⟩
      simp at this
    · have hs' : Mm.step^[n + t] Mm.init = Kst g' a := by
        rw [Function.iterate_add_apply, hs, h.1]
      have := quiet_after hT j g' (n + t) a (by omega) hs' (τ - n) (by omega)
      rwa [show τ - n + (n + t) = τ + t by omega] at this

/-- **The 49-state machine beats `BB^[BB N] N` for `49 ≤ N ≤ 400`.** -/
theorem BBB_gt_iterBB_sub {N : ℕ} (hN : 49 ≤ N) (hN' : N ≤ 400) : BB^[BB N] N < BBB N := by
  obtain ⟨T, hT⟩ := iterm s0
  obtain ⟨z, hz, hgoal, hbig⟩ := Tstar_bounds hN'
  have hw : 8 ≤ z.P.length := le_trans (by decide) hbig
  obtain ⟨gT, tT, bT, -, hgT, hsT, -⟩ := starts T
  have hfin : {τ | (Mm.cfgAt τ).state = some qb}.Finite := by
    refine (Set.finite_lt_nat tT).subset ?_
    intro τ hτ
    simp only [Set.mem_ofPred_eq] at hτ ⊢
    by_contra hlt
    push Not at hlt
    have := quiet_after hT (τ - tT + 1) gT tT bT hgT hsT (τ - tT) (by omega)
    rw [show τ - tT + tT = τ by omega] at this
    exact this hτ
  -- Start inside the initial block of deletes of the last query.
  obtain ⟨c, hc, hi⟩ := hz.interval (by omega)
  obtain ⟨g, t, b, hg, hl, hs, hp⟩ := starts (c + z.P.length + 1)
  have hu : g + 2 ≤ c + 2 * 2^(z.P.length-2) := by
    rcases hp with he | ⟨i, hi', u, f, d, p, hd, he⟩
    · omega
    have := budget_bound hz hw hc (by omega : i ≤ c + z.P.length) p
    have := width_room _ hw
    omega
  have hb := hi g (by omega) hu
  obtain ⟨_, _, _, h1, _⟩ := round_s0 hg hb b
  obtain ⟨x, n, hn, hr, hx, _⟩ := h1 rfl
  have h0 : (Mm.cfgAt (n + t)).state = some qb := by
    unfold GTM.cfgAt; rw [Function.iterate_add_apply, hs, hr.1]; exact hx
  have ht := budget_time hs
  have := le_BBB_of_beep Mm qb hfin h0 (N := N) (by simp; omega)
  omega

/-- **Main result: `BB^[BB N] N < BBB N` for every `N ≥ 49`.** -/
theorem BBB_gt_iterBB_49 : ∀ N ≥ 49, BB^[BB N] N < BBB N := fun N hN => by
  by_cases h : N ≤ 400
  · exact BBB_gt_iterBB_sub hN h
  · exact BBB_gt_iterBB_400 N (by omega)

/-- The same in the literature convention (one-based last-beep score). -/
theorem BBBlit_gt_iterBB_49 : ∀ N ≥ 49, BB^[BB N] N < BBBlit N := fun N hN =>
  lt_of_lt_of_le (BBB_gt_iterBB_49 N hN) (BBB_le_BBBlit N)

theorem BBB_gt_iterBB_50 : ∀ N ≥ 50, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_49 N (by omega)

theorem BBBlit_gt_iterBB_50 : ∀ N ≥ 50, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_49 N (by omega)

theorem BBB_gt_iterBB_52 : ∀ N ≥ 52, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_49 N (by omega)

theorem BBBlit_gt_iterBB_52 : ∀ N ≥ 52, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_49 N (by omega)

theorem BBB_gt_iterBB_53 : ∀ N ≥ 53, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_49 N (by omega)

theorem BBBlit_gt_iterBB_53 : ∀ N ≥ 53, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_49 N (by omega)

theorem BBB_gt_iterBB_54 : ∀ N ≥ 54, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_49 N (by omega)

theorem BBBlit_gt_iterBB_54 : ∀ N ≥ 54, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_49 N (by omega)

theorem BBB_gt_iterBB_55 : ∀ N ≥ 55, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_49 N (by omega)

theorem BBBlit_gt_iterBB_55 : ∀ N ≥ 55, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_49 N (by omega)

theorem BBB_gt_iterBB_56 : ∀ N ≥ 56, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_49 N (by omega)

theorem BBBlit_gt_iterBB_56 : ∀ N ≥ 56, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_49 N (by omega)

theorem BBB_gt_iterBB_57 : ∀ N ≥ 57, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_49 N (by omega)

theorem BBBlit_gt_iterBB_57 : ∀ N ≥ 57, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_49 N (by omega)

theorem BBB_gt_iterBB_63 : ∀ N ≥ 63, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_49 N (by omega)

theorem BBBlit_gt_iterBB_63 : ∀ N ≥ 63, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_49 N (by omega)

theorem BBB_gt_iterBB_64 : ∀ N ≥ 64, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_63 N (by omega)

theorem BBBlit_gt_iterBB_64 : ∀ N ≥ 64, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_63 N (by omega)

theorem BBB_gt_iterBB_65 : ∀ N ≥ 65, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_64 N (by omega)

theorem BBBlit_gt_iterBB_65 : ∀ N ≥ 65, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_64 N (by omega)

theorem BBB_gt_iterBB_67 : ∀ N ≥ 67, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_65 N (by omega)

theorem BBBlit_gt_iterBB_67 : ∀ N ≥ 67, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_65 N (by omega)

theorem BBB_gt_iterBB_68 : ∀ N ≥ 68, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_67 N (by omega)

theorem BBBlit_gt_iterBB_68 : ∀ N ≥ 68, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_67 N (by omega)

theorem BBB_gt_iterBB_69 : ∀ N ≥ 69, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_67 N (by omega)

theorem BBBlit_gt_iterBB_69 : ∀ N ≥ 69, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_67 N (by omega)

theorem BBB_gt_iterBB_70 : ∀ N ≥ 70, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_69 N (by omega)

theorem BBBlit_gt_iterBB_70 : ∀ N ≥ 70, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_69 N (by omega)

theorem BBB_gt_iterBB_71 : ∀ N ≥ 71, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_70 N (by omega)

theorem BBBlit_gt_iterBB_71 : ∀ N ≥ 71, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_70 N (by omega)

theorem BBB_gt_iterBB_74 : ∀ N ≥ 74, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_71 N (by omega)

theorem BBBlit_gt_iterBB_74 : ∀ N ≥ 74, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_71 N (by omega)

theorem BBB_gt_iterBB_75 : ∀ N ≥ 75, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_71 N (by omega)

theorem BBBlit_gt_iterBB_75 : ∀ N ≥ 75, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_71 N (by omega)

theorem BBB_gt_iterBB_76 : ∀ N ≥ 76, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_75 N (by omega)

theorem BBBlit_gt_iterBB_76 : ∀ N ≥ 76, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_75 N (by omega)

/-- Earlier statements (thresholds 77, 78, 79, 81, 82, 84), kept as corollaries. -/
theorem BBB_gt_iterBB_77 : ∀ N ≥ 77, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_76 N (by omega)

theorem BBBlit_gt_iterBB_77 : ∀ N ≥ 77, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_76 N (by omega)

theorem BBB_gt_iterBB_78 : ∀ N ≥ 78, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_76 N (by omega)

theorem BBBlit_gt_iterBB_78 : ∀ N ≥ 78, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_76 N (by omega)

theorem BBB_gt_iterBB_79 : ∀ N ≥ 79, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_76 N (by omega)

theorem BBBlit_gt_iterBB_79 : ∀ N ≥ 79, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_76 N (by omega)

theorem BBB_gt_iterBB_81 : ∀ N ≥ 81, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_76 N (by omega)

theorem BBBlit_gt_iterBB_81 : ∀ N ≥ 81, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_76 N (by omega)

theorem BBB_gt_iterBB_82 : ∀ N ≥ 82, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_76 N (by omega)

theorem BBBlit_gt_iterBB_82 : ∀ N ≥ 82, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_76 N (by omega)

theorem BBB_gt_iterBB_84 : ∀ N ≥ 84, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_76 N (by omega)

theorem BBBlit_gt_iterBB_84 : ∀ N ≥ 84, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_76 N (by omega)

end Sub
end BBB
