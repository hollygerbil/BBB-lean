import BBB.SubCode
import BBB.SubBudget
import BBB.SubTstar
import BBB.BeepBound
import BBB.IPSmall

/-!
# sub100: rounds, the pre-round, and the main theorem for `N ≤ 2^14`

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 53-state construction by Codex (OpenAI).

Round `g` starts at `Kst g b` (`00`, `11` and `g + 23` fuel pairs), writes `pre s0 0`, and
runs the abstract round `FEnd g s0 e`: a beep round visits the beep state, a quiet round does not.
-/

namespace BBB
namespace Sub

open V2

/-- The cost of a round includes all its rollbacks. A beeping round
can use a further three pairs on the failure path. -/
theorem rounds {f : ℕ} {s : St} {e : Bool} (h : FEnd f s e) :
    ∀ (k : ℕ) (b : ℤ), k ≤ s.P.length → Unary s → (f = 0 → ZeroMark s k) →
    ∃ t f' b' d, FPath s f t f' ∧ d ≤ 3 ∧
      (if e then Bp else Rq) (CS s k f b) (K (Φ t + f' + 5 + d) b') := by
  induction h with
  | @beep f s h =>
    intro k b hk hu hm
    obtain ⟨d, b', hd, hh⟩ := code_beep (b := b) hk h hm hu
    refine ⟨s, f, b', d + 1, .refl _ _, by omega, ?_⟩
    rwa [show Φ s + f + 5 + (d + 1) = Φ s + 6 + f + d by omega]
  | @quiet f s h =>
    intro k b hk _ _
    refine ⟨s, f, b - 4, 0, .refl _ _, by decide, ?_⟩
    rw [show Φ s + f + 5 + 0 = Φ s + 5 + f by omega]
    exact code_quiet hk h
  | @next f f' s s' e h _ ih =>
    intro k b hk hu _
    obtain ⟨k', b', hk', hm, h1⟩ := code_next (b := b) hk hu h
    obtain ⟨t, f'', b'', d, p, hd, h2⟩ := ih k' b' hk' (unary_next h hu) hm
    refine ⟨t, f'', b'', d, .next h p, hd, ?_⟩
    cases e
    · exact h1.trans h2
    · exact h1.bp h2

def Kst (g : ℕ) (b : ℤ) : GCfg (Fin 53) := K (g + 24) b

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
  let L := List.replicate (g + 22) fuelP ++ [Sp, blank]
  have hv := tapeOf_v b L fuelP []
  have hL : L.reverse ++ [fuelP] = blank :: Sp :: List.replicate (g + 24 - 1) fuelP := by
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

/-- Each round gains at least four pairs. At most half of the last
ideal countdown and a linear term can be added by rollbacks. -/
def jump (w : ℕ) : ℕ := 2 * w + 2 ^ (w - 1)

theorem round_s0 {g : ℕ} {e : Bool} {z : St} (hz : Final z) (h : FEnd g s0 e) (b : ℤ) :
    ∃ g' b', g + 4 ≤ g' ∧ g' ≤ g + jump z.P.length ∧
    (e = true → ∃ x n, 1 ≤ n ∧ RR (Kst g b) x n false ∧
      x.state = some qb ∧ Ra x (Kst g' b')) ∧
    (e = false → ∃ n, 1 ≤ n ∧ RR (Kst g b) (Kst g' b') n false) := by
  obtain ⟨n, hw⟩ := writer g b
  have hn : 1 ≤ n := by
    by_contra hl
    have h0 := congrArg GCfg.state hw.1
    rw [show n = 0 by omega] at h0
    simp only [Function.iterate_zero_apply, K, CS, zc] at h0
    exact absurd h0 (by decide)
  obtain ⟨t, f', b', d, p, hd, hR⟩ := rounds h 0 (b - 4) (Nat.zero_le _)
    (by simp [Unary, s0]) (fun _ => zeroMark_start _)
  obtain ⟨hl, hu⟩ := budget_bound hz p
  let g' := Φ t + f' + 5 + d - 24
  refine ⟨g', b', by unfold g'; omega, by unfold g' jump; omega, ?_⟩
  rw [show Φ t + f' + 5 + d = g' + 24 by unfold g'; omega] at hR
  cases e
  · obtain ⟨m, h2⟩ := hR
    exact ⟨by simp, fun _ => ⟨n + m, by omega, hw.trans' h2⟩⟩
  · obtain ⟨x, ⟨m, h2⟩, hx, h3⟩ := hR
    exact ⟨fun _ => ⟨x, n + m, by omega, hw.trans' h2, hx, h3⟩, by simp⟩

/-- Single concrete step, allowing visits to the beep state during startup. -/
local macro "bootStep" : tactic => `(tactic| first
  | refine Ra.trans ⟨1, _, sFR (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sFL (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sVR (by rfl) rfl⟩ ?_
  | refine Ra.trans ⟨1, _, sVL (by rfl)⟩ ?_)

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 18000 in
-- The first four short rounds build the initial budget from blank tape.
theorem pre_round : Ra Mm.init (Kst 3 (-28)) := by
  rw [init_zc]
  rw [zc_blank]
  iterate 4 bootStep
  rw [zc_rebase]
  iterate 2 bootStep
  rw [zc_rebase]
  iterate 14 bootStep
  rw [zc_blank]
  iterate 2 bootStep
  rw [zc_blank]
  iterate 28 bootStep
  rw [zc_rebase]
  iterate 14 bootStep
  rw [zc_blank]
  iterate 20 bootStep
  rw [zc_blank]
  iterate 28 bootStep
  rw [zc_rebase]
  iterate 2 bootStep
  rw [zc_rebase]
  iterate 26 bootStep
  rw [zc_rebase]
  iterate 2 bootStep
  rw [zc_rebase]
  iterate 102 bootStep
  rw [zc_blank]
  iterate 50 bootStep
  rw [zc_blank]
  iterate 48 bootStep
  rw [zc_blank]
  iterate 56 bootStep
  rw [zc_rebase]
  iterate 26 bootStep
  rw [zc_rebase]
  iterate 2 bootStep
  rw [zc_rebase]
  iterate 282 bootStep
  rw [zc_blank]
  iterate 74 bootStep
  rw [zc_blank]
  iterate 72 bootStep
  rw [zc_blank]
  iterate 80 bootStep
  rw [zc_rebase]
  iterate 26 bootStep
  rw [zc_rebase]
  iterate 2 bootStep
  rw [zc_rebase]
  iterate 534 bootStep
  rw [zc_blank]
  iterate 98 bootStep
  rw [zc_blank]
  iterate 96 bootStep
  rw [zc_blank]
  iterate 104 bootStep
  rw [zc_rebase]
  bootStep
  exact (Rq.refl _).ra

/-- The width at the final query gives a uniform bound on the distance
between the starting budgets of consecutive rounds. -/
theorem starts {z : St} (hz : Final z) (hw : 8 ≤ z.P.length) (target : ℕ) :
    ∃ g t b, target ≤ g ∧ g ≤ target + jump z.P.length ∧ Mm.step^[t] Mm.init = Kst g b := by
  induction target with
  | zero =>
    obtain ⟨n, _, h⟩ := pre_round
    exact ⟨3, n, -28, Nat.zero_le _,
      by
        unfold jump
        rw [zero_add]
        exact le_trans (by omega : 3 ≤ 2 * z.P.length) (Nat.le_add_right _ _), h.1⟩
  | succ k ih =>
    obtain ⟨g, t, b, hg, hu, hs⟩ := ih
    by_cases hkg : k < g
    · exact ⟨g, t, b, hkg, by omega, hs⟩
    obtain ⟨e, he⟩ := fterm s0 g
    obtain ⟨g', b', hl, hr, i1, i2⟩ := round_s0 hz he b
    cases e
    · obtain ⟨n, _, h⟩ := i2 rfl
      exact ⟨g', n + t, b', by omega, by omega, by rw [Function.iterate_add_apply, hs, h.1]⟩
    · obtain ⟨x, n, _, h1, -, ⟨n2, _, h2⟩⟩ := i1 rfl
      exact ⟨g', (n2 + n) + t, b', by omega, by omega, by
        rw [Function.iterate_add_apply, hs, Function.iterate_add_apply, h1.1, h2.1]⟩

/-- Every round at or above the ideal budget is quiet. -/
theorem quiet_after {T : ℕ} {z : St} (hz : Final z) (hT : IReach s0 T) :
    ∀ j g t b, T ≤ g → Mm.step^[t] Mm.init = Kst g b →
      ∀ τ < j, (Mm.step^[τ + t] Mm.init).state ≠ some qb
  | 0 => by intros; omega
  | j + 1 => by
    intro g t b hg hs τ hτ
    obtain ⟨g', a, hl, _, _, hq⟩ := round_s0 hz (quiet_of hT g hg) b
    obtain ⟨n, hn, h⟩ := hq rfl
    by_cases hτn : τ < n
    · rw [Function.iterate_add_apply, hs]
      intro hc
      have := h.2.2 ⟨τ, hτn, hc⟩
      simp at this
    · have hs' : Mm.step^[n + t] Mm.init = Kst g' a := by
        rw [Function.iterate_add_apply, hs, h.1]
      have := quiet_after hz hT j g' (n + t) a (by omega) hs' (τ - n) (by omega)
      rwa [show τ - n + (n + t) = τ + t by omega] at this

private theorem jump_small {w : ℕ} (h : 8 ≤ w) : w + jump w + 2 ≤ 2 ^ w := by
  unfold jump
  induction w, h using Nat.le_induction with
  | base => decide
  | succ w hw ih =>
    rw [Nat.add_sub_cancel, pow_succ]
    have hh : 2 ^ w = 2 ^ (w - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega

/-- **The 53-state machine beats `BB^[BB N] N` for `53 ≤ N ≤ 2^14`.** -/
theorem BBB_gt_iterBB_sub {N : ℕ} (hN : 53 ≤ N) (hN' : N ≤ 2 ^ 14) : BB^[BB N] N < BBB N := by
  obtain ⟨T, hT⟩ := iterm s0
  obtain ⟨z, hz, hgoal, hbig⟩ := Tstar_bounds hN'
  have hw : 8 ≤ z.P.length := le_trans (by decide) hbig
  obtain ⟨gT, tT, bT, hgT, -, hsT⟩ := starts hz hw T
  have hfin : {τ | (Mm.cfgAt τ).state = some qb}.Finite := by
    refine (Set.finite_lt_nat tT).subset ?_
    intro τ hτ
    simp only [Set.mem_ofPred_eq] at hτ ⊢
    by_contra hlt
    push Not at hlt
    have := quiet_after hz hT (τ - tT + 1) gT tT bT hgT hsT (τ - tT) (by omega)
    rw [show τ - tT + tT = τ by omega] at this
    exact this hτ
  -- Start well inside the final block of immediate deletes. Even the
  -- largest possible jump leaves the budget at least two pairs short.
  obtain ⟨g, t, b, hl, hu, hs⟩ := starts hz hw (T - 2 ^ z.P.length + z.P.length)
  have hc := hz.cost hT
  have hj := jump_small hw
  have hb : FEnd g s0 true := by
    have h := hz.beep (k := T - g) hT (by omega) (by omega)
    rwa [show T - (T - g) = g by omega] at h
  obtain ⟨_, _, _, _, h1, _⟩ := round_s0 hz hb b
  obtain ⟨x, n, hn, hr, hx, _⟩ := h1 rfl
  have h0 : (Mm.cfgAt (n + t)).state = some qb := by
    unfold GTM.cfgAt; rw [Function.iterate_add_apply, hs, hr.1]; exact hx
  have ht := budget_time hs
  have := le_BBB_of_beep Mm qb hfin h0 (N := N) (by simp; omega)
  omega

/-- **Main result: `BB^[BB N] N < BBB N` for every `N ≥ 53`.** -/
theorem BBB_gt_iterBB_53 : ∀ N ≥ 53, BB^[BB N] N < BBB N := fun N hN => by
  by_cases h : N ≤ 2 ^ 14
  · exact BBB_gt_iterBB_sub hN h
  · exact BBB_gt_iterBB_400 N (by omega)

/-- The same in the literature convention (one-based last-beep score). -/
theorem BBBlit_gt_iterBB_53 : ∀ N ≥ 53, BB^[BB N] N < BBBlit N := fun N hN =>
  lt_of_lt_of_le (BBB_gt_iterBB_53 N hN) (BBB_le_BBBlit N)

theorem BBB_gt_iterBB_54 : ∀ N ≥ 54, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_53 N (by omega)

theorem BBBlit_gt_iterBB_54 : ∀ N ≥ 54, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_53 N (by omega)

theorem BBB_gt_iterBB_55 : ∀ N ≥ 55, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_53 N (by omega)

theorem BBBlit_gt_iterBB_55 : ∀ N ≥ 55, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_53 N (by omega)

theorem BBB_gt_iterBB_56 : ∀ N ≥ 56, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_53 N (by omega)

theorem BBBlit_gt_iterBB_56 : ∀ N ≥ 56, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_53 N (by omega)

theorem BBB_gt_iterBB_57 : ∀ N ≥ 57, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_53 N (by omega)

theorem BBBlit_gt_iterBB_57 : ∀ N ≥ 57, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_53 N (by omega)

theorem BBB_gt_iterBB_63 : ∀ N ≥ 63, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_53 N (by omega)

theorem BBBlit_gt_iterBB_63 : ∀ N ≥ 63, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_53 N (by omega)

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
