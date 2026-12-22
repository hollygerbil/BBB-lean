import BBB.SubCode
import BBB.SubTstar
import BBB.BeepBound
import BBB.IPSmall

/-!
# sub100: rounds, the pre-round, and the main theorem for `N ≤ 2^14`

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 68-state construction by Codex (OpenAI).

Round `g` starts at `Kst g b` (one `00` and `g + 5` fuel pairs), writes `pre s0 0`, and
runs the abstract round `FEnd g s0 e`: a beep round visits the beep state, a quiet round does not.
-/

namespace BBB
namespace Sub

open V2

theorem CL_fstep {s s' : St} {f f' : ℕ} (h : fstep f s = .next s' f') (hc : CL s.com) :
    CL s'.com := by
  unfold fstep at h
  split_ifs at h
  rcases hd : dec s.P with _ | ⟨P', w⟩ <;> simp only [hd] at h
  · rcases hq : qend s with _ | s'' <;> simp only [hq] at h
    · cases h
    · simp only [FR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      unfold qend at hq
      rcases hc' : dec s.C.reverse with _ | _ <;> simp only [hc'] at hq
      · split_ifs at hq; cases hq; exact .inl rfl
      · cases hq; exact .inl rfl
  · rcases hh : hr (w ++ [false]) with _ | r <;> simp only [hh] at h
    · simp only [FR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hc
    · split_ifs at h
      · simp only [FR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact CL_commit hc _
      · simp only [FR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hc

/-- On the first pass the decrement from three to two selects a program
starting with delete. It contributes a separator even at zero append fuel.
Later decrements leave that separator in place. -/
def HasSeparator (s : St) : Prop :=
  s.flag = false → dec s.C.reverse = none → ofBits s.P < 3 → s.com ≠ []

theorem separator_next {s s' : St} {f f' : ℕ} (h : fstep f s = .next s' f') (hn : HasSeparator s) :
    HasSeparator s' := by
  unfold fstep at h
  split_ifs at h
  rcases hd : dec s.P with _ | ⟨P', w⟩ <;> simp only [hd] at h
  · unfold qend at h
    rcases hC : dec s.C.reverse with _ | ⟨C', u⟩ <;> simp only [hC] at h
    · split_ifs at h; cases h; simp [HasSeparator]
    · cases h
      intro _ _ hp
      change ofBits (merged s) < 3 at hp
      unfold merged at hp
      generalize s.P.length = n at hp
      rcases n with _ | _ | n <;> simp [List.replicate_succ] at hp <;> omega
  · have hdv := (dec_val hd).1
    have hrb (hh : hr (w ++ [false]) ≠ some 0) : HasSeparator (rollback s P') := by
      intro fl hc hv
      change ofBits P' < 3 at hv
      have h3 : ofBits s.P ≠ 3 := fun e => hh (smallProgram hd (.inl e))
      exact hn fl hc (by omega)
    rcases hh : hr (w ++ [false]) with _ | r <;> simp only [hh] at h
    · cases h
      exact hrb (by simp [hh])
    · split_ifs at h with hle
      · cases h
        simp [HasSeparator, commit]
      · cases h
        exact hrb (by simp [hh]; omega)

/-- A round may move its origin during the change of pass. The first pass
resets with two fewer pairs than a second-pass failure. -/
theorem rounds {f : ℕ} {s : St} {e : Bool} (h : FEnd f s e) : ∀ (k : ℕ) (b : ℤ),
    k ≤ s.P.length → CL s.com → HasSeparator s →
    (e = true → ∃ (d : ℕ) (b' : ℤ), d ≤ 2 ∧
      Bp (CS s k (f + rbn s) b) (K (Φ s + 4 + f + d) b')) ∧
    (e = false → ∃ b', Rq (CS s k (f + rbn s) b) (K (Φ s + 5 + f) b')) := by
  induction h with
  | beep h => intro k b hk _ _; exact ⟨fun _ => code_beep hk h, fun h' => by simp at h'⟩
  | quiet h =>
    intro k b hk _ _
    exact ⟨fun h' => by simp at h', fun _ => ⟨_, code_quiet hk h⟩⟩
  | @next f f' s s' e h _ ih =>
    intro k b hk hc hn
    obtain ⟨k', b', hk', h1⟩ := code_next (b := b) hk hc (fun fl hc hp => hn fl hc (by rw [dec_none_iff.mp hp]; decide)) h
    have hΦ := Φ_fstep h
    obtain ⟨i1, i2⟩ := ih k' b' hk' (CL_fstep h hc) (separator_next h hn)
    rw [show Φ s + 4 + f = Φ s' + 4 + f' by omega, show Φ s + 5 + f = Φ s' + 5 + f' by omega]
    constructor
    · intro he
      obtain ⟨d, a, hd, h2⟩ := i1 he
      exact ⟨d, a, hd, h1.bp h2⟩
    · intro he
      obtain ⟨a, h2⟩ := i2 he
      exact ⟨a, h1.trans h2⟩

def Kst (g : ℕ) (b : ℤ) : GCfg (Fin 68) := K (g + 5) b

/-- A single transition moves the head by at most one cell. -/
theorem head_le (c : GCfg (Fin 68)) (n : ℕ) :
    (Mm.step^[n] c).head ≤ c.head + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize Mm.step^[n] c = x at *
    unfold GTM.step
    cases x.state <;> simp only <;> (try split_ifs) <;> omega

/-- The writer crosses twelve cells before the first placement. -/
theorem write_time {n g : ℕ} {b : ℤ}
    (h : RR (Kst g b) (CS s0 0 (g + rbn s0) (b - 2)) n false) : 12 ≤ n := by
  have ht := head_le (Kst g b) n
  rw [h.1] at ht
  simp [Kst, K, CS, zc, pre_s0] at ht
  omega

/-- The budget grows by three to five pairs on failure and by four on success. -/
theorem round_s0 {g : ℕ} {e : Bool} (h : FEnd g s0 e) (b : ℤ) :
    (e = true → ∃ x n g' b', 12 ≤ n ∧ g + 3 ≤ g' ∧ g' ≤ g + 5 ∧
      RR (Kst g b) x n false ∧ x.state = some qb ∧ Ra x (Kst g' b')) ∧
    (e = false → ∃ n b', 12 ≤ n ∧ RR (Kst g b) (Kst (g + 4) b') n false) := by
  have hw : Rq (Kst g b) (CS s0 0 (g + rbn s0) (b - 2)) := writer g b
  obtain ⟨n1, hw'⟩ := hw
  have hn := write_time hw'
  obtain ⟨i1, i2⟩ := rounds h 0 (b - 2) (Nat.zero_le _) (.inl rfl) (by simp [HasSeparator, s0, dec])
  have hΦ : Φ s0 = 4 := rfl
  refine ⟨fun he => ?_, fun he => ?_⟩
  · obtain ⟨d, a, hd, x, ⟨n2, h2⟩, hx, h3⟩ := i1 he
    rw [show Φ s0 + 4 + g + d = g + 3 + d + 5 by omega] at h3
    exact ⟨x, n1 + n2, g + 3 + d, a, by omega, by omega, by omega, hw'.trans' h2, hx, h3⟩
  · obtain ⟨a, n2, h2⟩ := i2 he
    rw [show Φ s0 + 5 + g = g + 4 + 5 by omega] at h2
    exact ⟨n1 + n2, a, by omega, hw'.trans' h2⟩

/-- Single concrete step, allowing visits to the beep state during startup. -/
local macro "bootStep" : tactic => `(tactic| first
  | refine Ra.trans ⟨1, _, sFR (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sFL (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sVR (by rfl) rfl⟩ ?_
  | refine Ra.trans ⟨1, _, sVL (by rfl)⟩ ?_)

-- Check all 41 steps from the blank tape into the first complete round.
theorem pre_round : Ra Mm.init (Kst 1 (-8)) := by
  rw [init_zc, zc_blank]
  iterate 6 bootStep
  rw [zc_rebase]
  iterate 2 bootStep
  rw [zc_rebase]
  iterate 12 bootStep
  rw [zc_blank]
  iterate 2 bootStep
  rw [zc_blank]
  iterate 16 bootStep
  rw [zc_rebase]
  iterate 2 bootStep
  rw [zc_rebase]
  bootStep
  exact (Rq.refl _).ra
/-- Every interval of five successive positive budgets contains the start
of a round. It takes at least one step per added pair to get there. -/
theorem starts (target : ℕ) (htarget : 1 ≤ target) :
    ∃ g t b, target ≤ g ∧ g ≤ target + 4 ∧ g ≤ t ∧ Mm.step^[t] Mm.init = Kst g b := by
  induction target, htarget using Nat.le_induction with
  | base =>
    obtain ⟨n, _, h⟩ := pre_round
    refine ⟨1, n, -8, le_rfl, by decide, ?_, h.1⟩
    cases n with
    | zero =>
      have := congrArg GCfg.state h.1
      rw [Function.iterate_zero_apply, init_zc, Kst, K, zc_state, zc_state] at this
      exact absurd this (by decide)
    | succ => omega
  | succ k _ ih =>
    obtain ⟨g, t, b, hg, hu, ht, hs⟩ := ih
    by_cases hkg : k < g
    · exact ⟨g, t, b, hkg, by omega, ht, hs⟩
    obtain ⟨e, he⟩ := fterm s0 g
    obtain ⟨i1, i2⟩ := round_s0 he b
    cases e
    · obtain ⟨n, b', hn, h⟩ := i2 rfl
      exact ⟨g + 4, n + t, b', by omega, by omega, by omega, by
        rw [Function.iterate_add_apply, hs, h.1]⟩
    · obtain ⟨x, n, g', b', hn, hl, hr, h1, -, ⟨n2, _, h2⟩⟩ := i1 rfl
      exact ⟨g', (n2 + n) + t, b', by omega, by omega, by omega, by
        rw [Function.iterate_add_apply, hs, Function.iterate_add_apply, h1.1, h2.1]⟩

/-- From round `T*` on, every round is quiet: no visit of the beep state. -/
theorem quiet_after {T : ℕ} (hT : IReach s0 T) : ∀ j g t b, T ≤ g →
    Mm.step^[t] Mm.init = Kst g b → ∀ τ < j, (Mm.step^[τ + t] Mm.init).state ≠ some qb
  | 0 => by intros; omega
  | j + 1 => by
    intro g t b hg hs τ hτ
    obtain ⟨n, a, hn, h⟩ := (round_s0 (quiet_of hT g hg) b).2 rfl
    by_cases hτn : τ < n
    · rw [Function.iterate_add_apply, hs]
      intro hc
      have := h.2.2 ⟨τ, hτn, hc⟩
      simp at this
    · have hs' : Mm.step^[n + t] Mm.init = Kst (g + 4) a := by
        rw [Function.iterate_add_apply, hs, h.1]
      have := quiet_after hT j (g + 4) (n + t) a (by omega) hs' (τ - n) (by omega)
      rwa [show τ - n + (n + t) = τ + t by omega] at this

/-- **The 68-state machine beats `BB^[BB N] N` for `68 ≤ N ≤ 2^14`.** -/
theorem BBB_gt_iterBB_sub {N : ℕ} (hN : 68 ≤ N) (hN' : N ≤ 2 ^ 14) : BB^[BB N] N < BBB N := by
  obtain ⟨T, hT⟩ := iterm s0
  have hTs := Tstar_gt hN' hT
  have hT2 := need_le hT
  have h2 : 2 ≤ T := hT2
  obtain ⟨gT, tT, bT, hgT, -, -, hsT⟩ := starts T (by omega)
  have hfin : {τ | (Mm.cfgAt τ).state = some qb}.Finite := by
    refine (Set.finite_lt_nat tT).subset ?_
    intro τ hτ
    simp only [Set.mem_ofPred_eq] at hτ ⊢
    by_contra hlt
    push Not at hlt
    have := quiet_after hT (τ - tT + 1) gT tT bT hgT hsT (τ - tT) (by omega)
    rw [show τ - tT + tT = τ by omega] at this
    exact this hτ
  -- A start at most five pairs short suffices, regardless of the previous pass.
  obtain ⟨g, t, b, hlow, hupp, ht, hs⟩ :
      ∃ g t b, g < T ∧ T ≤ g + 5 ∧ g ≤ t ∧ Mm.step^[t] Mm.init = Kst g b := by
    by_cases h : 6 ≤ T
    · obtain ⟨g, t, b, hl, hu, ht, hs⟩ := starts (T - 5) (by omega)
      exact ⟨g, t, b, by omega, by omega, ht, hs⟩
    · obtain ⟨t, _, h⟩ := pre_round
      have ht : t ≠ 0 := by
        intro e
        have := congrArg GCfg.state h.1
        rw [e, Function.iterate_zero_apply, init_zc, Kst, K, zc_state, zc_state] at this
        exact absurd this (by decide)
      exact ⟨1, t, -8, by omega, by omega, by omega, h.1⟩
  have hb : FEnd g s0 true := by
    have h := beep_short (k := T - g) hT (by omega) (by omega) (by omega)
    rwa [show T - (T - g) = g by omega] at h
  obtain ⟨x, n, -, -, hn, -, -, h1, hx, -⟩ := (round_s0 hb b).1 rfl
  have h0 : (Mm.cfgAt (n + t)).state = some qb := by
    unfold GTM.cfgAt; rw [Function.iterate_add_apply, hs, h1.1]; exact hx
  have := le_BBB_of_beep Mm qb hfin h0 (N := N) (by simp; omega)
  omega

/-- **Main result: `BB^[BB N] N < BBB N` for every `N ≥ 68`.** -/
theorem BBB_gt_iterBB_68 : ∀ N ≥ 68, BB^[BB N] N < BBB N := fun N hN => by
  by_cases h : N ≤ 2 ^ 14
  · exact BBB_gt_iterBB_sub hN h
  · exact BBB_gt_iterBB_400 N (by omega)

/-- The same in the literature convention (one-based last-beep score). -/
theorem BBBlit_gt_iterBB_68 : ∀ N ≥ 68, BB^[BB N] N < BBBlit N := fun N hN =>
  lt_of_lt_of_le (BBB_gt_iterBB_68 N hN) (BBB_le_BBBlit N)

theorem BBB_gt_iterBB_69 : ∀ N ≥ 69, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_68 N (by omega)

theorem BBBlit_gt_iterBB_69 : ∀ N ≥ 69, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_68 N (by omega)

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
