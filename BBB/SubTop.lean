import BBB.SubCode
import BBB.SubTstar
import BBB.BeepBound
import BBB.IPSmall

/-!
# sub100: rounds, the pre-round, and the main theorem for `N ≤ 2^14`

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 71-state construction by Codex (OpenAI).

Round `g` starts at `Kst g b` (one `11` and `g + 5` fuel pairs), writes `pre s0 0`, and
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

/-- When the first pass ends, there is a committed separator available
to serve as the next boundary. -/
def HasSeparator (s : St) : Prop :=
  s.flag = false → dec s.C.reverse = none → dec s.P = none → s.com ≠ []

/-- A decrement to zero selects a program starting with delete, even
when its only instruction is the trailing zero. It costs no append fuel. -/
theorem lastProgram {P P' w : List Bool} (hd : dec P = some (P', w))
    (hz : dec P' = none) : hr (w ++ [false]) = some 0 := by
  obtain ⟨j, _, rfl⟩ := dec_inv hd
  cases j with
  | succ j => simp [List.replicate_succ, dec] at hz
  | zero =>
    cases w with
    | nil => exact hr_eq (halts_del [])
    | cons x xs =>
      cases x
      · exact hr_eq (halts_del (xs ++ [false]))
      · simp [dec] at hz

theorem separator_next {s s' : St} {f f' : ℕ} (h : fstep f s = .next s' f') (hc : CL s.com) :
    HasSeparator s' := by
  unfold fstep at h
  split_ifs at h
  rcases hd : dec s.P with _ | ⟨P', w⟩ <;> simp only [hd] at h
  · unfold qend at h
    rcases hC : dec s.C.reverse with _ | ⟨C', u⟩ <;> simp only [hC] at h
    · split_ifs at h; cases h; simp [HasSeparator]
    · cases h
      intro _ _ hp
      have hz := dec_none_iff.mp hp
      have ht := top_bit (merged_last hc)
      exact absurd hz (Nat.ne_of_gt (lt_of_lt_of_le (by positivity) ht))
  · rcases hh : hr (w ++ [false]) with _ | r <;> simp only [hh] at h
    · cases h
      intro _ _ hp
      rw [lastProgram hd hp] at hh
      contradiction
    · split_ifs at h with hle
      · cases h
        simp [HasSeparator, commit]
      · cases h
        intro _ _ hp
        rw [lastProgram hd hp] at hh
        cases hh
        omega

/-- **A whole round from a code start.** -/
theorem rounds {f : ℕ} {s : St} {e : Bool} (h : FEnd f s e) : ∀ (k : ℕ) (b : ℤ),
    k ≤ s.P.length → CL s.com → HasSeparator s →
    (e = true → Bp (CS s k (f + rbn s) b) (K (Φ s + 4 + f) b)) ∧
    (e = false → Rq (CS s k (f + rbn s) b) (K (Φ s + 4 + f) (b - 2))) := by
  induction h with
  | beep h => intro k b hk _ _; exact ⟨fun _ => code_beep hk h, fun h' => by simp at h'⟩
  | quiet h => intro k b hk _ _; exact ⟨fun h' => by simp at h', fun _ => code_quiet hk h⟩
  | @next f f' s s' e h _ ih =>
    intro k b hk hc hn
    obtain ⟨k', hk', h1⟩ := code_next (b := b) hk hc hn h
    have hΦ := Φ_fstep h
    obtain ⟨i1, i2⟩ := ih k' b hk' (CL_fstep h hc) (separator_next h hc)
    rw [show Φ s + 4 + f = Φ s' + 4 + f' by omega]
    exact ⟨fun he => h1.bp (i1 he), fun he => h1.trans (i2 he)⟩

def Kst (g : ℕ) (b : ℤ) : GCfg (Fin 71) := K (g + 5) b

theorem rq_pos {c c' : GCfg (Fin 71)} (h : Rq c c') (hs : c.state ≠ c'.state) :
    ∃ n, 1 ≤ n ∧ RR c c' n false := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_, hn⟩
  rcases n with _ | n
  · exact absurd (by rw [← hn.1]; rfl) hs
  · omega

/-- Writing the layout uses a blank pair on the left. Together with the pair
gained by resetting, this increases the budget by two. -/
theorem round_s0 {g : ℕ} {e : Bool} (h : FEnd g s0 e) (b : ℤ) :
    (e = true → ∃ x n, 2 ≤ n ∧ RR (Kst g b) x n false ∧ x.state = some qb ∧
      Ra x (Kst (g + 2) (b - 2))) ∧
    (e = false → ∃ n, 2 ≤ n ∧ RR (Kst g b) (Kst (g + 2) (b - 2 - 2)) n false) := by
  have hw : Rq (Kst g b) (CS s0 0 (g + rbn s0) (b - 2)) := writer g b
  obtain ⟨n1, hn1, hw'⟩ := rq_pos hw (by unfold Kst K CS; rw [zc_state, zc_state]; decide)
  obtain ⟨i1, i2⟩ := rounds h 0 (b - 2) (Nat.zero_le _) (.inl rfl) (by simp [HasSeparator, s0, dec])
  have hΦ0 : Φ s0 = 3 := rfl
  have hnext : Kst (g + 2) = K (Φ s0 + 4 + g) := by
    unfold Kst
    rw [hΦ0, show g + 2 + 5 = 3 + 4 + g by omega]
  rw [hnext]
  refine ⟨fun he => ?_, fun he => ?_⟩
  · obtain ⟨x, h2, hx, h3⟩ := i1 he
    obtain ⟨n2, hn2, h2⟩ := rq_pos h2 (by unfold CS; rw [zc_state, hx]; decide)
    exact ⟨x, n1 + n2, by omega, by simpa using hw'.trans h2, hx, h3⟩
  · obtain ⟨n2, hn2, h2⟩ := rq_pos (i2 he) (by unfold CS K; rw [zc_state, zc_state]; decide)
    exact ⟨n1 + n2, by omega, by simpa using hw'.trans h2⟩

/-- Single concrete step, allowing visits to the beep state during startup. -/
local macro "bootStep" : tactic => `(tactic| first
  | refine Ra.trans ⟨1, _, sFR (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sFL (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sVR (by rfl) rfl⟩ ?_
  | refine Ra.trans ⟨1, _, sVL (by rfl)⟩ ?_)

-- The proof below expands all 42 startup transitions on the tape zipper.
/-- The two initial sweeps turn a blank tape into the start of round zero. -/
theorem pre_round : Ra Mm.init (Kst 0 (-5)) := by
  rw [init_zc, show zc .Wlf 0 [] [] false = zc .Wlf (-1) [] [] true by simp [zc, tapeOf_nil]]
  rw [zc_blank]
  iterate 3 bootStep
  rw [zc_blank]
  iterate 2 bootStep
  rw [zc_blank]
  iterate 8 bootStep
  rw [zc_rebase]
  iterate 10 bootStep
  rw [zc_blank]
  iterate 16 bootStep
  rw [zc_rebase]
  iterate 3 bootStep
  exact (Rq.refl _).ra

/-- All even budgets occur, with at least one elapsed step per unit of fuel. -/
theorem starts : ∀ i, ∃ t b, 2 * i + 1 ≤ t ∧ Mm.step^[t] Mm.init = Kst (2 * i) b
  | 0 => by
    obtain ⟨n, _, h⟩ := pre_round
    refine ⟨n, -5, ?_, h.1⟩
    cases n with
    | zero =>
      have := congrArg GCfg.state h.1
      rw [Function.iterate_zero_apply, init_zc, Kst, K, zc_state, zc_state] at this
      exact absurd this (by decide)
    | succ => omega
  | i + 1 => by
    obtain ⟨t, b, ht, hs⟩ := starts i
    obtain ⟨e, he⟩ := fterm s0 (2 * i)
    obtain ⟨i1, i2⟩ := round_s0 he b
    rw [Nat.mul_succ]
    cases e
    · obtain ⟨n, hn, h⟩ := i2 rfl
      exact ⟨n + t, b - 2 - 2, by omega, by rw [Function.iterate_add_apply, hs, h.1]⟩
    · obtain ⟨x, n, hn, h1, -, ⟨n2, e', h2⟩⟩ := i1 rfl
      exact ⟨(n2 + n) + t, b - 2, by omega, by
        rw [Function.iterate_add_apply, hs, Function.iterate_add_apply, h1.1, h2.1]⟩

/-- From round `T*` on, every round is quiet: no visit of the beep state. -/
theorem quiet_after {T : ℕ} (hT : IReach s0 T) : ∀ j g t b, T ≤ g →
    Mm.step^[t] Mm.init = Kst g b → ∀ τ < j, (Mm.step^[τ + t] Mm.init).state ≠ some qb
  | 0 => by intros; omega
  | j + 1 => by
    intro g t b hg hs τ hτ
    obtain ⟨n, hn, h⟩ := (round_s0 (quiet_of hT g hg) b).2 rfl
    by_cases hτn : τ < n
    · rw [Function.iterate_add_apply, hs]
      intro hc
      have := h.2.2 ⟨τ, hτn, hc⟩
      simp at this
    · have hs' : Mm.step^[n + t] Mm.init = Kst (g + 2) (b - 2 - 2) := by
        rw [Function.iterate_add_apply, hs, h.1]
      have := quiet_after hT j (g + 2) (n + t) (b - 2 - 2) (by omega) hs' (τ - n) (by omega)
      rwa [show τ - n + (n + t) = τ + t by omega] at this

/-- **The 71-state machine beats `BB^[BB N] N` for `71 ≤ N ≤ 2^14`.** -/
theorem BBB_gt_iterBB_sub {N : ℕ} (hN : 71 ≤ N) (hN' : N ≤ 2 ^ 14) : BB^[BB N] N < BBB N := by
  obtain ⟨T, hT⟩ := iterm s0
  have hTs := Tstar_gt hN' hT
  obtain ⟨tT, bT, -, hsT⟩ := starts T
  have hfin : {τ | (Mm.cfgAt τ).state = some qb}.Finite := by
    refine (Set.finite_lt_nat tT).subset ?_
    intro τ hτ
    simp only [Set.mem_ofPred_eq] at hτ ⊢
    by_contra hlt
    push Not at hlt
    have := quiet_after hT (τ - tT + 1) (2 * T) tT bT (by omega) hsT (τ - tT) (by omega)
    rw [show τ - tT + tT = τ by omega] at this
    exact this hτ
  -- The greatest even budget below T is either one or two pairs short.
  let i := (T - 1) / 2
  have hi : 2 * i < T ∧ T ≤ 2 * i + 2 := by unfold i; omega
  have hb : FEnd (2 * i) s0 true := by
    have h := beep_short (k := T - 2 * i) hT (by omega) (by omega) (by omega)
    rwa [show T - (T - 2 * i) = 2 * i by omega] at h
  obtain ⟨t, b, ht, hs⟩ := starts i
  obtain ⟨x, n, hn, h1, hx, -⟩ := (round_s0 hb b).1 rfl
  have h0 : (Mm.cfgAt (n + t)).state = some qb := by
    unfold GTM.cfgAt; rw [Function.iterate_add_apply, hs, h1.1]; exact hx
  have := le_BBB_of_beep Mm qb hfin h0 (N := N) (by simp; omega)
  omega

/-- **Main result: `BB^[BB N] N < BBB N` for every `N ≥ 71`.** -/
theorem BBB_gt_iterBB_71 : ∀ N ≥ 71, BB^[BB N] N < BBB N := fun N hN => by
  by_cases h : N ≤ 2 ^ 14
  · exact BBB_gt_iterBB_sub hN h
  · exact BBB_gt_iterBB_400 N (by omega)

/-- The same in the literature convention (one-based last-beep score). -/
theorem BBBlit_gt_iterBB_71 : ∀ N ≥ 71, BB^[BB N] N < BBBlit N := fun N hN =>
  lt_of_lt_of_le (BBB_gt_iterBB_71 N hN) (BBB_le_BBBlit N)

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
