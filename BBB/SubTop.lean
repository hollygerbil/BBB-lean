import BBB.SubCode
import BBB.SubTstar
import BBB.BeepBound
import BBB.IPSmall

/-!
# sub100: rounds, the pre-round, and the main theorem for `N ≤ 2^14`

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 63-state construction by Codex (OpenAI).

Round `g` starts at `Kst g b` (one `00` and `g + 9` fuel pairs), writes `pre s0 0`, and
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
      rcases hc' : s.C with _ | _ <;> simp only [hc'] at hq
      · split_ifs at hq; cases hq; exact .inl rfl
      · cases hq; exact .inl rfl
  · rcases hh : hr (w ++ [false]) with _ | r <;> simp only [hh] at h
    · simp only [FR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hc
    · split_ifs at h
      · simp only [FR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact CL_commit hc _
      · simp only [FR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hc

theorem records_commit {xs : List Bool} (h : GoodRecords xs) (r : ℕ) :
    GoodRecords (xs ++ false :: List.replicate (r + 1) true) := by
  have tail (k : ℕ) : (List.replicate k true ++ [false]).IsChain
      (fun a b => a = true ∨ b = true) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      exact List.isChain_cons.mpr ⟨fun _ _ => .inl rfl, ih⟩
  have extend (l : List Bool) (hl : (l ++ [false]).IsChain
      (fun a b => a = true ∨ b = true)) :
      (l ++ false :: (List.replicate (r + 1) true ++ [false])).IsChain
        (fun a b => a = true ∨ b = true) := by
    induction l with
    | nil =>
      simp only [List.nil_append, List.replicate_succ, List.cons_append, List.isChain_cons_cons]
      exact ⟨.inr trivial, by simpa only [List.replicate_succ, List.cons_append] using tail (r + 1)⟩
    | cons a l ih =>
      cases l <;> simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hl ⊢
      · exact ⟨hl.1, ih hl.2⟩
      · exact ⟨hl.1, ih hl.2⟩
  unfold GoodRecords
  simpa only [List.cons_append, List.append_assoc] using extend (true :: xs) h

theorem records_next {s s' : St} {f f' : ℕ} (h : fstep f s = .next s' f') (hc : GoodRecords s.com) :
    GoodRecords s'.com := by
  unfold fstep at h
  split_ifs at h
  rcases hd : dec s.P with _ | ⟨P', w⟩ <;> simp only [hd] at h
  · rcases hq : qend s with _ | s'' <;> simp only [hq] at h
    · cases h
    · simp only [FR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      unfold qend at hq
      rcases hc' : s.C with _ | _ <;> simp only [hc'] at hq
      · split_ifs at hq; cases hq; simp [GoodRecords]
      · cases hq; simp [GoodRecords]
  · rcases hh : hr (w ++ [false]) with _ | r <;> simp only [hh] at h
    · simp only [FR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hc
    · split_ifs at h
      · simp only [FR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact records_commit hc _
      · simp only [FR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hc

/-- The round stays at the same origin until cleanup. A failure on
the second pass recovers one extra pair. -/
theorem rounds {f : ℕ} {s : St} {e : Bool} (h : FEnd f s e) : ∀ (k : ℕ) (b : ℤ),
    k ≤ s.P.length → CL s.com → Unary s → GoodRecords s.com →
    (e = true → ∃ (d : ℕ) (b' : ℤ), d ≤ 1 ∧
      Bp (CS s k (f + rbn s) b) (K (Φ s + 5 + f + d) b')) ∧
    (e = false → ∃ b', Rq (CS s k (f + rbn s) b) (K (Φ s + 5 + f) b')) := by
  induction h with
  | beep h => intro k b hk _ hu hs; exact ⟨fun _ => code_beep hk h hs hu, fun h' => by simp at h'⟩
  | quiet h =>
    intro k b hk _ _ _
    exact ⟨fun h' => by simp at h', fun _ => ⟨_, code_quiet hk h⟩⟩
  | @next f f' s s' e h _ ih =>
    intro k b hk hc hu hs
    obtain ⟨k', b', hk', h1⟩ := code_next (b := b) hk hc hu h
    have hΦ := Φ_fstep h
    obtain ⟨i1, i2⟩ := ih k' b' hk' (CL_fstep h hc) (unary_next h hu)
      (records_next h hs)
    rw [show Φ s + 5 + f = Φ s' + 5 + f' by omega]
    constructor
    · intro he
      obtain ⟨d, a, hd, h2⟩ := i1 he
      exact ⟨d, a, hd, h1.bp h2⟩
    · intro he
      obtain ⟨a, h2⟩ := i2 he
      exact ⟨a, h1.trans h2⟩

def Kst (g : ℕ) (b : ℤ) : GCfg (Fin 63) := K (g + 9) b

/-- A single transition moves the head by at most one cell. -/
theorem head_le (c : GCfg (Fin 63)) (n : ℕ) :
    (Mm.step^[n] c).head ≤ c.head + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize Mm.step^[n] c = x at *
    unfold GTM.step
    cases x.state <;> simp only <;> (try split_ifs) <;> omega

/-- The writer advances at least twelve cells before the first placement. -/
theorem write_time {n g : ℕ} {b : ℤ}
    (h : RR (Kst g b) (CS s0 0 (g + rbn s0) (b - 2)) n false) : 12 ≤ n := by
  have ht := head_le (Kst g b) n
  rw [h.1] at ht
  simp [Kst, K, CS, zc, pre_s0] at ht
  omega

/-- The budget grows by three to four pairs on failure and by three on success. -/
theorem round_s0 {g : ℕ} {e : Bool} (h : FEnd g s0 e) (b : ℤ) :
    (e = true → ∃ x n g' b', 12 ≤ n ∧ g + 3 ≤ g' ∧ g' ≤ g + 4 ∧
      RR (Kst g b) x n false ∧ x.state = some qb ∧ Ra x (Kst g' b')) ∧
    (e = false → ∃ n b', 12 ≤ n ∧ RR (Kst g b) (Kst (g + 3) b') n false) := by
  have hw : Rq (Kst g b) (CS s0 0 (g + rbn s0) (b - 2)) := writer g b
  obtain ⟨n1, hw'⟩ := hw
  have hn := write_time hw'
  obtain ⟨i1, i2⟩ := rounds h 0 (b - 2) (Nat.zero_le _) (.inl rfl) (by simp [Unary, s0])
    (by simp [GoodRecords, s0])
  have hΦ : Φ s0 = 7 := rfl
  refine ⟨fun he => ?_, fun he => ?_⟩
  · obtain ⟨d, a, hd, x, ⟨n2, h2⟩, hx, h3⟩ := i1 he
    rw [show Φ s0 + 5 + g + d = g + 3 + d + 9 by omega] at h3
    exact ⟨x, n1 + n2, g + 3 + d, a, by omega, by omega, by omega, hw'.trans' h2, hx, h3⟩
  · obtain ⟨a, n2, h2⟩ := i2 he
    rw [show Φ s0 + 5 + g = g + 3 + 9 by omega] at h2
    exact ⟨n1 + n2, a, by omega, hw'.trans' h2⟩

/-- Single concrete step, allowing visits to the beep state during startup. -/
local macro "bootStep" : tactic => `(tactic| first
  | refine Ra.trans ⟨1, _, sFR (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sFL (by rfl)⟩ ?_
  | refine Ra.trans ⟨1, _, sVR (by rfl) rfl⟩ ?_
  | refine Ra.trans ⟨1, _, sVL (by rfl)⟩ ?_)

-- Check all 155 steps from the blank tape into the first round.
set_option maxHeartbeats 1000000 in -- The explicit trace uses 155 zipper reductions.
theorem pre_round : Ra Mm.init (Kst 1 (-12)) := by
  rw [init_zc]
  rw [zc_blank]
  iterate 2 bootStep
  rw [zc_blank]
  iterate 10 bootStep
  rw [zc_rebase]
  iterate 2 bootStep
  rw [zc_rebase]
  iterate 12 bootStep
  rw [zc_blank]
  iterate 4 bootStep
  rw [zc_blank]
  iterate 34 bootStep
  rw [zc_rebase]
  iterate 2 bootStep
  rw [zc_rebase]
  iterate 60 bootStep
  rw [zc_blank]
  iterate 26 bootStep
  rw [zc_rebase]
  iterate 2 bootStep
  rw [zc_rebase]
  iterate 1 bootStep
  exact (Rq.refl _).ra

/-- Every interval of four successive positive budgets contains the start
of a round. It takes at least one step per added pair to get there. -/
theorem starts (target : ℕ) (htarget : 1 ≤ target) :
    ∃ g t b, target ≤ g ∧ g ≤ target + 3 ∧ g ≤ t ∧ Mm.step^[t] Mm.init = Kst g b := by
  induction target, htarget using Nat.le_induction with
  | base =>
    obtain ⟨n, _, h⟩ := pre_round
    refine ⟨1, n, -12, by decide, by decide, ?_, h.1⟩
    have hh := congrArg GCfg.head h.1
    by_contra hn
    have : n < 1 := by omega
    interval_cases n <;> exact absurd hh (by unfold Kst K zc; decide)
  | succ k _ ih =>
    obtain ⟨g, t, b, hg, hu, ht, hs⟩ := ih
    by_cases hkg : k < g
    · exact ⟨g, t, b, hkg, by omega, ht, hs⟩
    obtain ⟨e, he⟩ := fterm s0 g
    obtain ⟨i1, i2⟩ := round_s0 he b
    cases e
    · obtain ⟨n, b', hn, h⟩ := i2 rfl
      exact ⟨g + 3, n + t, b', by omega, by omega, by omega, by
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
    · have hs' : Mm.step^[n + t] Mm.init = Kst (g + 3) a := by
        rw [Function.iterate_add_apply, hs, h.1]
      have := quiet_after hT j (g + 3) (n + t) a (by omega) hs' (τ - n) (by omega)
      rwa [show τ - n + (n + t) = τ + t by omega] at this

/-- **The 63-state machine beats `BB^[BB N] N` for `63 ≤ N ≤ 2^14`.** -/
theorem BBB_gt_iterBB_sub {N : ℕ} (hN : 63 ≤ N) (hN' : N ≤ 2 ^ 14) : BB^[BB N] N < BBB N := by
  obtain ⟨T, hT⟩ := iterm s0
  obtain ⟨hTs, hT2⟩ := Tstar_bounds hN' hT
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
  -- At most four pairs separate consecutive starts. All four budgets below T beep.
  obtain ⟨g, t, b, hl, hu, ht, hs⟩ := starts (T - 4) (by omega)
  have hb : FEnd g s0 true := by
    have h := beep_short (k := T - g) hT (by omega) (by omega) (by omega)
    rwa [show T - (T - g) = g by omega] at h
  obtain ⟨x, n, -, -, hn, -, -, h1, hx, -⟩ := (round_s0 hb b).1 rfl
  have h0 : (Mm.cfgAt (n + t)).state = some qb := by
    unfold GTM.cfgAt; rw [Function.iterate_add_apply, hs, h1.1]; exact hx
  have := le_BBB_of_beep Mm qb hfin h0 (N := N) (by simp; omega)
  omega

/-- **Main result: `BB^[BB N] N < BBB N` for every `N ≥ 63`.** -/
theorem BBB_gt_iterBB_63 : ∀ N ≥ 63, BB^[BB N] N < BBB N := fun N hN => by
  by_cases h : N ≤ 2 ^ 14
  · exact BBB_gt_iterBB_sub hN h
  · exact BBB_gt_iterBB_400 N (by omega)

/-- The same in the literature convention (one-based last-beep score). -/
theorem BBBlit_gt_iterBB_63 : ∀ N ≥ 63, BB^[BB N] N < BBBlit N := fun N hN =>
  lt_of_lt_of_le (BBB_gt_iterBB_63 N hN) (BBB_le_BBBlit N)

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
