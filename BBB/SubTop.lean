import BBB.SubCode
import BBB.SubTstar
import BBB.BeepBound
import BBB.IPSmall

/-!
# sub100: rounds, the pre-round, and the main theorem for `N ≤ 2^14`

Designed by Claude (Anthropic) under Alon Yuval's direction.

Round `g` starts at `Kst g b` (`g + 7` fuel pairs, `5` for `g = 0`), writes `pre s0 0`, and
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

/-- **A whole round from a code start.** -/
theorem rounds {f : ℕ} {s : St} {e : Bool} (h : FEnd f s e) : ∀ (k : ℕ) (b : ℤ),
    k ≤ s.P.length → CL s.com →
    (e = true → Bp (CS s k (f + rbn s) b) (K (Φ s + 4 + f) b)) ∧
    (e = false → Rq (CS s k (f + rbn s) b) (K (Φ s + 4 + f) (b - 2))) := by
  induction h with
  | beep h => intro k b hk _; exact ⟨fun _ => code_beep hk h, fun h' => by simp at h'⟩
  | quiet h => intro k b hk _; exact ⟨fun h' => by simp at h', fun _ => code_quiet hk h⟩
  | @next f f' s s' e h _ ih =>
    intro k b hk hc
    obtain ⟨k', hk', h1⟩ := code_next (b := b) hk hc h
    have hΦ := Φ_fstep h
    obtain ⟨i1, i2⟩ := ih k' b hk' (CL_fstep h hc)
    rw [show Φ s + 4 + f = Φ s' + 4 + f' by omega]
    exact ⟨fun he => h1.bp (i1 he), fun he => h1.trans (i2 he)⟩

def Kst (g : ℕ) (b : ℤ) : GCfg (Fin 74) := K (if g = 0 then 4 else g + 6) b

theorem rq_pos {c c' : GCfg (Fin 74)} (h : Rq c c') (hs : c.state ≠ c'.state) :
    ∃ n, 1 ≤ n ∧ RR c c' n false := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_, hn⟩
  rcases n with _ | n
  · exact absurd (by rw [← hn.1]; rfl) hs
  · omega

/-- Round `g`: at least one step; a beep round visits the beep state, a quiet round does not. -/
theorem round_s0 {g : ℕ} {e : Bool} (h : FEnd g s0 e) (b : ℤ) :
    (e = true → ∃ x n, 1 ≤ n ∧ RR (Kst g b) x n false ∧ x.state = some qb ∧
      Ra x (Kst (g + 1) b)) ∧
    (e = false → ∃ n, 1 ≤ n ∧ RR (Kst g b) (Kst (g + 1) (b - 2)) n false) := by
  have hw : Rq (Kst g b) (CS s0 0 (g + rbn s0) b) := by
    unfold Kst; split_ifs with hg
    · subst hg; exact writer0 b
    · exact writer g b
  obtain ⟨n1, hn1, hw'⟩ := rq_pos hw (by unfold Kst K CS; rw [zc_state, zc_state]; decide)
  obtain ⟨i1, i2⟩ := rounds h 0 b (Nat.zero_le _) (.inl rfl)
  have hΦ0 : Φ s0 = 3 := rfl
  have e : Kst (g + 1) = K (Φ s0 + 4 + g) := by
    funext b'; unfold Kst; simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [hΦ0, show g + 1 + 6 = 3 + 4 + g by omega]
  rw [e]
  refine ⟨fun he => ?_, fun he => ?_⟩
  · obtain ⟨x, ⟨n2, h2⟩, hx, h3⟩ := i1 he
    exact ⟨x, n1 + n2, by omega, by simpa using hw'.trans h2, hx, h3⟩
  · obtain ⟨n2, h2⟩ := i2 he
    exact ⟨n1 + n2, by omega, by simpa using hw'.trans h2⟩

/-- The pre-round from the blank tape: `LB1`, `Z`, `S`, fail (beep), first round start. -/
theorem pre_round : ∃ x n, 1 ≤ n ∧ RR Mm.init x n false ∧ x.state = some qb ∧
    Ra x (Kst 0 (-2)) := by
  have h1 : Rq (zc .Wlf 0 [] [] false)
      (zc .Ff1 0 [Sp, rP false, (true, false)] [(false, true)] false) := by
    rw [zc_blank]; stp; stp; rw [zc_blank]; stp; stp; rw [zc_blank]; stp; stp
    rw [zc_blank]; stp; stp; exact Rq.refl _
  rw [init_zc]
  obtain ⟨n, hn, h1'⟩ := rq_pos h1 (by rw [zc_state, zc_state]; decide)
  refine ⟨_, n, hn, h1', zc_state _ _ _ _ _, ?_⟩
  rw [zc_rebase2, show (0 : ℤ) - 2 = -2 by norm_num]
  unfold Kst; simp only [↓reduceIte]
  exact Ra.of_l (failW false false [] [] [] false [] (by simp) (-2)) (by simp [blank])

/-- Round `g` starts at a time `≥ g + 1`. -/
theorem starts : ∀ g, ∃ t b, g + 1 ≤ t ∧ Mm.step^[t] Mm.init = Kst g b
  | 0 => by
    obtain ⟨x, n, hn, h1, -, ⟨n2, e, h2⟩⟩ := pre_round
    exact ⟨n2 + n, -2, by omega, by rw [Function.iterate_add_apply, h1.1, h2.1]⟩
  | g + 1 => by
    obtain ⟨t, b, ht, hs⟩ := starts g
    obtain ⟨e, he⟩ := fterm s0 g
    obtain ⟨i1, i2⟩ := round_s0 he b
    cases e
    · obtain ⟨n, hn, h⟩ := i2 rfl
      exact ⟨n + t, b - 2, by omega, by rw [Function.iterate_add_apply, hs, h.1]⟩
    · obtain ⟨x, n, hn, h1, -, ⟨n2, e', h2⟩⟩ := i1 rfl
      exact ⟨(n2 + n) + t, b, by omega, by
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
    · have hs' : Mm.step^[n + t] Mm.init = Kst (g + 1) (b - 2) := by
        rw [Function.iterate_add_apply, hs, h.1]
      have := quiet_after hT j (g + 1) (n + t) (b - 2) (by omega) hs' (τ - n) (by omega)
      rwa [show τ - n + (n + t) = τ + t by omega] at this

/-- **The 74-state machine beats `BB^[BB N] N` for `74 ≤ N ≤ 2^14`.** -/
theorem BBB_gt_iterBB_sub {N : ℕ} (hN : 74 ≤ N) (hN' : N ≤ 2 ^ 14) : BB^[BB N] N < BBB N := by
  obtain ⟨T, hT⟩ := iterm s0
  have hTs := Tstar_gt hN' hT
  obtain ⟨tT, bT, -, hsT⟩ := starts T
  have hfin : {τ | (Mm.cfgAt τ).state = some qb}.Finite := by
    refine (Set.finite_lt_nat tT).subset ?_
    intro τ hτ
    simp only [Set.mem_ofPred_eq] at hτ ⊢
    by_contra hlt
    push Not at hlt
    have := quiet_after hT (τ - tT + 1) T tT bT le_rfl hsT (τ - tT) (by omega)
    rw [show τ - tT + tT = τ by omega] at this
    exact this hτ
  have hb := beep_of hT (by omega)
  obtain ⟨t, b, ht, hs⟩ := starts (T - 1)
  obtain ⟨x, n, hn, h1, hx, -⟩ := (round_s0 hb b).1 rfl
  have h0 : (Mm.cfgAt (n + t)).state = some qb := by
    unfold GTM.cfgAt; rw [Function.iterate_add_apply, hs, h1.1]; exact hx
  have := le_BBB_of_beep Mm qb hfin h0 (N := N) (by simp; omega)
  omega

/-- **Main result: `BB^[BB N] N < BBB N` for every `N ≥ 74`.** -/
theorem BBB_gt_iterBB_74 : ∀ N ≥ 74, BB^[BB N] N < BBB N := fun N hN => by
  by_cases h : N ≤ 2 ^ 14
  · exact BBB_gt_iterBB_sub hN h
  · exact BBB_gt_iterBB_400 N (by omega)

/-- The same in the literature convention (one-based last-beep score). -/
theorem BBBlit_gt_iterBB_74 : ∀ N ≥ 74, BB^[BB N] N < BBBlit N := fun N hN =>
  lt_of_lt_of_le (BBB_gt_iterBB_74 N hN) (BBB_le_BBBlit N)

theorem BBB_gt_iterBB_75 : ∀ N ≥ 75, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_74 N (by omega)

theorem BBBlit_gt_iterBB_75 : ∀ N ≥ 75, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_74 N (by omega)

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
