import BBB.SubCode
import BBB.SubBudget
import BBB.SubTstar
import BBB.SubWriter
import BBB.BeepBound
import BBB.IPSmall

/-!
# The late beep and the lower bound

Startup reaches a partial countdown with only the seed left. Its last
decrement guarantees a beep before the first full round starts.
For a quiet round, the comparison with the ideal search bounds the
increase in budget. For a beeping round the width at the last beep
already bounds the next starting budget. This permits arbitrarily large
increases after fuel runs out.
-/

namespace BBB
namespace Sub

open V2

theorem rounds {f : ℕ} {s : St} {e : Bool} (h : FEnd f s e) :
    ∀ (a : GCfg (Fin 45)) (b : ℤ), 5 ≤ Φ s → Located s f b a →
    ∃ g, weight s f ≤ g ∧
      (if e then Ring g a (layout s0 g (b-10)) else
        Rq a (layout s0 g (b-10)) ∧ ∃ t i, FPath s f t i ∧ g = Φ t + i) := by
  induction h with
  | beep h =>
    intro a b hs hl
    exact code_beep hs hl h
  | @quiet f s h =>
    intro a b hs hl
    have hr := code_quiet hs hl h
    exact ⟨Φ s + f, le_rfl, hr, s, f, .refl _ _, rfl⟩
  | @next f f' s s' e h _ ih =>
    intro a b hs hl
    obtain ⟨a', h1, hl'⟩ := code_next hs hl h
    obtain ⟨hs', hw⟩ := weight_next hs h
    obtain ⟨g, hn, h2⟩ := ih a' b hs' hl'
    refine ⟨g, hw.trans hn, ?_⟩
    cases e
    · obtain ⟨hr, t, i, hp, hi⟩ := h2
      exact ⟨h1.trans hr, t, i, .next h hp, hi⟩
    · exact Ring.before h2 h1.ra

def start (g : ℕ) (b : ℤ) : GCfg (Fin 45) := layout s0 g b

/-- No mark can be farther to the left of the head than the number
of steps since the start on blank tape. -/
private theorem mark_time (n : ℕ) (a : ℤ) (h : (Mm.step^[n] Mm.init).tape a = true) :
    (Mm.step^[n] Mm.init).head ≤ a + n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    generalize Mm.step^[n] Mm.init = x at *
    unfold GTM.step at h ⊢
    cases hx : x.state <;> simp only [hx] at h ⊢
    · have := ih h; omega
    by_cases ha : a = x.head
    · split_ifs <;> omega
    rw [Function.update_of_ne ha] at h
    have := ih h
    split_ifs <;> omega

theorem round_s0 {g : ℕ} {e : Bool} (hg : 1 ≤ g) (h : FEnd g s0 e) (b : ℤ) :
    ∃ g' b', 1 + g ≤ g' ∧
      (if e then Ring g' (start g b) (start g' b') else
        (∃ n, 1 ≤ n ∧ RR (start g b) (start g' b') n false) ∧
          ∃ t f, FPath s0 g t f ∧ g' = Φ t + f) := by
  have hl : Located s0 g b (start g b) := by
    simp [Located, Arrived, start, layout, show g ≠ 0 by omega]
  obtain ⟨g', hn, hr⟩ := rounds h _ _ (by decide) hl
  rw [weight_initial] at hn
  refine ⟨g', b-10, by omega, ?_⟩
  cases e
  · obtain ⟨⟨n, hw⟩, hp⟩ := hr
    refine ⟨⟨n, ?_, hw⟩, hp⟩
    by_contra h0
    have hs := congrArg GCfg.head hw.1
    rw [show n = 0 by omega] at hs
    simp [start, layout, prelay, base, ready, zc, leftPart, marker, s0] at hs
    omega
  · exact hr

def Late (g : ℕ) : Prop := ∃ n, g ≤ n ∧ (Mm.cfgAt n).state = some qb

theorem Ring.late {g : ℕ} {x y : GCfg (Fin 45)} (h : Ring g x y)
    {t : ℕ} (ht : Mm.step^[t] Mm.init = x) : Late g := by
  obtain ⟨a, ⟨n, e, h⟩, ha, ⟨z, hz, hh⟩, -⟩ := h
  have hs : Mm.step^[n+t] Mm.init = a := by rw [Function.iterate_add_apply, ht, h.1]
  have hm := mark_time (n+t) z (hs.symm ▸ hz)
  rw [hs] at hm
  exact ⟨n+t, by omega, by unfold GTM.cfgAt; rw [hs]; exact ha⟩

/-- If a jump across the target came from a beep, that beep came late
enough. Otherwise retain the quiet path to bound the jump. -/
theorem starts (target : ℕ) :
    ∃ g t b, 1 ≤ g ∧ target ≤ g ∧ Mm.step^[t] Mm.init = start g b ∧
      (Late g ∨ ∃ i, i < target ∧ ∃ u f, FPath s0 i u f ∧ g = Φ u + f) := by
  induction target with
  | zero =>
    let s : St := ⟨.init, 2, [true, true, false, true, false, false, false]⟩
    have hp : Ra Mm.init (layout s 1 (-14)) := preRound
    obtain ⟨g, hg, hr⟩ := finish_short s (by decide) hp (by intro hd; contradiction)
    obtain ⟨n, _, h⟩ := hr.ra
    have hw : 1 ≤ weight s 1 := by decide
    exact ⟨g, n, -14 - 10, hw.trans hg, Nat.zero_le _, h.1, .inl (hr.late (t := 0) rfl)⟩
  | succ k ih =>
    obtain ⟨g, t, b, hg, hu, hs, hp⟩ := ih
    by_cases hkg : k < g
    · refine ⟨g, t, b, hg, hkg, hs, ?_⟩
      rcases hp with hp | ⟨i, hi, hp⟩
      · exact .inl hp
      · exact .inr ⟨i, by omega, hp⟩
    obtain ⟨e, he⟩ := fterm s0 g
    obtain ⟨g', b', hl, hr⟩ := round_s0 hg he b
    cases e
    · obtain ⟨⟨n, _, h⟩, hp'⟩ := hr
      exact ⟨g', n + t, b', by omega, by omega, by
        rw [Function.iterate_add_apply, hs, h.1], .inr ⟨g, by omega, hp'⟩⟩
    · change Ring _ _ _ at hr
      obtain ⟨n, _, h⟩ := hr.ra
      exact ⟨g', n + t, b', by omega, by omega, by
        rw [Function.iterate_add_apply, hs, h.1], .inl (hr.late hs)⟩

/-- Every round at or above the ideal budget is quiet. -/
theorem quiet_after {T : ℕ} (hT : IReach s0 T) :
    ∀ j g t b, T ≤ g → Mm.step^[t] Mm.init = start g b →
      ∀ τ < j, (Mm.step^[τ + t] Mm.init).state ≠ some qb
  | 0 => by intros; omega
  | j + 1 => by
    intro g t b hg hs τ hτ
    have := need_le hT
    obtain ⟨g', a, hl, hq⟩ := round_s0 (by omega) (quiet_of hT g hg) b
    obtain ⟨⟨n, hn, h⟩, -⟩ := hq
    by_cases hτn : τ < n
    · rw [Function.iterate_add_apply, hs]
      intro hc
      have := h.2.2 ⟨τ, hτn, hc⟩
      simp at this
    · have hs' : Mm.step^[n + t] Mm.init = start g' a := by
        rw [Function.iterate_add_apply, hs, h.1]
      have := quiet_after hT j g' (n + t) a (by omega) hs' (τ - n) (by omega)
      rwa [show τ - n + (n + t) = τ + t by omega] at this

/-- **The 45-state machine beats `BB^[BB N] N` for `45 ≤ N ≤ 400`.** -/
theorem BBB_gt_iterBB_sub {N : ℕ} (hN : 45 ≤ N) (hN' : N ≤ 400) : BB^[BB N] N < BBB N := by
  obtain ⟨T, hT⟩ := iterm s0
  obtain ⟨z, hz, hgoal, hbig⟩ := Tstar_bounds hN'
  have hw : 10 ≤ z.P.length := le_trans (by decide) hbig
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
  obtain ⟨c, hc, hi⟩ := hz.interval (by omega)
  obtain ⟨g, t, b, hg, hl, hs, hp⟩ := starts (c + z.P.length + 1)
  have hlate : Late g := by
    rcases hp with h | ⟨i, hi', u, f, p, he⟩
    · exact h
    have hu : g + 3 ≤ c + 2^(z.P.length-2) := by
      rw [show z.P.length - 2 = z.P.length - 3 + 1 by omega, pow_succ]
      have := budget_bound hz hw hc (by omega : i ≤ c + z.P.length) p
      have := width_room _ hw
      omega
    obtain ⟨g', b', hl', hr⟩ := round_s0 hg (hi g (by omega) hu) b
    obtain ⟨n, hn, hb⟩ := Ring.late hr hs
    exact ⟨n, by omega, hb⟩
  obtain ⟨n, hn, hb⟩ := hlate
  have := le_BBB_of_beep Mm qb hfin hb (N := N) (by simp; omega)
  omega

/-- **Main result: `BB^[BB N] N < BBB N` for every `N ≥ 45`.** -/
theorem BBB_gt_iterBB_45 : ∀ N ≥ 45, BB^[BB N] N < BBB N := fun N hN => by
  by_cases h : N ≤ 400
  · exact BBB_gt_iterBB_sub hN h
  · exact BBB_gt_iterBB_400 N (by omega)

/-- The same in the literature convention (one-based last-beep score). -/
theorem BBBlit_gt_iterBB_45 : ∀ N ≥ 45, BB^[BB N] N < BBBlit N := fun N hN =>
  lt_of_lt_of_le (BBB_gt_iterBB_45 N hN) (BBB_le_BBBlit N)

theorem BBB_gt_iterBB_46 : ∀ N ≥ 46, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_45 N (by omega)

theorem BBBlit_gt_iterBB_46 : ∀ N ≥ 46, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_45 N (by omega)

theorem BBB_gt_iterBB_47 : ∀ N ≥ 47, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_45 N (by omega)

theorem BBBlit_gt_iterBB_47 : ∀ N ≥ 47, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_45 N (by omega)

theorem BBB_gt_iterBB_48 : ∀ N ≥ 48, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_45 N (by omega)

theorem BBBlit_gt_iterBB_48 : ∀ N ≥ 48, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_45 N (by omega)

theorem BBB_gt_iterBB_49 : ∀ N ≥ 49, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_45 N (by omega)

theorem BBBlit_gt_iterBB_49 : ∀ N ≥ 49, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_45 N (by omega)

theorem BBB_gt_iterBB_50 : ∀ N ≥ 50, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_45 N (by omega)

theorem BBBlit_gt_iterBB_50 : ∀ N ≥ 50, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_45 N (by omega)

theorem BBB_gt_iterBB_52 : ∀ N ≥ 52, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_45 N (by omega)

theorem BBBlit_gt_iterBB_52 : ∀ N ≥ 52, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_45 N (by omega)

theorem BBB_gt_iterBB_53 : ∀ N ≥ 53, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_45 N (by omega)

theorem BBBlit_gt_iterBB_53 : ∀ N ≥ 53, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_45 N (by omega)

theorem BBB_gt_iterBB_54 : ∀ N ≥ 54, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_45 N (by omega)

theorem BBBlit_gt_iterBB_54 : ∀ N ≥ 54, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_45 N (by omega)

theorem BBB_gt_iterBB_55 : ∀ N ≥ 55, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_45 N (by omega)

theorem BBBlit_gt_iterBB_55 : ∀ N ≥ 55, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_45 N (by omega)

theorem BBB_gt_iterBB_56 : ∀ N ≥ 56, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_45 N (by omega)

theorem BBBlit_gt_iterBB_56 : ∀ N ≥ 56, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_45 N (by omega)

theorem BBB_gt_iterBB_57 : ∀ N ≥ 57, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_45 N (by omega)

theorem BBBlit_gt_iterBB_57 : ∀ N ≥ 57, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_45 N (by omega)

theorem BBB_gt_iterBB_63 : ∀ N ≥ 63, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_45 N (by omega)

theorem BBBlit_gt_iterBB_63 : ∀ N ≥ 63, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_45 N (by omega)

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
