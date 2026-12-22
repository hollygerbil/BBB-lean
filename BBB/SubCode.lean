import BBB.SubProgress
import BBB.SubPrep
import BBB.SubPh4
import BBB.SubRun
import BBB.SubWriter
import BBB.SubChain

/-!
# From the writer to the bounded search

Every completed record contributes high zeros. A timeout restores the
whole budget. At exact exhaustion a beep precedes the next placement.
-/

namespace BBB.Sub

open V2

theorem restore (p : Phase) (c : ℕ) {Q P w : List Bool} {F : ℕ} (b : ℤ)
    (hd : dec Q = some (P, w))
    (hn : ∀ r, r ≤ F → ¬ HaltsWith (guest P) r) :
    Rq (prelay p c Q (F+2) b) (prelay p c (P ++ [false]) (F+2) b) := by
  obtain ⟨rd, ur, hp, he⟩ := run_exh (leftPart p c) P F b hn
  obtain ⟨a, ha, hl⟩ := nextRecord p c P rd ur true 0 (F+2) b hp
  simp only [Arrived, Nat.succ_ne_zero, ↓reduceIte] at hl
  subst a
  unfold prelay
  rw [decide_eq_true (by omega : 2 ≤ F+2), Nat.add_sub_cancel]
  exact (decrement p c true F b hd).trans (he.trans ha)

theorem recordHalt (p : Phase) (c : ℕ) {Q P w : List Bool} {F r : ℕ} (b : ℤ)
    (hd : dec Q = some (P, w)) (hh : hr (guest P) = some r) (hr : r ≤ F) :
    ∃ a, Rq (prelay p c Q (F+2) b) a ∧
      Arrived p c (P ++ List.replicate (r+2) false) (F-r) b a := by
  obtain ⟨rd, v, ur, hp, he⟩ := run_halt (leftPart p c) P F b
    (hr_some hh) hr (positive_of_dec hd)
  obtain ⟨a, ha, hl⟩ := nextRecord p c P rd ur v (r+1) (F-r) b hp
  refine ⟨a, ?_, hl⟩
  rw [prelay, decide_eq_true (by omega : 2 ≤ F+2), Nat.add_sub_cancel]
  exact (decrement p c true F b hd).trans (he.trans ha)

theorem Ring.weaken {n m : ℕ} {a b : GCfg (Fin 46)} (h : Ring n a b) (hm : m ≤ n) :
    Ring m a b := by
  obtain ⟨x, h, hb, ⟨z, hz, hx⟩, he⟩ := h
  exact ⟨x, h, hb, ⟨z, hz, by omega⟩, he⟩

private theorem code_qe {s t : St} {f : ℕ} {b : ℤ}
    (hd : dec s.P = none)
    (hq : qend s = some t) (hf : 0 < f) (hc : qcost s ≤ f) :
    ∃ a, Rq (layout s f b) a ∧ Located t (f - qcost s) b a := by
  have hr := dec_none_rep hd
  unfold qend at hq
  split at hq
  · rename_i c hC
    cases hq
    refine ⟨layout ⟨s.flag, c, merged s⟩ f b, ?_, by
      simp [Located, Arrived, qcost, hC, hf.ne', layout]⟩
    unfold layout prelay merged
    simp only [hC]
    conv => lhs; rw [hr]
    apply qeM
  · rename_i hC
    split at hq
    · contradiction
    · rename_i hflag
      cases hq
      rw [show qcost s = 2 by simp [qcost, hC]] at hc ⊢
      rw [layout, prelay, hC]
      conv => enter [1,a,1,1,3]; rw [hr]
      rcases eq_or_lt_of_le hc with rfl | hlt
      · refine ⟨_, Rq.refl _, ?_⟩
        have hh := qeRF s.flag hflag s.P.length true b
        rw [Located, Arrived, ite_eq_left rfl]
        exact hh
      obtain ⟨u, hu⟩ : ∃ u, f = u + 3 := ⟨f-3, by omega⟩
      subst f
      have hnxt := qeR s.flag hflag s.P.length u b
      refine ⟨ready s.flag.next s.P.length [true, true] (decide (u ≥ 1)) (u - 1) b, ?_, ?_⟩
      · rw [decide_eq_true (by omega : 2 ≤ u+3), show u+3-2=1+u by omega]
        exact hnxt
      simp only [Located, Arrived, show u+3-2 ≠ 0 by omega, ↓reduceIte, prelay]
      congr 1

theorem code_next {s t : St} {f g : ℕ} {b : ℤ} {a : GCfg (Fin 46)}
    (hl : Located s f b a) (h : fstep f s = .next t g) :
    ∃ a', Rq a a' ∧ Located t g b a' := by
  unfold fstep at h
  split at h
  · contradiction
  rename_i hf
  rw [Located, Arrived, ite_eq_right hf] at hl
  subst a
  rcases hd : dec s.P with _ | ⟨P, w⟩ <;> simp only [hd] at h
  · rcases hq : qend s with _ | u <;> simp only [hq] at h
    · contradiction
    split at h
    · contradiction
    rename_i hcost
    cases h
    exact code_qe hd hq (by omega) (by omega)
  · unfold St.need at h
    split at h
    · contradiction
    rename_i hl
    obtain ⟨F, rfl⟩ : ∃ F, f = F + 2 := ⟨f - 2, by omega⟩
    have rb (hn : ∀ r, r ≤ F → ¬ HaltsWith (guest P) r) :
        ∃ a',
        Rq (layout s (F+2) b) a' ∧ Located (rollback s P) (F+2) b a' := by
      exact ⟨_, restore _ _ b hd hn,
        by rw [Located, Arrived, ite_eq_right (by omega)]; rfl⟩
    rcases hh : hr (guest P) with _ | r <;> simp only [hh, Nat.add_sub_cancel] at h
    · cases h
      exact rb (fun r _ => hr_none hh r)
    split at h
    · rename_i hr
      cases h
      exact recordHalt _ _ b hd hh hr
    · rename_i hr
      cases h
      refine rb ?_
      intro r' h' h''
      have := halts_unique (hr_some hh) h''
      omega

theorem code_quiet {s : St} {f : ℕ} {b : ℤ} {a : GCfg (Fin 46)}
    (hs : 3 ≤ Φ s) (hl : Located s f b a) (h : fstep f s = .quiet) :
    Rq a (layout s0 (Φ s + f - 1) (b-1)) := by
  unfold fstep at h
  split at h
  · contradiction
  rename_i hf
  rw [Located, Arrived, ite_eq_right hf] at hl
  subst a
  rcases hd : dec s.P with _ | ⟨P, w⟩ <;> simp only [hd] at h
  · rcases hq : qend s with _ | u <;> simp only [hq] at h
    · unfold qend at hq
      split at hq
      · contradiction
      · rename_i hc
        split at hq
        · rename_i hflag
          have hn : 3 ≤ s.P.length := by unfold Φ at hs; omega
          simp only [hflag, prelay, Φ, hc, Nat.zero_add, layout, s0]
          conv => lhs; rw [dec_none_rep hd]
          have he := qeQ s.P.length (decide (2 ≤ f)) (f-2) b (by simp; omega) hn
          rw [decide_eq_true (by omega : 2 ≤ s.P.length + f - 1)]
          rw [show s.P.length + (f-2) + (if decide (2 ≤ f) then 2 else 1) - 3 =
            s.P.length + f - 1 - 2 by
              split <;> rename_i hh <;> simp at hh <;> omega] at he
          exact he
        · contradiction
    · split at h <;> contradiction
  · split at h
    · contradiction
    · split at h
      · split at h <;> contradiction
      · contradiction

private theorem short_step {s : St} {P w : List Bool} {b : ℤ}
    (hd : dec s.P = some (P, w)) :
    Ring (Φ (commit s P 0)) (layout s 1 b) (layout (commit s P 0) 1 b) := by
  obtain ⟨rd, v, ur, hp, he⟩ :=
    run_short (leftPart s.flag s.C) P b (positive_of_dec hd)
  exact (failed s.flag s.C P rd ur v 1 b hp).before
    ((decrement s.flag s.C false 0 b hd).trans he).ra

private theorem short_qe {s t : St} {b : ℤ} {a : GCfg (Fin 46)}
    (hd : dec s.P = none) (hq : qend s = some t)
    (h : Ring (Φ s) a (layout s 1 b)) :
    Ring (Φ t) a (layout t 1 b) := by
  have hr := dec_none_rep hd
  unfold qend at hq
  split at hq
  · rename_i c hc
    cases hq
    rw [show Φ ⟨s.flag, c, merged s⟩ = Φ s by simp [Φ, hc, merged]; omega]
    refine h.after (Rq.ra ?_)
    unfold layout prelay merged
    simp only [hc]
    conv => lhs; rw [hr]
    apply qeM
  · rename_i hc
    split at hq
    · contradiction
    · rename_i hf
      cases hq
      refine Ring.before ?_ h.ra
      have he := qeRF s.flag hf s.P.length false b
      simp only [layout, prelay, hc]
      conv => enter [2,3]; rw [hr]
      exact he

/-- Once the seed is zero all later decrements in the same round beep.
The last such beep supplies a distance witness for the next budget. -/
private theorem finish_short (s : St) {b : ℤ} {a : GCfg (Fin 46)}
    (hs : 3 ≤ Φ s) (h : Ring (Φ s) a (layout s 1 b)) :
    ∃ k, weight s 1 ≤ k + 1 ∧ Ring k a (layout s0 k (b-1)) := by
  induction e : μ s using WellFoundedLT.induction generalizing s with
  | ind m ih =>
    rcases hd : dec s.P with _ | ⟨P, w⟩
    · rcases hq : qend s with _ | t
      · have hh : fstep 1 s = .quiet := by simp [fstep, hd, hq]
        have hr := code_quiet (b := b) (a := layout s 1 b) hs
          (by simp [Located, Arrived, layout]) hh
        rw [Nat.add_sub_cancel] at hr
        exact ⟨Φ s, le_rfl, h.after hr.ra⟩
      · have hw := weight_qend (f := 1) (g := 1) hq (by omega)
        obtain ⟨k, hk, he⟩ := ih _ (e ▸ μ_qend hq) t (hs.trans hw.1)
          (short_qe hd hq h) rfl
        exact ⟨k, hw.2.trans hk, he⟩
    · obtain ⟨he, hw⟩ := weight_short hd
      obtain ⟨k, hk, hr⟩ := ih _ (e ▸ μ_commit hd 0) _ (by omega)
        ((short_step hd).before h.ra) rfl
      exact ⟨k, hw.trans hk, hr⟩

theorem code_beep {s : St} {f : ℕ} {b : ℤ} {a : GCfg (Fin 46)}
    (hs : 3 ≤ Φ s) (hl : Located s f b a) (h : fstep f s = .beep) :
    ∃ k, weight s f ≤ k + 1 ∧ Ring k a (layout s0 k (b-1)) := by
  unfold fstep at h
  split at h
  · rename_i hf
    subst f
    rw [Located, Arrived, ite_eq_left rfl] at hl
    obtain ⟨k, hk, hr⟩ := finish_short s hs hl
    exact ⟨k, by unfold weight at *; omega, hr⟩
  rename_i hf
  rw [Located, Arrived, ite_eq_right hf] at hl
  subst a
  rcases hd : dec s.P with _ | ⟨P, w⟩ <;> simp only [hd] at h
  · rcases hq : qend s with _ | t <;> simp only [hq] at h
    · contradiction
    split at h
    · rename_i hf'
      unfold qcost at hf'
      have hc : s.C = 0 := by split at hf' <;> omega
      have hf1 : f = 1 := by simp [hc] at hf'; omega
      subst f
      have hw := weight_qend (f := 1) (g := 1) hq (by omega)
      suffices hr : Ring (Φ t) (layout s 1 b) (layout t 1 b) by
        obtain ⟨k, hk, hr'⟩ := finish_short t (hs.trans hw.1) hr
        exact ⟨k, hw.2.trans hk, hr'⟩
      simp only [qend, hc] at hq
      split at hq
      · contradiction
      rename_i hh
      cases hq
      simp only [layout, prelay, hc]
      conv => enter [2,3]; rw [dec_none_rep hd]
      exact (qeRF s.flag hh s.P.length false b)
    · contradiction
  · unfold St.need at h
    split at h
    · rename_i hi
      have : f = 1 := by omega
      subst f
      obtain ⟨he, hw⟩ := weight_short hd
      obtain ⟨k, hk, hr⟩ := finish_short (commit s P 0) (by omega) (short_step hd)
      exact ⟨k, hw.trans hk, hr⟩
    · split at h
      · split at h <;> contradiction
      · contradiction

end BBB.Sub
