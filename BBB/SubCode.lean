import BBB.SubProgress
import BBB.SubPrep
import BBB.SubPh4
import BBB.SubRun
import BBB.SubTwo
import BBB.SubWriter
import BBB.SubChain

/-!
# From the writer to the bounded search

Every completed record contributes high zeros. A timeout restores the
whole budget. At exact exhaustion a beep precedes the next placement.
The first short countdown, including one timeout, is treated separately
so that only two phases are needed in the ideal search.
-/

namespace BBB.Sub

open V2

theorem restore (p : Phase) (c : ℕ) {Q P w : List Bool} {F : ℕ} (G : List Pr) (b : ℤ)
    (hd : dec Q = some (P, w))
    (hh : (P.reverse.map Bool.not).head? = some true)
    (hn : ∀ r, r ≤ F → ¬ HaltsWith (guest P) r) :
    Rq (prelay p c Q (F+2) G b) (prelay p c (P ++ [false]) (F+2) G b) := by
  obtain ⟨rd, ur, hp, he⟩ := run_exh (leftPart p c G) P F b hn hh
  obtain ⟨a, ha, hl⟩ := nextRecord p c P rd ur true 0 (F+2) G b hp
  simp only [Arrived, Nat.succ_ne_zero, ↓reduceIte] at hl
  subst a
  unfold prelay
  rw [decide_eq_true (by omega : 2 ≤ F+2), Nat.add_sub_cancel]
  exact (decrement p c true F G b hd).trans (he.trans ha)

theorem recordHalt (p : Phase) (c : ℕ) {Q P w : List Bool} {F r : ℕ} (G : List Pr) (b : ℤ)
    (hd : dec Q = some (P, w)) (hh : hr (guest P) = some r) (hr : r ≤ F) :
    ∃ a, Rq (prelay p c Q (F+2) G b) a ∧
      Arrived p c (P ++ List.replicate (r+2) false) (F-r) G b a := by
  obtain ⟨rd, v, ur, hp, he⟩ := run_halt (leftPart p c G) P F b
    (hr_some hh) hr (positive_of_dec hd)
  obtain ⟨a, ha, hl⟩ := nextRecord p c P rd ur v (r+1) (F-r) G b hp
  refine ⟨a, ?_, hl⟩
  rw [prelay, decide_eq_true (by omega : 2 ≤ F+2), Nat.add_sub_cancel]
  exact (decrement p c true F G b hd).trans (he.trans ha)

theorem recordPos (p : Phase) (c : ℕ) {Q P w : List Bool} {F r : ℕ} (G : List Pr) (b : ℤ)
    (hd : dec Q = some (P, w)) (hh : hr (guest P) = some r) (hr : r < F) :
    Rq (prelay p c Q (F+2) G b)
      (prelay p c (P ++ List.replicate (r+2) false) (F-r) G b) := by
  obtain ⟨a, ha, hl⟩ := recordHalt p c G b hd hh hr.le
  rw [Arrived, ite_eq_right (by omega : F - r ≠ 0)] at hl
  exact hl ▸ ha

theorem restart (g : ℕ) (hg : 2 ≤ g) (G : List Pr) (b : ℤ) :
    Rq (K (g+12) G b) (layout s0 g G b) := by
  have h1 := writer (g+5) G b
  have h2 := recordPos .init 0 (Q := [true, true]) (F := g+5) (w := [true])
    G b rfl hr_two (by omega)
  have h3 := restore .init 0 (Q := [false, true,false, false, false])
    (P := [true,false, false, false, false]) (w := [false, false, false]) (F := g+2)
    G b rfl rfl (fun r _ => hr_none timeout5 r)
  have hh : hr (guest (List.replicate 6 false)) = some 0 := hr_eq (halts_del [])
  have h4 := recordPos .init 0 (Q := true :: List.replicate 5 false) (w := List.replicate 5 false)
    (F := g+2) G b rfl hh (by omega)
  have h5 := qeR .init (by decide) 8 (g-1) G b (by decide)
  rw [show 1+(g-1) = g by omega, show g-1-1 = g-2 by omega,
    decide_eq_true (by omega : g-1 ≥ 1)] at h5
  unfold layout prelay
  rw [decide_eq_true hg]
  simp only [prelay, decide_eq_true (by omega : 2 ≤ g+7),
    decide_eq_true (by omega : 2 ≤ g+2), Nat.add_sub_cancel, Nat.sub_zero] at h2 h4
  exact (((h1.trans h2).trans h3).trans h4).trans h5

theorem Ring.weaken {n m : ℕ} {a b : GCfg (Fin 47)} (h : Ring n a b) (hm : m ≤ n) :
    Ring m a b := by
  obtain ⟨x, h, hb, ⟨z, hz, hx⟩, he⟩ := h
  exact ⟨x, h, hb, ⟨z, hz, by omega⟩, he⟩

private theorem code_qe {s t : St} {f : ℕ} {G : List Pr} {b : ℤ}
    (hs : 9 ≤ Φ s) (hd : dec s.P = none)
    (hq : qend s = some t) (hf : 0 < f) (hc : qcost s ≤ f) :
    ∃ a, Rq (layout s f G b) a ∧ Located t (f - qcost s) G b a := by
  have hr := dec_none_rep hd
  unfold qend at hq
  split at hq
  · rename_i c hC
    cases hq
    refine ⟨layout ⟨s.flag, c, merged s⟩ f G b, ?_, by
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
      have hn : 1 ≤ s.P.length := by unfold Φ at hs; omega
      rw [show qcost s = 2 by simp [qcost, hC]] at hc ⊢
      have he : s.phase = .mid := by simp [St.phase, hflag]
      rw [layout, he, prelay, hC]
      conv => enter [1,a,1,1,3]; rw [hr]
      rcases eq_or_lt_of_le hc with rfl | hlt
      · refine ⟨_, Rq.refl _, ?_⟩
        have hh := qeRF .mid (by decide) _ true G b hn
        rw [Located, Arrived, ite_eq_left rfl]
        exact hh.weaken (by simp; omega)
      obtain ⟨u, hu⟩ : ∃ u, f = u + 3 := ⟨f-3, by omega⟩
      subst f
      have hnxt := qeR .mid (by decide) _ u G b hn
      refine ⟨ready .last (s.P.length - 1) [true, true] (decide (u ≥ 1)) (u - 1) G b, ?_, ?_⟩
      · rw [decide_eq_true (by omega : 2 ≤ u+3), show u+3-2=1+u by omega]
        exact hnxt
      simp only [Located, Arrived, show u+3-2 ≠ 0 by omega, ↓reduceIte, prelay, St.phase]
      congr 1

theorem code_next {s t : St} {f g : ℕ} {G : List Pr} {b : ℤ} {a : GCfg (Fin 47)}
    (hs : 9 ≤ Φ s) (hg : Good s.P) (hl : Located s f G b a) (h : fstep f s = .next t g) :
    Good t.P ∧ ∃ a', Rq a a' ∧ Located t g G b a' := by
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
    exact ⟨good_qend hq, code_qe hs hd hq (by omega) (by omega)⟩
  · unfold St.need at h
    split at h
    · contradiction
    rename_i hl
    obtain ⟨F, rfl⟩ : ∃ F, f = F + 2 := ⟨f - 2, by omega⟩
    have rb (hn : ∀ r, r ≤ F → ¬ HaltsWith (guest P) r) :
        Good (rollback s P).P ∧ ∃ a',
        Rq (layout s (F+2) G b) a' ∧ Located (rollback s P) (F+2) G b a' := by
      have hh := high_on_timeout hg hd (by intro h; exact fun he => hl (.inr ⟨h, by omega⟩)) hn
      exact ⟨.inr ⟨P, rfl⟩, _, restore _ _ G b hd hh hn,
        by rw [Located, Arrived, ite_eq_right (by omega)]; rfl⟩
    rcases hh : hr (guest P) with _ | r <;> simp only [hh, Nat.add_sub_cancel] at h
    · cases h
      exact rb (fun r _ => hr_none hh r)
    split at h
    · rename_i hr
      cases h
      exact ⟨.inr ⟨P ++ List.replicate (r+1) false, by simp [commit, List.replicate_succ']⟩,
        recordHalt _ _ G b hd hh hr⟩
    · rename_i hr
      cases h
      refine rb ?_
      intro r' h' h''
      have := halts_unique (hr_some hh) h''
      omega

def history (G : List Pr) := fuelP :: Sp :: blank :: G

theorem code_quiet {s : St} {f : ℕ} {G : List Pr} {b : ℤ} {a : GCfg (Fin 47)}
    (hl : Located s f G b a) (h : fstep f s = .quiet) :
    Rq a (K (Φ s + f + 2) (history G) b) ∧ weight s f = Φ s + f + 1 := by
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
          refine ⟨?_, by simp [weight, credit, hflag, hc, dec_none_iff.mp hd, stillAhead]⟩
          simp only [St.phase, hflag, ↓reduceIte, prelay, Φ, hc, Nat.zero_add]
          conv => lhs; rw [dec_none_rep hd]
          have he := qeQ s.P.length (decide (2 ≤ f)) (f-2) G b (by simp; omega)
          rw [show s.P.length + f + 2 =
              s.P.length + (f-2) + (if decide (2 ≤ f) then 2 else 1) + 2 by
                split <;> rename_i hh <;> simp at hh <;> omega]
          exact he
        · contradiction
    · split at h <;> contradiction
  · split at h
    · contradiction
    · split at h
      · split at h <;> contradiction
      · contradiction

private theorem short_step {s : St} {P w : List Bool} {G : List Pr} {b : ℤ}
    (hd : dec s.P = some (P, w)) :
    Ring (Φ (commit s P 0) - 1) (layout s 1 G b) (layout (commit s P 0) 1 G b) := by
  obtain ⟨rd, v, ur, hp, he⟩ :=
    run_short (leftPart s.phase s.C G) P b (positive_of_dec hd)
  exact (failed s.phase s.C P rd ur v 1 G b hp).before
    ((decrement s.phase s.C false 0 G b hd).trans he).ra

private theorem short_qe {s t : St} {G : List Pr} {b : ℤ} {a : GCfg (Fin 47)}
    (hs : 9 ≤ Φ s) (hd : dec s.P = none) (hq : qend s = some t)
    (h : Ring (Φ s - 1) a (layout s 1 G b)) :
    Ring (Φ t - 1) a (layout t 1 G b) := by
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
      have hn : 1 ≤ s.P.length := by unfold Φ at hs; omega
      have he := qeRF .mid (by decide) _ false G b hn
      simp only [layout, prelay, St.phase, hc, hf, ↓reduceIte]
      conv => enter [2,3]; rw [hr]
      exact he.weaken (by simp [Φ]; omega)

/-- Once the seed is zero all later decrements in the same round beep.
The last such beep supplies a distance witness for the next budget. -/
private theorem finish_short (s : St) {G : List Pr} {b : ℤ} {a : GCfg (Fin 47)}
    (hs : 9 ≤ Φ s) (h : Ring (Φ s - 1) a (layout s 1 G b)) :
    ∃ k, weight s 1 ≤ k + 11 ∧ Ring k a (K (k + 12) (history G) b) := by
  induction e : μ s using WellFoundedLT.induction generalizing s with
  | ind m ih =>
    rcases hd : dec s.P with _ | ⟨P, w⟩
    · rcases hq : qend s with _ | t
      · have hh : fstep 1 s = .quiet := by simp [fstep, hd, hq]
        obtain ⟨hr, hw⟩ := code_quiet (G := G) (b := b) (a := layout s 1 G b)
          (by simp [Located, Arrived, layout]) hh
        refine ⟨Φ s - 9, by omega, ?_⟩
        rw [show Φ s - 9 + 12 = Φ s + 1 + 2 by omega]
        exact (h.after hr.ra).weaken (by omega)
      · have hw := weight_qend (f := 1) (g := 1) hq hs (by omega)
        obtain ⟨k, hk, he⟩ := ih _ (e ▸ μ_qend hq) t (hs.trans hw.1)
          (short_qe hs hd hq h) rfl
        exact ⟨k, hw.2.trans hk, he⟩
    · obtain ⟨he, hw⟩ := weight_short hd
      obtain ⟨k, hk, hr⟩ := ih _ (e ▸ μ_commit hd 0) _ (by omega)
        ((short_step hd).before h.ra) rfl
      exact ⟨k, hw.trans hk, hr⟩

private theorem exceptional_end (s : St) (hp : s.P = [true, true]) (hs : 9 ≤ Φ s)
    (G : List Pr) (b : ℤ) :
    ∃ k, weight s 2 ≤ k + 11 ∧ Ring k (layout s 2 G b) (K (k + 12) (history G) b) := by
  let t : St := ⟨s.flag, s.C, [false, false, false, true, true]⟩
  let P := [true, true, true,false, true]
  have hd : dec t.P = some (P, [true]) := rfl
  have hx : Ra (layout s 2 G b) (layout t 1 G b) := by
    rw [layout, hp]
    exact exceptional _ _ _ _
  have he : Φ (commit t P 0) = Φ s + 5 := by
    simp [Φ, hp, t, P, commit]
  obtain ⟨k, hk, hr⟩ := finish_short (commit t P 0) (by omega) ((short_step hd).before hx)
  refine ⟨k, ?_, hr⟩
  have := credit_le s
  unfold weight at *
  rw [show (commit t P 0).flag = s.flag from rfl] at hk
  omega

theorem code_beep {s : St} {f : ℕ} {G : List Pr} {b : ℤ} {a : GCfg (Fin 47)}
    (hs : 9 ≤ Φ s) (hl : Located s f G b a) (h : fstep f s = .beep) :
    ∃ k, weight s f ≤ k + 11 ∧ Ring k a (K (k + 12) (history G) b) := by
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
      have hw := weight_qend (f := 1) (g := 1) hq hs (by omega)
      suffices hr : Ring (Φ t - 1) (layout s 1 G b) (layout t 1 G b) by
        obtain ⟨k, hk, hr'⟩ := finish_short t (hs.trans hw.1) hr
        exact ⟨k, hw.2.trans hk, hr'⟩
      have hn : 1 ≤ s.P.length := by unfold Φ at hs; omega
      simp only [qend, hc] at hq
      split at hq
      · contradiction
      rename_i hh
      cases hq
      simp only [layout, prelay, St.phase, hc, hh, ↓reduceIte]
      conv => enter [2,3]; rw [dec_none_rep hd]
      exact (qeRF .mid (by decide) _ false G b hn).weaken (by simp [Φ]; omega)
    · contradiction
  · unfold St.need at h
    split at h
    · rename_i hi
      rcases hi with h1 | ⟨hp, rfl⟩
      · have : f = 1 := by omega
        subst f
        obtain ⟨he, hw⟩ := weight_short hd
        obtain ⟨k, hk, hr⟩ := finish_short (commit s P 0) (by omega) (short_step hd)
        exact ⟨k, hw.trans hk, hr⟩
      · exact exceptional_end s hp hs G b
    · split at h
      · split at h <;> contradiction
      · contradiction

end BBB.Sub
