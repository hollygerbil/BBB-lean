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
    Rq (prelay p c Q (F+1) b) (prelay p c (P ++ [false]) (F+1) b) := by
  obtain ⟨rd, ur, hp, he⟩ := run_exh (leftPart p c) P F (base p b) hn
  obtain ⟨a, ha, hl⟩ := nextRecord p c P rd ur true 0 (F+1) b hp
  simp only [Arrived, Nat.succ_ne_zero, ↓reduceIte] at hl
  subst a
  unfold prelay
  rw [Nat.add_sub_cancel]
  exact (decrement p c true F (base p b) hd).trans (he.trans ha)

theorem recordHalt (p : Phase) (c : ℕ) {Q P w : List Bool} {F r : ℕ} (b : ℤ)
    (hd : dec Q = some (P, w)) (hh : hr (guest P) = some r) (hr : r ≤ F) :
    ∃ a, Rq (prelay p c Q (F+1) b) a ∧
      Arrived p c (P ++ List.replicate (r+1) false) (F-r) b a := by
  obtain ⟨rd, v, ur, hp, he⟩ := run_halt (leftPart p c) P F (base p b)
    (hr_some hh) hr (positive_of_dec hd)
  obtain ⟨a, ha, hl⟩ := nextRecord p c P rd ur v r (F-r) b hp
  rw [List.replicate_succ, List.cons_append] at he
  refine ⟨a, ?_, hl⟩
  rw [prelay, Nat.add_sub_cancel]
  exact (decrement p c true F (base p b) hd).trans (he.trans ha)

theorem Ring.weaken {n m : ℕ} {a b : GCfg (Fin 45)} (h : Ring n a b) (hm : m ≤ n) :
    Ring m a b := by
  obtain ⟨x, h, hb, ⟨z, hz, hx⟩, he⟩ := h
  exact ⟨x, h, hb, ⟨z, hz, by omega⟩, he⟩

private theorem code_qe {s t : St} {f : ℕ} {b : ℤ}
    (hs : 5 ≤ Φ s) (hd : dec s.P = none)
    (hq : qend s = some t) (hf : 0 < f) :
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
      have hinit : s.flag = .init := by cases h : s.flag <;> first | rfl | contradiction
      have hn : 2 ≤ s.P.length := by simp [Φ, hC, hflag] at hs; omega
      rw [show qcost s = 1 by simp [qcost, hC]]
      rw [layout, prelay, hC, hinit]
      conv => enter [1,a,1,1,3]; rw [hr]
      rcases f with _ | _ | F
      · omega
      · exact ⟨_, Rq.refl _, qeRF s.P.length b hn⟩
      · exact ⟨_, qeR s.P.length F b hn, rfl⟩

theorem code_next {s t : St} {f g : ℕ} {b : ℤ} {a : GCfg (Fin 45)}
    (hs : 5 ≤ Φ s) (hl : Located s f b a) (h : fstep f s = .next t g) :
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
    cases h
    exact code_qe hs hd hq (by omega)
  · unfold St.need at h
    split at h
    · contradiction
    obtain ⟨F, rfl⟩ : ∃ F, f = F + 1 := ⟨f - 1, by omega⟩
    have rb (hn : ∀ r, r ≤ F → ¬ HaltsWith (guest P) r) :
        ∃ a',
        Rq (layout s (F+1) b) a' ∧ Located (rollback s P) (F+1) b a' := by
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

private theorem quiet_conditions {s : St} {f : ℕ} (h : fstep f s = .quiet) :
    f ≠ 0 ∧ dec s.P = none ∧ qend s = none := by
  unfold fstep at h
  split at h
  · contradiction
  rename_i hf
  refine ⟨hf, ?_⟩
  rcases hd : dec s.P with _ | ⟨P, w⟩ <;> simp only [hd] at h
  · refine ⟨rfl, ?_⟩
    cases hq : qend s with
    | none => rfl
    | some u => simp only [hq] at h; split at h <;> contradiction
  · split at h
    · contradiction
    · split at h
      · split at h <;> contradiction
      · contradiction

theorem code_quiet {s : St} {f : ℕ} {b : ℤ} {a : GCfg (Fin 45)}
    (hs : 5 ≤ Φ s) (hl : Located s f b a) (h : fstep f s = .quiet) :
    Rq a (layout s0 (Φ s + f) (b-10)) := by
  obtain ⟨hf, hd, hq⟩ := quiet_conditions h
  rw [Located, Arrived, ite_eq_right hf] at hl
  subst a
  have hc : s.C = 0 := by
    cases he : s.C with
    | zero => rfl
    | succ k => simp [qend, he] at hq
  have hf' : s.flag = .last := by simpa [qend, hc] using hq
  have hn : 3 ≤ s.P.length := by simp [Φ, hc, hf'] at hs; omega
  simp only [hf', prelay, Φ, hc, Nat.zero_add, layout, s0, base, ↓reduceIte]
  conv => lhs; rw [dec_none_rep hd]
  have he := qeQ s.P.length (f-1) (b-4) hn
  rw [show b - 4 - 6 = b - 10 by omega,
    show s.P.length + (f - 1) + 2 = s.P.length + 2 + f - 1 by omega] at he
  exact he

private theorem zero_of_beep {f : ℕ} {s : St} (h : fstep f s = .beep) : f = 0 := by
  by_contra hf
  have hc : ¬ f < qcost s := by unfold qcost; split <;> omega
  have hn : ¬ f < s.need := by unfold St.need; omega
  simp only [fstep, hf, hc, hn, ↓reduceIte] at h
  split at h
  · split at h
    · split at h <;> contradiction
    · contradiction
  · split at h <;> contradiction

/-- With only the seed left, the fuel can stay unchanged only on a
timeout or a merge. Neither can finish the final countdown. In particular,
a decrement to zero executes a delete with no appends. -/
private theorem one_fuel {s t : St} {g : ℕ}
    (ht : 5 ≤ Φ t) (h : fstep 1 s = .next t g) :
    g = 0 ∨ (g = 1 ∧ (dec t.P = none → qend t = none → False)) := by
  rcases hd : dec s.P with _ | ⟨P, w⟩ <;> simp only [fstep, hd, St.need, Nat.one_ne_zero,
    lt_self_iff_false, ↓reduceIte] at h
  · cases hc : s.C with
    | succ c =>
      obtain ⟨rfl, rfl⟩ : (⟨s.flag, c, merged s⟩ : St) = t ∧ 1 = g := by
        simpa [qend, qcost, hc] using h
      refine .inr ⟨rfl, ?_⟩
      intro he he'
      have hc0 : c = 0 := by cases c with
        | zero => rfl
        | succ c => simp [qend] at he'
      have hp : s.P.length ≠ 0 := by
        simp [Φ, merged, hc0] at ht
        split at ht <;> omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hp
      simp [merged, hj, List.replicate_succ, dec] at he
    | zero =>
      by_cases hf : s.flag = .last
      · simp [qend, hc, hf] at h
      · have h' : (⟨s.flag.next, s.P.length - 2, [true]⟩ : St) = t ∧ 0 = g := by
          simpa [qend, qcost, hc, hf] using h
        exact .inl h'.2.symm
  · by_cases hz : ofBits P = 0
    · have he : hr (guest P) = some 0 := by
        rw [guest, ite_eq_left hz]
        exact hr_eq (halts_del [])
      have h' : commit s P 0 = t ∧ 0 = g := by simpa [he] using h
      exact .inl h'.2.symm
    have hne : dec (rollback s P).P ≠ none := by
      rw [Ne, dec_none_iff, rollback_val]
      exact hz
    split at h
    · split at h
      · cases h; exact .inl (by omega)
      · cases h; exact .inr ⟨rfl, fun he _ => hne he⟩
    · cases h; exact .inr ⟨rfl, fun he _ => hne he⟩

/-- Continue after a beep with only the seed remaining. Other guests may
time out, but the last decrement of the final countdown beeps. Its position
bounds the budget at the beginning of the next round. -/
theorem finish_short (s : St) {b : ℤ} {a : GCfg (Fin 45)}
    (hs : 5 ≤ Φ s) (h : Ra a (layout s 1 b))
    (hp : dec s.P = none → qend s = none → Ring (Φ s + 1) a (layout s 1 b)) :
    ∃ k, weight s 1 ≤ k ∧ Ring k a (layout s0 k (b-10)) := by
  induction e : μ s using WellFoundedLT.induction generalizing s with
  | ind m ih =>
    have hl : Located s 1 b (layout s 1 b) := by simp [Located, Arrived, layout]
    cases hf : fstep 1 s with
    | beep => exact False.elim (Nat.one_ne_zero (zero_of_beep hf))
    | quiet =>
      obtain ⟨_, hd, hq⟩ := quiet_conditions hf
      exact ⟨Φ s + 1, le_rfl, (hp hd hq).after (code_quiet hs hl hf).ra⟩
    | next t g =>
      obtain ⟨ht, hw⟩ := weight_next hs hf
      obtain ⟨x, hx, ht'⟩ := code_next hs hl hf
      have hax := h.trans hx.ra
      have hμ := μ_fstep hf
      rcases one_fuel ht hf with rfl | ⟨rfl, hn⟩
      · rw [Located, Arrived, ite_eq_left rfl] at ht'
        have hr := ht'.before hax
        obtain ⟨k, hk, he⟩ := ih _ (e ▸ hμ) t ht hr.ra
          (fun _ _ => hr.weaken (by unfold Φ; split <;> omega)) rfl
        exact ⟨k, hw.trans (le_trans (by unfold weight; omega) hk), he⟩
      · rw [Located, Arrived, ite_eq_right Nat.one_ne_zero] at ht'
        subst x
        obtain ⟨k, hk, he⟩ := ih _ (e ▸ hμ) t ht hax
          (fun hd hq => False.elim (hn hd hq)) rfl
        exact ⟨k, hw.trans hk, he⟩

theorem code_beep {s : St} {f : ℕ} {b : ℤ} {a : GCfg (Fin 45)}
    (hs : 5 ≤ Φ s) (hl : Located s f b a) (h : fstep f s = .beep) :
    ∃ k, weight s f ≤ k ∧ Ring k a (layout s0 k (b-10)) := by
  obtain rfl := zero_of_beep h
  rw [Located, Arrived, ite_eq_left rfl] at hl
  obtain ⟨k, hk, hr⟩ := finish_short s hs hl.ra
    (fun _ _ => hl.weaken (by unfold Φ; split <;> omega))
  exact ⟨k, by unfold weight at *; omega, hr⟩

end BBB.Sub
