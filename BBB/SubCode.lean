import BBB.SubPrep
import BBB.SubPh4
import BBB.SubRun

/-!
# Simulation of one step of the bounded search

Every completed record appends at least one zero. After an overflow the
guest leaves the whole budget available. After an exact fit the next
seed will be zero. The placement predicate covers both cases.
-/

namespace BBB.Sub

open V2

private theorem good_record {s : St} {P w : List Bool} (hd : dec s.P = some (P, w)) (n : ℕ) :
    Good (afterGuest s P n).P := by
  refine .inr ⟨P ++ List.replicate n false, ?_, ?_⟩
  · simp [afterGuest, List.replicate_succ']
  · simp [positive_of_dec hd]

private theorem code_rb {s : St} {P w : List Bool} {F : ℕ} {b : ℤ}
    (hg : Good s.P) (hd : dec s.P = some (P, w))
    (hn : ∀ r, r ≤ F → ¬ HaltsWith (guest P) r) :
    Good (rollback s P).P ∧ ∃ a, Rq (layout s (F+2) b) a ∧ Located (rollback s P) (F+2) b a := by
  have hh := high_on_timeout hg hd (fun h => hn 0 (Nat.zero_le _) (hr_some h))
  obtain ⟨rd, ur, hp, he⟩ := run_exh (leftPart s.flag s.C) P F b hn hh
  obtain ⟨a, ha, hl⟩ := nextRecord s P rd ur true 0 (F+2) b hp (by omega)
  refine ⟨good_record hd 0, a, ?_, hl⟩
  rw [layout, decide_eq_true (by omega : 2 ≤ F+2), Nat.add_sub_cancel]
  exact (decrement s true F b hd).trans (he.trans ha)

private theorem code_cm {s : St} {P w : List Bool} {F r : ℕ} {b : ℤ}
    (hd : dec s.P = some (P, w)) (hh : hr (guest P) = some r) (hr : r ≤ F) :
    Good (commit s P r).P ∧ ∃ a, Rq (layout s (F+2) b) a ∧ Located (commit s P r) (F-r) b a := by
  obtain ⟨rd, ur, hp, he⟩ := run_halt (leftPart s.flag s.C) P F b (hr_some hh) hr
  obtain ⟨a, ha, hl⟩ := nextRecord s P rd ur false (r+1) (F-r) b hp (by simp)
  refine ⟨good_record hd (r+1), a, ?_, hl⟩
  rw [layout, decide_eq_true (by omega : 2 ≤ F+2), Nat.add_sub_cancel]
  exact (decrement s true F b hd).trans (he.trans ha)

private theorem code_qe {s t : St} {f : ℕ} {b : ℤ} (hd : dec s.P = none)
    (hq : qend s = some t) : Rq (layout s f b) (layout t f b) := by
  have hr := dec_none_rep hd
  unfold qend at hq
  split at hq
  · rename_i c hc
    cases hq
    unfold layout merged
    simp only [hc]
    conv => lhs; rw [hr]
    apply qeM
  · rename_i hc
    split at hq
    · contradiction
    · rename_i hf
      cases hq
      unfold layout
      simp only [hc, Bool.eq_false_iff.mpr hf]
      conv => lhs; rw [hr]
      apply qeR

theorem code_next {s t : St} {f g : ℕ} {b : ℤ} {a : GCfg (Fin 48)}
    (hg : Good s.P) (hl : Located s f b a) (h : fstep f s = .next t g) :
    Good t.P ∧ ∃ a', Rq a a' ∧ Located t g b a' := by
  unfold fstep at h
  split at h
  · contradiction
  rename_i hf
  rw [Located, ite_eq_right hf] at hl
  subst a
  rcases hd : dec s.P with _ | ⟨P, w⟩ <;> simp only [hd] at h
  · rcases hq : qend s with _ | u <;> rw [hq] at h
    · contradiction
    · cases h
      exact ⟨good_qend hg hd hq, _, code_qe hd hq, by simp [Located, hf]⟩
  · unfold St.need at h
    split at h
    · contradiction
    · obtain ⟨F, rfl⟩ : ∃ F, f = F + 2 := ⟨f - 2, by omega⟩
      rcases hh : hr (guest P) with _ | r <;> simp only [hh, Nat.add_sub_cancel] at h
      · cases h
        exact code_rb hg hd (fun r _ => hr_none hh r)
      · split at h
        · rename_i hr
          cases h
          exact code_cm hd hh hr
        · rename_i hr
          cases h
          refine code_rb hg hd ?_
          intro r' h' h''
          have := halts_unique (hr_some hh) h''
          omega

theorem code_quiet {s : St} {f : ℕ} {b : ℤ} {a : GCfg (Fin 48)}
    (hl : Located s f b a) (h : fstep f s = .quiet) :
    Rq a (K (s.C + s.P.length + f + 6 + 1) (b - 4)) := by
  unfold fstep at h
  split at h
  · contradiction
  rename_i hf
  rw [Located, ite_eq_right hf] at hl
  subst a
  rcases hd : dec s.P with _ | ⟨P, w⟩ <;> simp only [hd] at h
  · rcases hq : qend s with _ | u <;> rw [hq] at h
    · unfold qend at hq
      split at hq
      · contradiction
      · rename_i hc
        split at hq
        · rename_i hflag
          unfold layout
          rw [hc, hflag, Nat.zero_add]
          conv => lhs; rw [dec_none_rep hd]
          have he := qeQ s.P.length (decide (2 ≤ f)) (f-2) b (by simp; omega)
          rw [show s.P.length + f + 6 + 1 =
              s.P.length + (if decide (2 ≤ f) then 2 else 1) + (f-2) + 7 by
                split <;> rename_i hh <;> simp at hh <;> omega]
          exact he
        · contradiction
    · contradiction
  · split at h
    · contradiction
    · split at h
      · split at h <;> contradiction
      · contradiction


private theorem short_step {s : St} {P w : List Bool} {b : ℤ}
    (hd : dec s.P = some (P, w)) :
    Ring (Φ (rollback s P) + 1) (layout s 1 b) (layout (rollback s P) 1 b) := by
  obtain ⟨rd, ur, hp, he⟩ := run_short (leftPart s.flag s.C) P b
  exact (failed s P rd ur 0 b hp).before ((decrement s false 0 b hd).trans he).ra

/-- After the first beep, every decrement beeps again. At a merge
the total number of counter and program pairs stays the same. -/
private theorem finish_short (s : St) (b : ℤ) (a : GCfg (Fin 48))
    (h : Ring (Φ s + 1) a (layout s 1 b)) :
    ∃ g, Φ s + 1 ≤ g ∧ Ring g a (K (g + 7) (b - 4)) := by
  induction e : μ s using WellFoundedLT.induction generalizing s with
  | ind m ih =>
    rcases hd : dec s.P with _ | ⟨P, w⟩
    · rcases hq : qend s with _ | t
      · have hh : fstep 1 s = .quiet := by simp [fstep, hd, hq]
        have hr := code_quiet (b := b) (a := layout s 1 b) (by simp [Located]) hh
        exact ⟨Φ s + 1, le_rfl, h.after hr.ra⟩
      · have he : Φ t = Φ s := by
          unfold qend at hq
          split at hq
          · rename_i k hc
            cases hq
            simp [Φ, merged, hc]
            omega
          · rename_i hc
            split at hq
            · contradiction
            · cases hq; simp [Φ, hc]
        rw [← he] at h ⊢
        exact ih (μ t) (e ▸ μ_qend hq) t (h.after (code_qe hd hq).ra) rfl
    · have hb := (short_step (b := b) hd).before h.ra
      obtain ⟨g, hg, hr⟩ := ih _ (e ▸ μ_rollback hd) _ hb rfl
      have he : Φ (rollback s P) = Φ s + 1 := by
        simp [Φ, rollback, (dec_val hd).2, Nat.add_assoc]
      exact ⟨g, by omega, hr⟩

theorem code_beep {s : St} {f : ℕ} {b : ℤ} {a : GCfg (Fin 48)}
    (hl : Located s f b a) (h : fstep f s = .beep) :
    ∃ g, Φ s + f ≤ g ∧ Ring g a (K (g + 7) (b - 4)) := by
  unfold fstep at h
  split at h
  · rename_i hf
    subst f
    rw [Located, ite_eq_left rfl] at hl
    obtain ⟨t, ht, hr⟩ := hl
    rw [Nat.add_zero, ← ht]
    exact finish_short t b a hr
  rename_i hf
  rw [Located, ite_eq_right hf] at hl
  subst a
  rcases hd : dec s.P with _ | ⟨P, w⟩ <;> simp only [hd] at h
  · split at h <;> contradiction
  · unfold St.need at h
    split at h
    · have hf1 : f = 1 := by omega
      subst f
      obtain ⟨g, hg, hr⟩ := finish_short _ b _ (short_step hd)
      have he : Φ (rollback s P) = Φ s + 1 := by
        simp [Φ, rollback, (dec_val hd).2, Nat.add_assoc]
      exact ⟨g, by omega, hr⟩
    · split at h
      · split at h <;> contradiction
      · contradiction

end BBB.Sub
