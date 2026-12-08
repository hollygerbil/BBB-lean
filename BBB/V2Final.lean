import BBB.V2Round
import BBB.V2Write

/-!
# V2: the final theorem with the 242-state machine

Designed by Claude (Anthropic) under Alon Yuval's direction.
Writer (25 states) + body (215 states, entered at the program root after the writer and at
`CONT 1` for every later round) + beep and back states = 242 states. Round `j` (with `t = j + 1`)
beeps iff some query of the round has a code halting exactly at `t`; from round `V2.Ffin - 1` on
only that round beeps, so `BBB N > V2.Ffin ≥ BB^[BB N] N` for `242 ≤ N ≤ 399`; the 400-state
theorem covers `N ≥ 400`.
-/

namespace BBB
namespace V2M

open IPT IPTM BL Frag

theorem tape0 : tapeL (V2W.Li 14) = tpc [] 0 F0 (lay.map c0.r) lay.length := by
  have h := tpc_end [] F0 (lay.map c0.r)
  rw [List.length_map] at h
  rw [h, V2W.Li14]
  rfl

/-- The sequence of round boundaries after rounds `0, 1, …` (chosen). -/
noncomputable def seqV : ∀ m : ℕ, {x : (ℤ → Bool) × ℤ // Bdry (lay.map (R (m + 1))) x.1 x.2}
  | 0 => ⟨(tm_round0.choose_spec.choose, tm_round0.choose_spec.choose_spec.choose),
      tm_round0.choose_spec.choose_spec.choose_spec.2⟩
  | m + 1 =>
    let x := seqV m
    let h := tm_round (m + 1) x.2
    ⟨(h.choose_spec.choose, h.choose_spec.choose_spec.choose),
      h.choose_spec.choose_spec.choose_spec.2⟩

noncomputable def TT : ℕ → (ℤ → Bool) × ℤ
  | 0 => (tapeL (V2W.Li 14), 1)
  | m + 1 => (seqV m).1

theorem runs0 : ∃ k, (mach P).Runs (.node P.root) (TT 0).1 (TT 0).2 k (bit 0) (TT 1).1 (TT 1).2 := by
  refine ⟨tm_round0.choose, ?_⟩
  have := tm_round0.choose_spec.choose_spec.choose_spec.1
  simp only [TT, seqV]
  rw [tape0]
  exact this

theorem runsS (m : ℕ) : ∃ k, (mach P).Runs (.CONT 1) (TT (m + 1)).1 (TT (m + 1)).2 k (bit (m + 1))
    (TT (m + 2)).1 (TT (m + 2)).2 :=
  ⟨_, (tm_round (m + 1) (seqV m).2).choose_spec.choose_spec.choose_spec.1⟩

/-- The body: the machine restricted to its 215 states. -/
def Body : Frag {q // q ∈ S} Bool := restrict (mach P) S closed_S (.CONT 1) cont1_S

def s0 : {q // q ∈ S} := ⟨.node P.root, root_S⟩

theorem body_runs (t : ℕ) : ∃ k, Body.Runs (stQ Body s0 t) (TT t).1 (TT t).2 k (bit t)
    (TT (t + 1)).1 (TT (t + 1)).2 := by
  rcases t with _ | m
  · obtain ⟨k, r⟩ := runs0
    exact ⟨k, Runs.restrict closed_S cont1_S root_S r⟩
  · obtain ⟨k, r⟩ := runsS m
    exact ⟨k, Runs.restrict closed_S cont1_S cont1_S r⟩

theorem Ffin_pos : 1 ≤ V2.Ffin := by
  have := V2.X1_le_F V2.growth
  have := V2.X1_ge
  have : 1 ≤ 4 ^ 15 := Nat.one_le_pow _ _ (by norm_num)
  omega

theorem bit_late (t : ℕ) (ht : V2.Ffin - 1 < t) : bit t = false := by
  have hF := Ffin_pos
  have h := V2.round_late V2.growth (t := t + 1) (by omega)
  simp only [bit, decide_eq_false_iff_not, not_not]
  by_contra hc
  have := h.mp hc
  omega

theorem bit_F : bit (V2.Ffin - 1) = true := by
  have hF := Ffin_pos
  have h := V2.round_late V2.growth (t := V2.Ffin - 1 + 1) (by omega)
  simp only [bit, decide_eq_true_eq]
  exact h.mpr (by omega)

/-- **The 242-state machine beeps after time `V2.Ffin`.** -/
theorem Ffin_lt_BBB {N : ℕ} (hN : 242 ≤ N) : V2.Ffin < BBB N := by
  classical
  choose k hk using body_runs
  obtain ⟨kw, hw⟩ := V2W.writer_runs
  have hW : V2W.Wtr.Runs V2W.Wtr.start (fun _ => false) 0 kw () (TT 0).1 (TT 0).2 :=
    Runs.restrict V2W.closed_SV V2W.wr0_SV V2W.wr0_SV hw
  have hkw : 0 < kw := hW.pos
  have key := le_BBB_of_body0 V2W.Wtr Body s0 TT k bit kw hW hk
    ⟨V2.Ffin - 1, bit_late⟩ bit_F (N := N) (by
      rw [Fintype.card_coe, Fintype.card_coe, V2W.card_SV, card_S]; omega)
  have := Ffin_pos
  omega

end V2M

/-- **`BBB N > BB^[BB N] N` for every `N ≥ 242`** (our convention). -/
theorem BBB_gt_iterBB_242 : ∀ N ≥ 242, BB^[BB N] N < BBB N := fun N hN => by
  by_cases h : N ≤ 399
  · exact lt_of_le_of_lt (V2.dom N h) (V2M.Ffin_lt_BBB hN)
  · exact BBB_gt_iterBB_400 N (by omega)

/-- The same in the literature convention (one-based last-beep score). -/
theorem BBBlit_gt_iterBB_242 : ∀ N ≥ 242, BB^[BB N] N < BBBlit N := fun N hN =>
  lt_of_lt_of_le (BBB_gt_iterBB_242 N hN) (BBB_le_BBBlit N)

end BBB
