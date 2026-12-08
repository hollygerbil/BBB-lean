import BBB.V2Mach
import BBB.V2Sem
import BBB.V2Chain
import BBB.V2Dom
import BBB.V2Gap

/-!
# V2: rounds of the 242-state machine

Designed by Claude (Anthropic) under Alon Yuval's direction.
-/

namespace BBB
namespace V2M

open IPT IPTM BL

/-! ## Abstract rounds -/

section abstract
open Function V2

/-- Registers at the start of round `j` (`t = j + 1`, all else clean). -/
def R (j : ℕ) : St.Regs := update (fun _ => 0) 1 (j + 1)

/-- The beep bit of round `j`. -/
def bit (j : ℕ) : Bool := decide ((roundRes (j + 1) 0).2 ≠ 0)

/-- The exit path of a round with bit `b`. -/
def qE (b : Bool) : List Bool := if b then [true, true, false, true] else [true, true, true]

theorem ghStep_le (t n : ℕ) (a : ℕ × ℕ) (h : a.2 ≤ 1) : (ghStep t n a).2 ≤ 1 := by
  unfold ghStep; split_ifs <;> simp [h]

theorem down_le (t : ℕ) : ∀ n (a : ℕ × ℕ), a.2 ≤ 1 → (down (ghStep t) n a).2 ≤ 1
  | 0, a, h => h
  | n + 1, a, h => down_le t n _ (ghStep_le t n a h)

theorem qStep_le (t : ℕ) (a : ℕ × ℕ) (h : a.2 ≤ 1) : (qStep t a).2 ≤ 1 :=
  down_le t _ _ h

theorem iter_qStep_le (t : ℕ) : ∀ n (a : ℕ × ℕ), a.2 ≤ 1 → ((qStep t)^[n] a).2 ≤ 1
  | 0, a, h => h
  | n + 1, a, h => by
    rw [Function.iterate_succ_apply]; exact iter_qStep_le t n _ (qStep_le t a h)

theorem flag_le (t : ℕ) : (roundRes t 0).2 ≤ 1 := by
  unfold roundRes V2.pass
  exact iter_qStep_le t _ _ (iter_qStep_le t _ _ (by simp))

theorem clean_R (j : ℕ) : CleanR (R j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [R]

theorem abs_init : IPT.Reach mainT ⟨[], fun _ => 0⟩ ⟨[true], R 0⟩ := by
  rcases IPT.compile_correct' (S := 26) (s := .inc 1) (St.Ok_of_okB (by decide)) with
    ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h (by decide)
  · have := h mainT [false] (fun _ => 0) [true] rfl (by decide) rfl
    simpa [R, St.sem, show IPT.norm [false] = [] by decide] using this

theorem descend_end0 : IPT.descend mainT [true, true] = (.dnz 3, [true, true, false, false]) := by
  simp [mainT, IPS.endT, IPT.descend]
theorem descend_exitF : IPT.descend mainT [true, true, true] = (.exit false, [true, true, true]) := by
  simp [mainT, IPS.endT, IPT.descend]
theorem descend_exitT :
    IPT.descend mainT [true, true, false, true] = (.exit true, [true, true, false, true]) := by
  simp [mainT, IPS.endT, IPT.descend]

theorem descend_qE (b : Bool) : IPT.descend mainT (qE b) = (.exit b, qE b) := by
  cases b
  · exact descend_exitF
  · exact descend_exitT

/-- One round, abstractly: from the loop start to the exit leaf with the round's bit. -/
theorem abs_round (j : ℕ) : IPT.Reach mainT ⟨[true], R j⟩ ⟨qE (bit j), R (j + 1)⟩ := by
  have h1 : IPT.Reach mainT ⟨[true], R j⟩ ⟨[true, true], St.sem ROUND (R j)⟩ := by
    rcases IPT.compile_correctG (S := 26) okG_ROUND with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h (by decide +kernel)
    · exact h mainT [true, false] (R j) [true, true] rfl (by decide) (by simp [R])
  rw [sem_ROUND _ (clean_R j)] at h1
  set f := (roundRes (R j 1) (R j 3)).2 with hf
  have hR1 : R j 1 = j + 1 := by simp [R]
  have hR3 : R j 3 = 0 := by simp [R]
  rw [hR1, hR3] at hf
  set r1 := update (update (R j) 3 f) 1 (R j 1 + 1)
  have hle := flag_le (j + 1)
  have hn : R (j + 1) = update r1 3 0 := by
    funext z; simp only [r1, R, update_apply]; split_ifs <;> omega
  by_cases hf0 : f = 0
  · have hr0 : r1 3 = 0 := by simp [r1, hf0]
    have hb : bit j = false := by simp [bit, ← hf, hf0]
    have hs : IPT.step mainT ⟨[true, true], r1⟩ = some (⟨[true, true, true], r1⟩, false) := by
      simp only [IPT.step, descend_end0, hr0, ite_true]; rfl
    rw [hb, show qE false = [true, true, true] from rfl, hn, ← hr0, update_eq_self]
    exact h1.trans (.tail hs (.refl _))
  · have hr1 : r1 3 = 1 := by simp [r1]; omega
    have hb : bit j = true := by simp [bit, ← hf, hf0]
    have hs : IPT.step mainT ⟨[true, true], r1⟩ =
        some (⟨[true, true, false, true], update r1 3 (r1 3 - 1)⟩, false) := by
      simp only [IPT.step, descend_end0, hr1, one_ne_zero, ite_false]; rfl
    rw [hb, show qE true = [true, true, false, true] from rfl, hn]
    rw [hr1] at hs
    exact h1.trans (.tail hs (.refl _))

end abstract

/-! ## The checked prefix (gap 17 grows to ≥ 62 within 80 abstract steps) -/

def c0 : IPT.Cfg := ⟨[], fun _ => 0⟩

def p80 : List Bool :=
  [true, false, true, true, true, false, true, true, true, true, false, true, true, false, true,
    false, false, true]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem pre_map : (IPT.chk2 leafB mainT F0 80 c0).map (fun x => (x.1.p, x.2)) = some (p80, 23) := by
  decide +kernel

theorem pre_chk : ∃ c', IPT.chk2 leafB mainT F0 80 c0 = some (c', 23) ∧ c'.p = p80 := by
  have h := pre_map
  rcases hc : IPT.chk2 leafB mainT F0 80 c0 with _ | ⟨c', N⟩
  · rw [hc] at h; simp at h
  · rw [hc] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨c', by rw [h.2], h.1⟩

/-! ## Rounds on the machine -/

theorem stuck_qE (b : Bool) (r : St.Regs) : IPT.step mainT ⟨qE b, r⟩ = none := by
  simp [IPT.step, descend_qE]

/-- Round 0 abstractly on the machine: from the writer's tape (gap `F0`) to the exit leaf. -/
theorem abs_sim0 : ∃ k g', Reach (mach P) (.node P.root) (tpc [] 0 F0 (lay.map c0.r) lay.length) 1 k
    (.node P.root) (tpc (qE (bit 0)) 0 g' (lay.map (R 1)) lay.length) 1 ∧
    Fmin ≤ (qE (bit 0)).length + g' := by
  have hr : IPT.Reach mainT c0 ⟨qE (bit 0), R 1⟩ := abs_init.trans (abs_round 0)
  generalize bit 0 = b at hr ⊢
  obtain ⟨c', hpre, hp'⟩ := pre_chk
  have hr' := IPT.Reach_chk2 80 F0 c0 c' 23 hpre hr (stuck_qE _ _)
  obtain ⟨k0, g0', r0', h0', hv0⟩ := sim_chk2 (P := P) den lay_nodup
    (fun F q l h => leafB_sound h) 80 F0 c0 c' 23 hpre ⟨_, rfl⟩ F0 (by simp [c0])
  have hl : c'.p.length = 18 := by rw [hp']; rfl
  obtain ⟨k1, g1, r1, h1⟩ := sim_reach (P := P) den lay_nodup treeOK hr' hv0 (g := g0')
    (by simp only [Fmin, F0] at h0' ⊢; omega)
  exact ⟨_, g1, r0'.trans r1, by simp only [Fmin, F0] at h0' h1 ⊢; omega⟩

/-- Round `j` abstractly on the machine, from the loop start. -/
theorem abs_simj (j : ℕ) {G : ℕ} (hF : Fmin ≤ 1 + G) :
    ∃ k g', Reach (mach P) (.node P.root) (tpc [true] 0 G (lay.map (R j)) lay.length) 1 k
      (.node P.root) (tpc (qE (bit j)) 0 g' (lay.map (R (j + 1))) lay.length) 1 ∧
      Fmin ≤ (qE (bit j)).length + g' := by
  have hr := abs_round j
  generalize bit j = b at hr ⊢
  have hv : IPT.Valid mainT [true] :=
    ⟨.cons roundT IPS.endT, by simp only [mainT, IPT.sub, ite_true]⟩
  obtain ⟨k, g', r, h⟩ := sim_reach (P := P) den lay_nodup treeOK hr hv (g := G)
    (by rw [List.length_singleton]; exact hF)
  refine ⟨_, _, r, ?_⟩
  rw [List.length_singleton] at h
  exact le_trans hF h

/-- A round boundary: about to restart the loop with `CONT 1`, register file `vs`. -/
def Bdry (vs : List ℕ) (T : ℤ → Bool) (h : ℤ) : Prop :=
  ∃ pc g, T = tapeL (true :: (pc ++ (List.replicate g false ++ fileH vs lay.length))) ∧
    h = pc.length ∧ RunLe 3 pc ∧ 1 ≤ pc.count true ∧ IPT.cont 1 pc = [true] ∧
    Fmin ≤ pc.length + g

/-- The end of a round: from the exit leaf, leave the body and land on a boundary. -/
theorem finish {qs : Q} {T : ℤ → Bool} {h : ℤ} {n : ℕ} {b : Bool} {g' : ℕ} {vs' : List ℕ}
    (r : Reach (mach P) qs T h n (.node P.root) (tpc (qE b) 0 g' vs' lay.length) 1)
    (hF : Fmin ≤ (qE b).length + g') :
    ∃ k T' h', (mach P).Runs qs T h k b T' h' ∧ Bdry vs' T' h' := by
  set qe := qE b with hqe
  obtain ⟨n3, r3⟩ := exit_run (P := P) den (descend_qE b)
    (List.replicate 0 true ++ (List.replicate g' false ++ fileH vs' lay.length))
  rw [← hqe, show tapeL (true :: (qe ++ (List.replicate 0 true ++ (List.replicate g' false ++
    fileH vs' lay.length)))) = tpc qe 0 g' vs' lay.length by simp [tpc]] at r3
  refine ⟨_, _, _, Reach.runs' r r3 rfl rfl, ?_⟩
  have hqe0 : qe = qe.dropLast ++ [true] := by rw [hqe]; cases b <;> rfl
  have hupd : Function.update (tpc qe 0 g' vs' lay.length) (qe.length : ℤ) false =
      tapeL (true :: (qe.dropLast ++ (List.replicate (g' + 1) false ++ fileH vs' lay.length))) := by
    have := tapeL_update_mid (true :: qe.dropLast)
      (List.replicate g' false ++ fileH vs' lay.length) true false
    have hl : ((true :: qe.dropLast).length : ℤ) = qe.length := by
      conv_rhs => rw [hqe0]
      simp
    have ht : tpc qe 0 g' vs' lay.length = tapeL (true :: qe.dropLast ++ true ::
        (List.replicate g' false ++ fileH vs' lay.length)) := by
      have e2 : tpc qe 0 g' vs' lay.length = tapeL (true :: (qe ++ (List.replicate g' false ++
          fileH vs' lay.length))) := by simp [tpc]
      rw [e2]
      conv_lhs => rw [hqe0]
      simp
    rw [ht, ← hl, this, List.replicate_succ]
    simp
  refine ⟨qe.dropLast, g' + 1, hupd, ?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [hqe0]
    simp
  · rw [hqe]; cases b <;> exact IPS.runLeB_sound (by decide)
  · rw [hqe]; cases b <;> decide
  · rw [hqe]; cases b <;> decide
  · have : qe.length = qe.dropLast.length + 1 := by conv_lhs => rw [hqe0]
                                                    simp
    omega

/-- Round 0 on the machine (entered from the writer at the root). -/
theorem tm_round0 : ∃ k T' h', (mach P).Runs (.node P.root) (tpc [] 0 F0 (lay.map c0.r) lay.length)
    1 k (bit 0) T' h' ∧ Bdry (lay.map (R 1)) T' h' := by
  obtain ⟨k, g', r, hF⟩ := abs_sim0
  exact finish r hF

/-- Round `j ≥ 1` on the machine (from `CONT 1` at a boundary). -/
theorem tm_round (j : ℕ) {T : ℤ → Bool} {h : ℤ} (hb : Bdry (lay.map (R j)) T h) :
    ∃ k T' h', (mach P).Runs (.CONT 1) T h k (bit j) T' h' ∧ Bdry (lay.map (R (j + 1))) T' h' := by
  obtain ⟨pc, g, rfl, rfl, hR, hc, hcont, hF⟩ := hb
  set vs := lay.map (R j)
  obtain ⟨n1, z, r1, hz⟩ := restart (P := P) (List.replicate g false ++ fileH vs lay.length) hR hc
    (fun h => by simp [P] at h)
  rw [hcont] at r1 hz
  have e1 : tapeL (true :: ([true] ++ (List.replicate z false ++ (List.replicate g false ++
      fileH vs lay.length)))) = tpc [true] 0 (z + g) vs lay.length := by
    simp [tpc, rep_merge]
  rw [e1] at r1
  obtain ⟨n2, g', r2, hF'⟩ := abs_simj j (G := z + g) (by simp at hz; omega)
  exact finish (r1.trans r2) hF'

end V2M
end BBB
