import BBB.V2TM

/-!
# V2, embedding layer 3: the TM run as a 2-tag' run

Designed by Claude (Anthropic) under Alon Yuval's direction.
A TM configuration corresponds to `(q, h, L, R)`: family `q` (0 = halted, else state `q - 1`),
head bit `h`, and the cells right/left of the head as the bits of `R`/`L` (nearest = bit 0).
-/

namespace BBB
namespace V2

open Function

/-- The halting family empties the word. -/
theorem halt_empty {k : ℕ} (M : TM k) (h : Bool) (L R : ℕ) :
    TrunF (prod M) (Wc (0 : Fin (k + 1)) h L R) (1 + L + 1 + R) = some [] := by
  unfold Wc
  have := TrunF_pairs (prod M) ([(.conf (0 : Fin (k + 1)) h .H, .conf 0 h .H)] ++
    List.replicate L (.conf 0 h .a, .conf 0 h .a) ++ [(.conf 0 h .M, .conf 0 h .M)] ++
    List.replicate R (.conf 0 h .b, .conf 0 h .b)) []
  simp only [List.append_nil, List.length_append, List.length_singleton, List.length_replicate]
    at this
  rw [this]
  simp [prod, List.map_replicate]

section rel
variable {k : ℕ}

/-- The family of a state: `none ↦ 0`, `some s ↦ s + 1`. -/
def qOf : Option (Fin k) → Fin (k + 1)
  | none => 0
  | some s => ⟨s.val + 1, by omega⟩

theorem qOf_val_ne (s : Fin k) : (qOf (some s)).val ≠ 0 := by simp [qOf]

theorem act_qOf (M : TM k) (s : Fin k) (h : Bool) :
    act M (qOf (some s)) h = ((M s h).1, (M s h).2.1, qOf (M s h).2.2) := by
  unfold act
  simp only [qOf, Nat.add_sub_cancel, Fin.eta, Nat.succ_pos, dite_true, Nat.zero_lt_succ]
  cases (M s h).2.2 <;> rfl

/-- Configuration `c` has head bit `h` and right/left contents `R`/`L` (nearest = bit 0). -/
def Rel (c : Cfg k) (h : Bool) (L R : ℕ) : Prop :=
  c.tape c.head = h ∧ (∀ i : ℕ, c.tape (c.head + ((i : ℤ) + 1)) = R.testBit i) ∧
  (∀ i : ℕ, c.tape (c.head - ((i : ℤ) + 1)) = L.testBit i)

theorem rel_init : Rel (Cfg.init k) false 0 0 := by
  refine ⟨rfl, fun i => ?_, fun i => ?_⟩ <;> simp [Cfg.init]

theorem testBit_dbl (L : ℕ) (w : Bool) (i : ℕ) :
    (2 * L + bnat w).testBit (i + 1) = L.testBit i := by
  rw [← Nat.testBit_div_two]; congr 1; cases w <;> simp [bnat] <;> omega

theorem testBit_dbl0 (L : ℕ) (w : Bool) : (2 * L + bnat w).testBit 0 = w := by
  rw [Nat.testBit_zero]; cases w <;> simp [bnat] <;> omega

/-- **One TM step** as a 2-tag' run of positive length. -/
theorem tm_step (M : TM k) {c : Cfg k} {s : Fin k} (hs : c.state = some s) {h : Bool} {L R : ℕ}
    (hc : Rel c h L R) : ∃ N, 1 ≤ N ∧ ∃ h' L' R',
      TrunF (prod M) (Wc (qOf c.state) h L R) N = some (Wc (qOf (M.step c).state) h' L' R') ∧
      Rel (M.step c) h' L' R' := by
  obtain ⟨h0, hR, hL⟩ := hc
  have hst : M.step c = ⟨(M s h).2.2, Function.update c.tape c.head (M s h).1,
      if (M s h).2.1 then c.head + 1 else c.head - 1⟩ := by
    unfold TM.step; rw [hs]; simp only [h0]
  rw [hs, hst]
  have hq := qOf_val_ne s
  cases hm : (M s h).2.1
  · -- left move
    have hl : (act M (qOf (some s)) h).2.1 = false := by rw [act_qOf, hm]
    obtain ⟨N, hN, hrun⟩ := step_L M hq hl L R
    refine ⟨N, hN, decide (L % 2 = 1), L / 2, 2 * R + bnat (M s h).1, ?_, ?_⟩
    · rw [hrun, act_qOf]
    · refine ⟨?_, fun i => ?_, fun i => ?_⟩
      · simp only [Bool.false_eq_true, ite_false]
        rw [Function.update_of_ne (by omega), show c.head - 1 = c.head - ((0 : ℕ) + 1) by simp,
          hL, Nat.testBit_zero]
      · simp only [Bool.false_eq_true, ite_false, act_qOf]
        rcases i with _ | i
        · rw [show c.head - 1 + (((0 : ℕ) : ℤ) + 1) = c.head by simp, Function.update_self,
            testBit_dbl0]
        · rw [Function.update_of_ne (by push_cast; omega),
            show c.head - 1 + (((i + 1 : ℕ) : ℤ) + 1) = c.head + ((i : ℤ) + 1) by push_cast; ring,
            hR, testBit_dbl]
      · simp only [Bool.false_eq_true, ite_false]
        rw [Function.update_of_ne (by omega),
          show c.head - 1 - ((i : ℤ) + 1) = c.head - (((i + 1 : ℕ) : ℤ) + 1) by push_cast; ring,
          hL, Nat.testBit_div_two]
  · -- right move
    have hr : (act M (qOf (some s)) h).2.1 = true := by rw [act_qOf, hm]
    obtain ⟨N, hN, hrun⟩ := step_R M hq hr L R
    refine ⟨N, hN, decide (R % 2 = 1), 2 * L + bnat (M s h).1, R / 2, ?_, ?_⟩
    · rw [hrun, act_qOf]
    · refine ⟨?_, fun i => ?_, fun i => ?_⟩
      · simp only [ite_true]
        rw [Function.update_of_ne (by omega), show c.head + 1 = c.head + (((0 : ℕ) : ℤ) + 1) by simp,
          hR, Nat.testBit_zero]
      · simp only [ite_true]
        rw [Function.update_of_ne (by omega),
          show c.head + 1 + ((i : ℤ) + 1) = c.head + (((i + 1 : ℕ) : ℤ) + 1) by push_cast; ring,
          hR, Nat.testBit_div_two]
      · simp only [ite_true, act_qOf]
        rcases i with _ | i
        · rw [show c.head + 1 - (((0 : ℕ) : ℤ) + 1) = c.head by simp, Function.update_self,
            testBit_dbl0]
        · rw [Function.update_of_ne (by push_cast; omega),
            show c.head + 1 - (((i + 1 : ℕ) : ℤ) + 1) = c.head - ((i : ℤ) + 1) by push_cast; ring,
            hL, testBit_dbl]

end rel

section run
open Classical
variable {k : ℕ} (M : TM k)

/-- The initial word of `M`. -/
def W0 : List (Sym k) := Wc (qOf (Cfg.init k).state) false 0 0

/-- Up to any time `t` before halting, the 2-tag' run tracks the TM in at least `t` steps. -/
theorem tm_run : ∀ t, (∀ t' < t, (M.cfgAt t').state ≠ none) → ∃ N, t ≤ N ∧ ∃ h L R,
    TrunF (prod M) (W0 (k := k)) N = some (Wc (qOf (M.cfgAt t).state) h L R) ∧
      Rel (M.cfgAt t) h L R
  | 0, _ => ⟨0, le_rfl, false, 0, 0, rfl, rel_init⟩
  | t + 1, hlt => by
    obtain ⟨N, hN, h, L, R, hrun, hrel⟩ := tm_run t (fun t' ht' => hlt t' (by omega))
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (hlt t (by omega))
    obtain ⟨N', hN', h', L', R', hrun', hrel'⟩ := tm_step M hs hrel
    have hc : M.cfgAt (t + 1) = M.step (M.cfgAt t) := Function.iterate_succ_apply' _ _ _
    refine ⟨N + N', by omega, h', L', R', ?_, ?_⟩
    · rw [TrunF_add, hrun, Option.bind_some, hrun', hc]
    · rw [hc]; exact hrel'

/-- **A halting TM empties its 2-tag' word, after at least its runtime many steps.** -/
theorem tm_tag (hM : M.Halts) : ∃ N, M.rt ≤ N ∧ TrunF (prod M) (W0 (k := k)) N = some [] := by
  have hrt : M.rt = Nat.find hM := by simp [TM.rt, hM]
  obtain ⟨N, hN, h, L, R, hrun, -⟩ := tm_run M M.rt (fun t' ht' => by
    rw [hrt] at ht'; exact Nat.find_min hM ht')
  have hh : (M.cfgAt M.rt).state = none := by rw [hrt]; exact Nat.find_spec hM
  rw [hh] at hrun
  refine ⟨N + (1 + L + 1 + R), by omega, ?_⟩
  rw [TrunF_add, hrun, Option.bind_some]
  exact halt_empty M h L R

end run

end V2
end BBB
