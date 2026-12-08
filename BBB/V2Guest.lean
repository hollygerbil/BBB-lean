import BBB.V2Sem

/-!
# V2: halting times of the guests and what a run computes

Designed by Claude (Anthropic) under Alon Yuval's direction.

The guest with code `m` is the numeric machine `mu m` started at `g0 m x`. It has halted after
`i` microsteps iff `P = 0` then (`Inv`). We show that `runN m t x` records exactly the halting
microstep: `x` becomes `max x i` and the spin counter `cnt` becomes `t - i`.
-/

namespace BBB
namespace V2

def g0 (m x : ℕ) : GS := ⟨m, 0, 1, 1, 0, x⟩

/-- The guest state after `i` microsteps (running maximum `x = 0`). -/
def gst (m i : ℕ) : GS := (mu m)^[i] (g0 m 0)

/-- Halted within `i` microsteps. -/
def HaltsBy (m i : ℕ) : Prop := (gst m i).P = 0

/-- The non-`x` part of `mu` does not depend on `x`. -/
theorem mu_x (m : ℕ) (g : GS) (y : ℕ) :
    mu m { g with x := y } = { mu m g with x := if g.A % 2 = 1 ∧ g.P = 1 then max y (g.cnt + 1)
      else y } := by
  unfold mu
  by_cases ha : g.A % 2 = 0
  · have : ¬ (g.A % 2 = 1) := by omega
    by_cases hb : g.b = 0 <;> simp [ha, hb, this]
  · have ha1 : g.A % 2 = 1 := by omega
    by_cases h1 : g.P = 1 <;> simp [ha, ha1, h1]

theorem halted_stays (m : ℕ) {g : GS} (hP : g.P = 0) (hA : g.A = 0) (hb : g.b = 0) :
    mu m g = { g with cnt := g.cnt + 1 } := by
  unfold mu; simp [hA, hb, hP]

theorem gst_succ (m i : ℕ) : gst m (i + 1) = mu m (gst m i) := by
  unfold gst; rw [Function.iterate_succ_apply']

theorem inv_gst (m i : ℕ) : Inv (gst m i) := by
  induction i with
  | zero => exact ⟨by simp [gst, g0], .inl ⟨0, rfl⟩⟩
  | succ i ih => rw [gst_succ]; exact inv_mu m ih

theorem not_haltsBy_zero (m : ℕ) : ¬ HaltsBy m 0 := by simp [HaltsBy, gst, g0]

theorem haltsBy_succ {m i : ℕ} (h : HaltsBy m i) : HaltsBy m (i + 1) := by
  obtain ⟨_, hP⟩ := inv_gst m i
  have hA : (gst m i).A = 0 ∧ (gst m i).b = 0 := by
    rcases hP with ⟨k, hk⟩ | ⟨_, hA, hb⟩
    · exact absurd (h ▸ hk) (by positivity)
    · exact ⟨hA, hb⟩
  unfold HaltsBy at *
  rw [gst_succ, halted_stays m h hA.1 hA.2]
  exact h

theorem haltsBy_mono {m i j : ℕ} (h : HaltsBy m i) (hij : i ≤ j) : HaltsBy m j := by
  induction hij with
  | refl => exact h
  | step _ ih => exact haltsBy_succ ih

/-- Not yet halted: the counter equals the number of microsteps. -/
theorem cnt_of_not_halted {m i : ℕ} (h : ¬ HaltsBy m i) : (gst m i).cnt = i := by
  induction i with
  | zero => simp [gst, g0]
  | succ i ih =>
    have hi : ¬ HaltsBy m i := fun h' => h (haltsBy_succ h')
    have := ih hi
    rw [gst_succ]
    unfold HaltsBy at h
    rw [gst_succ] at h
    unfold mu at h ⊢
    by_cases ha : (gst m i).A % 2 = 0
    · by_cases hb : (gst m i).b = 0 <;> simp [ha, hb, this]
    · by_cases h1 : (gst m i).P = 1
      · simp [ha, h1] at h
      · simp [ha, h1, this]

/-- The halting step: `i + 1` is the first halted index iff at `i` an end mark meets `P = 1`. -/
theorem halts_succ_iff {m i : ℕ} (h : ¬ HaltsBy m i) :
    HaltsBy m (i + 1) ↔ (gst m i).A % 2 = 1 ∧ (gst m i).P = 1 := by
  obtain ⟨_, hP⟩ := inv_gst m i
  have hk : ∃ k, (gst m i).P = 2 ^ k := by
    rcases hP with hk | ⟨h0, _, _⟩
    · exact hk
    · exact absurd h0 h
  obtain ⟨k, hk⟩ := hk
  unfold HaltsBy
  rw [gst_succ]
  unfold mu
  by_cases ha : (gst m i).A % 2 = 0
  · have : ¬ ((gst m i).A % 2 = 1) := by omega
    by_cases hb : (gst m i).b = 0 <;> simp [ha, hb, this, hk]
  · have ha1 : (gst m i).A % 2 = 1 := by omega
    by_cases h1 : (gst m i).P = 1
    · simp [ha, ha1, h1]
    · simp only [ha, ha1, h1, ite_false, true_and, iff_false]
      rcases k with _ | k
      · simp at hk; exact absurd hk h1
      · rw [hk, pow_succ]; simp

/-- The running maximum along the run. -/
def Xf (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => if (gst m t).A % 2 = 1 ∧ (gst m t).P = 1 then max (Xf m t x) ((gst m t).cnt + 1)
      else Xf m t x

theorem runN_eq (m t x : ℕ) : runN m t x = { gst m t with x := Xf m t x } := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold runN at ih ⊢
    rw [Function.iterate_succ_apply', ih, mu_x, ← gst_succ]
    rfl

/-- First halted index. -/
def HaltAt (m i : ℕ) : Prop := 1 ≤ i ∧ ¬ HaltsBy m (i - 1) ∧ HaltsBy m i

theorem run_spec (m : ℕ) : ∀ t x,
    (¬ HaltsBy m t ∧ Xf m t x = x ∧ (gst m t).cnt = t) ∨
    (∃ i ≤ t, HaltAt m i ∧ Xf m t x = max x i ∧ (gst m t).cnt = t - i)
  | 0, x => .inl ⟨not_haltsBy_zero m, rfl, by simp [gst, g0]⟩
  | t + 1, x => by
    rcases run_spec m t x with ⟨hn, hX, hc⟩ | ⟨i, hi, hH, hX, hc⟩
    · by_cases hs : HaltsBy m (t + 1)
      · have hcond := (halts_succ_iff hn).mp hs
        refine .inr ⟨t + 1, le_rfl, ⟨by omega, by simpa using hn, hs⟩, ?_, ?_⟩
        · simp only [Xf, hcond, and_self, ite_true, hX, hc]
        · rw [gst_succ]; unfold mu
          simp only [show ¬ (gst m t).A % 2 = 0 by omega, hcond.2, ite_false, ite_true]; simp
      · have hcond : ¬ ((gst m t).A % 2 = 1 ∧ (gst m t).P = 1) := fun h => hs ((halts_succ_iff hn).mpr h)
        exact .inl ⟨hs, by simp only [Xf, hcond, ite_false, hX], cnt_of_not_halted hs⟩
    · have hHt : HaltsBy m t := haltsBy_mono hH.2.2 hi
      have hP : (gst m t).P = 0 := hHt
      refine .inr ⟨i, by omega, hH, ?_, ?_⟩
      · simp only [Xf, hP, zero_ne_one, and_false, ite_false, hX]
      · obtain ⟨_, hI⟩ := inv_gst m t
        have hAb : (gst m t).A = 0 ∧ (gst m t).b = 0 := by
          rcases hI with ⟨k, hk⟩ | ⟨_, hA, hb⟩
          · exact absurd (hP ▸ hk) (by positivity)
          · exact ⟨hA, hb⟩
        rw [gst_succ, halted_stays m hP hAb.1 hAb.2]
        show (gst m t).cnt + 1 = t + 1 - i
        rw [hc]; exact (Nat.succ_sub (by omega)).symm

/-- Halting value within `t` microsteps: the halting microstep if `≤ t`, else 0. -/
def hv (n t : ℕ) : ℕ := Xf n t 0

theorem Xf_max (n t a : ℕ) : Xf n t a = max a (hv n t) := by
  unfold hv
  rcases run_spec n t a with ⟨_, h1, _⟩ | ⟨i, _, hH, h1, _⟩
  · rcases run_spec n t 0 with ⟨_, h2, _⟩ | ⟨j, _, hH', _, _⟩
    · rw [h1, h2]; simp
    · exact absurd (haltsBy_mono hH'.2.2 (by omega)) (by assumption)
  · rcases run_spec n t 0 with ⟨hn, _, _⟩ | ⟨j, _, hH', h2, _⟩
    · exact absurd (haltsBy_mono hH.2.2 (by omega)) hn
    · rw [h1, h2]
      have hij : i = j := by
        obtain ⟨hi1, hni, hi⟩ := hH
        obtain ⟨hj1, hnj, hj⟩ := hH'
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact hnj (haltsBy_mono hi (by omega))
        · exact hni (haltsBy_mono hj (by omega))
      subst hij; simp

/-- The flag of one code: the spin counter is 0 iff `t = 0` or it halted exactly at `t`. -/
theorem cnt_zero_iff (n t : ℕ) : (gst n t).cnt = 0 ↔ t = 0 ∨ HaltAt n t := by
  rcases run_spec n t 0 with ⟨hn, _, hc⟩ | ⟨i, hi, hH, _, hc⟩
  · rw [hc]; constructor
    · intro h; exact .inl h
    · rintro (h | h)
      · exact h
      · exact absurd h.2.2 hn
  · rw [hc]; constructor
    · intro h
      have : i = t := by omega
      subst this; exact .inr hH
    · rintro (h | h)
      · omega
      · obtain ⟨_, hnt, _⟩ := h
        obtain ⟨_, _, hi'⟩ := hH
        by_contra hlt
        exact hnt (haltsBy_mono hi' (by omega))

end V2
end BBB
