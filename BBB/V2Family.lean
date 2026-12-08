import BBB.V2Chain

/-!
# V2: the quadratic family and the growth of Γ

Designed by Claude (Anthropic) under Alon Yuval's direction.
The code `4 ^ j` (stream `0^(2j) 1`: `j` symbols `0 0`, then an end mark) halts at microstep
`(j + 1) ^ 2`. Hence `Γ y ≥ 4 ^ (y - 1) ≥ y`.
-/

namespace BBB
namespace V2

/-- `i` symbol microsteps from `A = 4^i` (only zero symbols): `A := 1`, `P` doubles `i` times if
`b = 1`. -/
theorem sym_run (m : ℕ) : ∀ i (D P b c x : ℕ), D = 0 →
    (mu m)^[i] ⟨4 ^ i, D, P, b, c, x⟩ = ⟨1, D, if b = 0 then P else P * 2 ^ i, b, c + i, x⟩
  | 0, D, P, b, c, x, _ => by by_cases hb : b = 0 <;> simp [hb]
  | i + 1, D, P, b, c, x, hD => by
    rw [Function.iterate_succ_apply]
    have hA : (4 : ℕ) ^ (i + 1) % 2 = 0 := by rw [pow_succ]; omega
    have hA2 : (4 : ℕ) ^ (i + 1) / 2 / 2 = 4 ^ i := by rw [pow_succ]; omega
    have hA3 : (4 : ℕ) ^ (i + 1) / 2 % 2 = 0 := by rw [pow_succ]; omega
    by_cases hb : b = 0
    · have e : mu m ⟨4 ^ (i + 1), D, P, b, c, x⟩ = ⟨4 ^ i, D, P, b, c + 1, x⟩ := by
        unfold mu; simp only [hA, ite_true, hb, hA2]
      rw [e, sym_run m i D P b (c + 1) x hD]
      simp [hb]; omega
    · have e : mu m ⟨4 ^ (i + 1), D, P, b, c, x⟩ = ⟨4 ^ i, D, 2 * P, b, c + 1, x⟩ := by
        unfold mu; simp only [hA, ite_true, hb, ite_false, hA2, hA3, zero_mul, add_zero]
      rw [e, sym_run m i D (2 * P) b (c + 1) x hD]
      simp only [hb, ite_false]
      refine GS.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ |>.mpr ⟨rfl, rfl, by rw [pow_succ]; ring, rfl,
        by omega, rfl⟩

theorem end_step (m P b c x : ℕ) :
    mu m ⟨1, 0, P, b, c, x⟩ = if P = 1 then ⟨0, 0, 0, 0, 0, max x (c + 1)⟩
      else ⟨m, 0, P / 2, 0, c + 1, x⟩ := by
  unfold mu; by_cases h : P = 1 <;> simp [h]

theorem gst_add (m a b : ℕ) : gst m (a + b) = (mu m)^[b] (gst m a) := by
  unfold gst; rw [add_comm, Function.iterate_add_apply]

/-- One cycle (`b = 0`): `j` zero symbols, then an end mark. -/
theorem cycle (j e c : ℕ) :
    (mu (4 ^ j))^[j + 1] ⟨4 ^ j, 0, 2 ^ e, 0, c, 0⟩ =
      if e = 0 then ⟨0, 0, 0, 0, 0, c + j + 1⟩ else ⟨4 ^ j, 0, 2 ^ (e - 1), 0, c + j + 1, 0⟩ := by
  rw [Function.iterate_succ_apply', sym_run _ j 0 _ 0 c 0 rfl]
  simp only [ite_true]
  rw [end_step]
  rcases e with _ | e
  · simp
  · have : (2 : ℕ) ^ (e + 1) ≠ 1 := by
      have := Nat.one_lt_two_pow (n := e + 1) (by omega); omega
    simp only [this, ite_false, Nat.add_sub_cancel, add_eq_zero, one_ne_zero, and_false]
    congr 1
    rw [pow_succ]; simp

theorem fam_states {j : ℕ} (hj : 1 ≤ j) : ∀ k, k ≤ j - 1 →
    gst (4 ^ j) ((k + 1) * (j + 1)) = ⟨4 ^ j, 0, 2 ^ (j - 1 - k), 0, (k + 1) * (j + 1), 0⟩
  | 0, _ => by
    simp only [zero_add, one_mul, gst, g0]
    rw [Function.iterate_succ_apply', sym_run _ j 0 1 1 0 0 rfl]
    simp only [one_ne_zero, ite_false, one_mul, zero_add]
    rw [end_step]
    have : (2 : ℕ) ^ j ≠ 1 := by have := Nat.one_lt_two_pow (n := j) (by omega); omega
    simp only [this, ite_false, Nat.sub_zero]
    congr 1
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ]; simp
  | k + 1, hk => by
    rw [show (k + 1 + 1) * (j + 1) = (k + 1) * (j + 1) + (j + 1) by ring, gst_add,
      fam_states hj k (by omega), cycle]
    have he : j - 1 - k ≠ 0 := by omega
    simp only [he, ite_false]
    have e1 : j - 1 - k - 1 = j - 1 - (k + 1) := by omega
    have e2 : (k + 1) * (j + 1) + j + 1 = (k + 1 + 1) * (j + 1) := by ring
    rw [e1, e2, show (k + 1) * (j + 1) + (j + 1) = (k + 1 + 1) * (j + 1) by ring]

/-- **The quadratic family.** The code `4 ^ j` halts first at microstep `(j + 1) ^ 2`. -/
theorem haltAt_family (j : ℕ) : HaltAt (4 ^ j) ((j + 1) ^ 2) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨by norm_num, by simpa using not_haltsBy_zero 1, ?_⟩
    simp only [HaltsBy, pow_zero, zero_add, one_pow]
    rw [show (1 : ℕ) = 0 + 1 from rfl, gst_succ]
    simp only [gst, g0, Function.iterate_zero, id]
    unfold mu; simp
  · have hS := fam_states hj (j - 1) le_rfl
    rw [show j - 1 + 1 = j by omega, show j - 1 - (j - 1) = 0 by omega] at hS
    refine ⟨Nat.one_le_pow _ _ (by omega), ?_, ?_⟩
    · -- not halted one step before: `j` symbols after `P = 1`
      rw [show (j + 1) ^ 2 - 1 = j * (j + 1) + j by
        rw [sq, show (j + 1) * (j + 1) = j * (j + 1) + j + 1 by ring]; omega]
      simp only [HaltsBy]
      rw [gst_add, hS, sym_run _ j 0 _ 0 _ 0 rfl]
      simp
    · simp only [HaltsBy]
      rw [show (j + 1) ^ 2 = j * (j + 1) + (j + 1) by ring, gst_add, hS, cycle]
      simp

theorem ht_family (j : ℕ) : ht (4 ^ j) = (j + 1) ^ 2 := ht_of_haltAt (haltAt_family j)

/-- `Γ y ≥ 4 ^ (y - 1)`. -/
theorem Γ_ge (y : ℕ) (hy : 1 ≤ y) : 4 ^ (y - 1) ≤ Γ y := by
  set j := 2 ^ (y - 1) - 1 with hjdef
  have hpos : 1 ≤ 2 ^ (y - 1) := Nat.one_le_two_pow
  have hlt : 4 ^ j < 2 ^ 2 ^ y := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    apply Nat.pow_lt_pow_right (by norm_num)
    have : 2 ^ y = 2 * 2 ^ (y - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have := Finset.le_sup (f := ht) (Finset.mem_range.mpr hlt)
  rw [ht_family] at this
  calc 4 ^ (y - 1) = (2 ^ (y - 1)) ^ 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    _ = (j + 1) ^ 2 := by rw [hjdef]; congr 1; omega
    _ ≤ Γ y := this

/-- **Growth**, the hypothesis of `round_late`. -/
theorem growth : ∀ y, 3 ≤ y → y ≤ Γ y := by
  intro y hy
  refine le_trans ?_ (Γ_ge y (by omega))
  calc y ≤ 2 ^ (y - 1) := by
        have := Nat.lt_two_pow_self (n := y - 1); omega
    _ ≤ 4 ^ (y - 1) := Nat.pow_le_pow_left (by norm_num) _

end V2
end BBB
