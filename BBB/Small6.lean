import BBB.Small5

/-!
# Pre-loaded initial registers

Same round program as `Small5`, but the writer itself writes the constants `a, b, e` into
the registers `Mc, B, tc` (one state per unit), so the init program is only
`Mc := a * b ^ e; N := N + Mc`. Before, `a, b, e` were produced by `inc` instructions
(about 15 states per unit).
-/

namespace BBB
namespace BP7

open St Function BL Frag

local notation "rN" => (0 : ℕ)
local notation "rf" => (3 : ℕ)
local notation "rB" => (9 : ℕ)
local notation "rMc" => (10 : ℕ)
local notation "rtc" => (17 : ℕ)

abbrev lay : List ℕ := BP6.lay
abbrev SR : ℕ := BP6.SR

/-- `N := N + Mc * B ^ tc`, then clear `B`. -/
def INIT : St := .seq BP5.POW (.seq (.mv rN rMc) (.clr rB))

/-- Initial registers written by the writer. -/
def r0 (n a b e : ℕ) : ℕ → ℕ :=
  update (update (update (update (fun _ => 0) rN n) rMc a) rB b) rtc e

theorem sem_INIT (n a b e : ℕ) : sem INIT (r0 n a b e) = BP2.canon (n + a * b ^ e) 0 0 := by
  simp only [INIT, sem_seq, sem_mv, sem_clr, r0]
  have h := BP5.sem_POW (update (update (fun _ => 0) rN n) rB b) (by simp) e a
  rw [show update (update (update (update (fun _ => 0) rN n) rMc a) rB b) rtc e =
    update (update (update (update (fun _ => 0) rN n) rB b) rtc e) rMc a by regs, h]
  simp only [BP2.canon]
  regs

theorem ok_INIT : INIT.Ok SR := Ok_of_okB (by decide)

theorem sum_r0 (n a b e : ℕ) : (lay.map (r0 n a b e)).sum = n + a + b + e := by
  simp [lay, BP6.lay, r0]
  omega

/-- **The constant** for `K = a * b ^ e`. -/
def cB7 (a b e : ℕ) : ℕ :=
  (2 * lay.length + 3 + (a + b + e) + sizeS lay SR INIT) +
    ((sizeS lay SR BP5.ROUND + ((lay.idxOf rf + 8) + ((lay.idxOf rf + 12) + (lay.idxOf rf + 12))))
      + 2)

theorem G_lt_BBB (a b e : ℕ) (hK : cB7 a b e ≤ a * b ^ e) (hpos : 0 < a * b ^ e) :
    ∀ M ≥ a * b ^ e, G M < BBB M := by
  classical
  intro M hM
  set n := M - a * b ^ e
  have hN : n + a * b ^ e = M := by omega
  obtain ⟨hfin, j1, hb1, hle⟩ := Gh.beeps (N := M) (by omega)
  set L0 := encL (lay.map (r0 n a b e))
  have hL0 : 0 < L0.length := by simp [L0, lay, BP6.lay]
  have hne : lay.map (r0 n a b e) ≠ [] := by simp [lay, BP6.lay]
  set W := Frag.wire (writeL L0 hL0) (compileS lay SR INIT)
    fun _ => .inl (compileS lay SR INIT).start
  obtain ⟨Kw, hw⟩ := writeL_runs (lay.map (r0 n a b e)) hne hL0
  obtain ⟨Ki, hi⟩ := compileS_correct BP6.lay_nodup BP6.hlay INIT (r0 n a b e) ok_INIT
    (by simp [r0, BP6.SR, BP2.SR])
  rw [sem_INIT, hN] at hi
  have hW : W.Runs W.start (fun _ => false) 0 (Kw + Ki) () (BL.encT lay (BP2.canon M 0 0)) 0 :=
    Frag.Runs.wire_through _ _ _ hw rfl hi
  have hf : rf ∈ lay := BP6.lay_all 3 (by omega)
  have hround : ∀ j, ∃ K, BP6.body.Runs BP6.body.start
      (BL.encT lay (BP2.canon M j (BP2.pv M j))) 0 K (Gh.bit M j)
      (BL.encT lay (BP2.canon M (j + 1) (BP2.pv M (j + 1)))) 0 := by
    intro j
    obtain ⟨K1, h1⟩ := compileS_correct BP6.lay_nodup BP6.hlay BP5.ROUND
      (BP2.canon M j (BP2.pv M j)) BP6.ok_ROUND5 (by simp [BP2.canon, BP6.SR, BP2.SR])
    rw [BP6.sem_ROUND5] at h1
    set r' := update (BP2.canon M (j + 1) (Gh.V j M)) rf (if Gh.V j M = BP2.pv M j then 0 else 1)
    obtain ⟨K2, h2⟩ := test_reg BP6.lay_nodup hf r'
    obtain ⟨K3, h3⟩ := dec_reg BP6.lay_nodup hf r'
    rw [BP3.round_next] at h3
    refine ⟨K1 + (K2 + K3), Frag.Runs.wire_through _ _ _ h1 rfl ?_⟩
    rw [← BP3.round_bit M j]
    cases hb : decide (0 < r' rf)
    · rw [hb] at h2
      exact Frag.Runs.wire_through _ _ _ h2 rfl
        (Frag.Runs.wire_out _ _ _ (h3.mapExit fun _ => false) rfl)
    · rw [hb] at h2
      exact Frag.Runs.wire_through _ _ _ h2 rfl
        (Frag.Runs.wire_right _ _ _ (h3.mapExit fun _ => true))
  choose k hk using hround
  have key := lt_BBB_of_body W BP6.body
    (fun j => (BL.encT lay (BP2.canon M j (BP2.pv M j)), 0)) k (Gh.bit M) (Kw + Ki)
    hW hk hfin hb1 (N := M) ?_
  · omega
  · simp only [Fintype.card_sum, Fintype.card_fin, card_SS]
    have hlen : L0.length = n + a + b + e + 2 * lay.length := by
      simp only [L0, BP3.encL_length, List.length_map, sum_r0]
    rw [hlen]
    have := hK
    simp only [cB7, lay, SR] at this ⊢
    omega

/-- The overhead for `K = 22 * 14 ^ 2 = 4312`, checked by the kernel. -/
theorem cB7_value : cB7 22 14 2 = 4294 := by decide +kernel

end BP7

/-- **`BBB N > BB^[BB N] N` for every `N ≥ 4312`** (our convention). -/
theorem BBB_gt_iterBB_4312 : ∀ N ≥ 4312, BB^[BB N] N < BBB N := fun N hN =>
  BP7.G_lt_BBB 22 14 2 (by rw [BP7.cB7_value]; norm_num) (by norm_num) N (by norm_num; omega)

/-- The same in the literature convention (one-based last-beep score). -/
theorem BBBlit_gt_iterBB_4312 : ∀ N ≥ 4312, BB^[BB N] N < BBBlit N := fun N hN =>
  lt_of_lt_of_le (BBB_gt_iterBB_4312 N hN) (BBB_le_BBBlit N)

end BBB
