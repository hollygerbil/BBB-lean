import BBB.Small3
import BBB.BLS
import BBB.BProg5

/-!
# The specialised beeper compiled directly from `St`: final theorem

Same program as `Small2`/`Small3`, but compiled by `BL.compileS` (no counter-program
detour): `ifz` is one test, `rep` a loop on the fused test-and-decrement fragment.
Registers: the 25 user registers and the temporary `25`; layout sorted by usage.
-/

namespace BBB
namespace BP6

open St Function BL Frag

local notation "rN" => (0 : ℕ)
local notation "rf" => (3 : ℕ)

def lay : List ℕ :=
  [25, 9, 17, 23, 18, 4, 10, 0, 14, 21, 22, 8, 12, 13, 15, 1, 2, 3, 5, 7, 6, 11, 19, 20, 16, 24]

theorem lay_nodup : lay.Nodup := by decide
theorem lay_all : ∀ i < 26, i ∈ lay := by decide

abbrev SR : ℕ := BP2.SR

/-- Round body: the compiled round, then test and decrement the flag `f`. -/
def body : Frag (SS lay SR BP5.ROUND ⊕ (TestS (lay.idxOf rf) ⊕ (DecS (lay.idxOf rf) ⊕
    DecS (lay.idxOf rf)))) Bool :=
  Frag.wire (compileS lay SR BP5.ROUND)
    (Frag.wire (testB (lay.idxOf rf))
      (Frag.wire ((decB (lay.idxOf rf)).mapExit fun _ => false)
        ((decB (lay.idxOf rf)).mapExit fun _ => true) .inr)
      fun b => if b then .inl (.inr (decB _).start) else .inl (.inl (decB _).start))
    fun _ => .inl (.inl (testB _).start)

/-- **The constant** for `K = a * b ^ e`. -/
def cB6 (a b e : ℕ) : ℕ :=
  (2 * lay.length + 3 + sizeS lay SR (BP2.INIT a b e)) +
    ((sizeS lay SR BP5.ROUND + ((lay.idxOf rf + 8) + ((lay.idxOf rf + 12) + (lay.idxOf rf + 12))))
      + 2)

theorem ok_ROUND5 : BP5.ROUND.Ok SR := Ok_of_okB (by decide)

theorem sem_ROUND5 (N t p : ℕ) :
    sem BP5.ROUND (BP2.canon N t p) =
      update (BP2.canon N (t + 1) (Gh.V t N)) rf (if Gh.V t N = p then 0 else 1) :=
  BP5.sem_ROUND N t p

theorem sum_r0 (n : ℕ) : (lay.map (update (fun _ => 0) rN n)).sum = n := by
  have h0 : rN ∈ lay := lay_all 0 (by omega)
  rw [lay_split lay_nodup h0 (fun _ => 0) n]
  simp

theorem hlay : ∀ i < SR + 1, i ∈ lay := fun i hi => lay_all i (by simp [SR, BP2.SR] at hi; omega)

theorem G_lt_BBB (a b e : ℕ) (hK : cB6 a b e ≤ a * b ^ e) (hpos : 0 < a * b ^ e) :
    ∀ M ≥ a * b ^ e, G M < BBB M := by
  classical
  intro M hM
  set n := M - a * b ^ e
  have hN : n + a * b ^ e = M := by omega
  obtain ⟨hfin, j1, hb1, hle⟩ := Gh.beeps (N := M) (by omega)
  set r0 : ℕ → ℕ := update (fun _ => 0) rN n
  set L0 := encL (lay.map r0)
  have hL0 : 0 < L0.length := by simp [L0, BP3.encL_length, lay]
  have hne : lay.map r0 ≠ [] := by simp [lay]
  -- writer, then the init program
  set W := Frag.wire (writeL L0 hL0) (compileS lay SR (BP2.INIT a b e))
    fun _ => .inl (compileS lay SR (BP2.INIT a b e)).start
  obtain ⟨Kw, hw⟩ := writeL_runs (lay.map r0) hne hL0
  obtain ⟨Ki, hi⟩ := compileS_correct lay_nodup hlay (BP2.INIT a b e) r0 (BP2.ok_INIT a b e)
    (by simp [r0, update_apply, SR, BP2.SR])
  rw [BP2.sem_INIT, hN] at hi
  have hW : W.Runs W.start (fun _ => false) 0 (Kw + Ki) () (BL.encT lay (BP2.canon M 0 0)) 0 :=
    Frag.Runs.wire_through _ _ _ hw rfl hi
  -- rounds
  have hf : rf ∈ lay := lay_all 3 (by omega)
  have hround : ∀ j, ∃ K, body.Runs body.start
      (BL.encT lay (BP2.canon M j (BP2.pv M j))) 0 K (Gh.bit M j)
      (BL.encT lay (BP2.canon M (j + 1) (BP2.pv M (j + 1)))) 0 := by
    intro j
    obtain ⟨K1, h1⟩ := compileS_correct lay_nodup hlay BP5.ROUND (BP2.canon M j (BP2.pv M j))
      ok_ROUND5 (by simp [BP2.canon, update_apply, SR, BP2.SR])
    rw [sem_ROUND5] at h1
    set r' := update (BP2.canon M (j + 1) (Gh.V j M)) rf (if Gh.V j M = BP2.pv M j then 0 else 1)
    obtain ⟨K2, h2⟩ := test_reg lay_nodup hf r'
    obtain ⟨K3, h3⟩ := dec_reg lay_nodup hf r'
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
  have key := lt_BBB_of_body W body
    (fun j => (BL.encT lay (BP2.canon M j (BP2.pv M j)), 0)) k (Gh.bit M) (Kw + Ki)
    hW hk hfin hb1 (N := M) ?_
  · omega
  · simp only [Fintype.card_sum, Fintype.card_fin, card_SS]
    have hlen : L0.length = n + 2 * lay.length := by
      simp only [L0, BP3.encL_length, List.length_map]
      rw [show r0 = update (fun _ => 0) rN n from rfl, sum_r0]
    rw [hlen]
    have := hK
    simp only [cB6, Fintype.card_fin, Fintype.card_sum] at this ⊢
    omega

/-- The overhead for `K = 9 * 2 ^ 9 = 4608`, checked by the kernel. -/
theorem cB6_value : cB6 9 2 9 = 4546 := by decide +kernel

end BP6

/-- **`BBB N > BB^[BB N] N` for every `N ≥ 4608`** (our convention). -/
theorem BBB_gt_iterBB_4608 : ∀ N ≥ 4608, BB^[BB N] N < BBB N := fun N hN =>
  BP6.G_lt_BBB 9 2 9 (by rw [BP6.cB6_value]; norm_num) (by norm_num) N (by norm_num; omega)

/-- The same in the literature convention (one-based last-beep score). -/
theorem BBBlit_gt_iterBB_4608 : ∀ N ≥ 4608, BB^[BB N] N < BBBlit N := fun N hN =>
  lt_of_lt_of_le (BBB_gt_iterBB_4608 N hN) (BBB_le_BBBlit N)

end BBB
