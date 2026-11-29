import BBB.Small2
import BBB.BodyB

/-!
# The specialised beeper on the block layout: final theorem

Same program as `Small2` (`BP2.ROUND`, `BP2.INIT`), compiled to the block layout of
`BL.lean` instead of the column layout. The writer writes the initial blocks directly
(no `gather`), so the overhead is
`cB3 = 2·|lay| + 3 + size(init) + size(round) + size(flag test, 2 × flag dec) + 2`.
-/

namespace BBB
namespace BP3

open St NProg Function BL

local notation "rN" => (0 : ℕ)
local notation "rf" => (3 : ℕ)

/-- Layout order: registers sorted by how often the program uses them. -/
def lay : List ℕ :=
  [25, 27, 9, 23, 0, 4, 17, 26, 14, 18, 21, 22, 12, 8, 10, 13, 15, 7, 2, 5, 16, 1, 20, 6, 11, 19,
    24, 3]

theorem lay_nodup : lay.Nodup := by decide

theorem lay_all : ∀ i < 28, i ∈ lay := by decide

def PiN (a b e : ℕ) : NProg := comp BP2.SR 0 (BP2.INIT a b e)
def PN : NProg := comp BP2.SR 0 BP2.ROUND

theorem inLay_PN : InLay lay PN := inLay_of_bounded lay_all BP2.bnd_PN
theorem inLay_PiN (a b e : ℕ) : InLay lay (PiN a b e) :=
  inLay_of_bounded lay_all (comp_bounded _ 0 (BP2.ok_INIT a b e))

/-- **The constant** for `K = a * b ^ e`. -/
def cB3 (a b e : ℕ) : ℕ :=
  (2 * lay.length + 3 + size lay (PiN a b e)) +
    ((size lay PN + ((lay.idxOf rf + 8) + ((lay.idxOf rf + 12) + (lay.idxOf rf + 12)))) + 2)

theorem encL_length : ∀ vs : List ℕ, (encL vs).length = vs.sum + 2 * vs.length
  | [] => rfl
  | v :: vs => by simp [encL_length vs]; ring

theorem sum_r0 (n : ℕ) : (lay.map (update (fun _ => 0) rN n)).sum = n := by
  have h0 : rN ∈ lay := lay_all 0 (by omega)
  rw [lay_split lay_nodup h0 (fun _ => 0) n]
  simp

theorem round_next (M j : ℕ) :
    update (update (BP2.canon M (j + 1) (Gh.V j M)) rf
        (if Gh.V j M = BP2.pv M j then 0 else 1))
        rf ((update (BP2.canon M (j + 1) (Gh.V j M)) rf
          (if Gh.V j M = BP2.pv M j then 0 else 1)) rf - 1) =
        BP2.canon M (j + 1) (BP2.pv M (j + 1)) := by
  funext z
  simp only [update_apply, BP2.canon, BP2.pv]
  split_ifs <;> simp_all

theorem round_bit (M j : ℕ) :
    decide (0 < (update (BP2.canon M (j + 1) (Gh.V j M)) rf
        (if Gh.V j M = BP2.pv M j then 0 else 1)) rf) = Gh.bit M j := by
  simp only [update_self]
  rcases j with _ | j
  · simp only [BP2.pv, Gh.bit]; split_ifs <;> simp_all
  · simp only [BP2.pv, Gh.bit]; split_ifs <;> simp_all

theorem G_lt_BBB (a b e : ℕ) (hK : cB3 a b e ≤ a * b ^ e) (hpos : 0 < a * b ^ e) :
    ∀ M ≥ a * b ^ e, G M < BBB M := by
  classical
  intro M hM
  set n := M - a * b ^ e
  have hN : n + a * b ^ e = M := by omega
  obtain ⟨hfin, j1, hb1, hle⟩ := Gh.beeps (N := M) (by omega)
  set r0 : ℕ → ℕ := update (fun _ => 0) rN n
  set L0 := encL (lay.map r0)
  have hL0 : 0 < L0.length := by simp [L0, encL_length, lay]
  have hne : lay.map r0 ≠ [] := by simp [lay]
  -- writer, then the init program
  set W := Frag.wire (writeL L0 hL0) (compile lay (PiN a b e))
    fun _ => .inl (compile lay (PiN a b e)).start
  have hc := comp_eval (S := BP2.SR) (BP2.INIT a b e) 0 r0 (BP2.ok_INIT a b e)
    (by intro z hz; simp [r0, update_apply, BP2.SR] at hz ⊢; omega)
  rw [BP2.sem_INIT, hN] at hc
  obtain ⟨Kw, hw⟩ := writeL_runs (lay.map r0) hne hL0
  obtain ⟨Ki, hi⟩ := compile_correct lay_nodup hc (inLay_PiN a b e)
  have hW : W.Runs W.start (fun _ => false) 0 (Kw + Ki) () (BL.encT lay (BP2.canon M 0 0)) 0 :=
    Frag.Runs.wire_through _ _ _ hw rfl hi
  -- rounds
  have hf : rf ∈ lay := lay_all 3 (by omega)
  have hround : ∀ j, ∃ K, (clrBodyB lay PN rf).Runs (clrBodyB lay PN rf).start
      (BL.encT lay (BP2.canon M j (BP2.pv M j))) 0 K (Gh.bit M j)
      (BL.encT lay (BP2.canon M (j + 1) (BP2.pv M (j + 1)))) 0 := by
    intro j
    have hcj := comp_eval (S := BP2.SR) BP2.ROUND 0 (BP2.canon M j (BP2.pv M j)) BP2.ok_ROUND
      (BP2.clear_canon _ _ _)
    rw [BP2.sem_ROUND] at hcj
    obtain ⟨K, hK⟩ := clrBodyB_runs lay_nodup inLay_PN hf hcj
    rw [round_next, round_bit] at hK
    exact ⟨K, hK⟩
  choose k hk using hround
  have key := lt_BBB_of_body W (clrBodyB lay PN rf)
    (fun j => (BL.encT lay (BP2.canon M j (BP2.pv M j)), 0)) k (Gh.bit M) (Kw + Ki)
    hW hk hfin hb1 (N := M) ?_
  · omega
  · simp only [Fintype.card_sum, Fintype.card_fin, BL.card_St]
    have hlen : L0.length = n + 2 * lay.length := by
      simp only [L0, encL_length, List.length_map]
      rw [show r0 = update (fun _ => 0) rN n from rfl, sum_r0]
    rw [hlen]
    have := hK
    simp only [cB3, Fintype.card_fin, Fintype.card_sum] at this ⊢
    omega

/-- The overhead for `K = 5 * 12 ^ 3 = 8640`, checked by the kernel. -/
theorem cB3_value : cB3 5 12 3 = 8604 := by decide +kernel

end BP3

/-- **`BBB N > BB^[BB N] N` for every `N ≥ 8640`** (our convention). -/
theorem BBB_gt_iterBB_8640 : ∀ N ≥ 8640, BB^[BB N] N < BBB N := fun N hN =>
  BP3.G_lt_BBB 5 12 3 (by rw [BP3.cB3_value]; norm_num) (by norm_num) N (by norm_num; omega)

/-- The same in the literature convention (one-based last-beep score). -/
theorem BBBlit_gt_iterBB_8640 : ∀ N ≥ 8640, BB^[BB N] N < BBBlit N := fun N hN =>
  lt_of_lt_of_le (BBB_gt_iterBB_8640 N hN) (BBB_le_BBBlit N)

end BBB
