import BBB.BProg
import BBB.Bits
import BBB.Final
import BBB.Lit

/-!
# The specialised beeper: final theorem with a small constant

Init program: gather the writer's `n` ones into register 0, then `N := n + K` with
`K = a * b ^ e`. Round program: `ROUND` (one round of `Gh.V`). By `Gh.beeps` and
`lt_BBB_of_progs` (with state padding), `G M < BBB M` for every `M ≥ K` provided the
state count `cB a b e ≤ K`.
-/

namespace BBB
namespace BP

open Stmt NProg Function

local notation "rN" => (0 : ℕ)
local notation "rf" => (3 : ℕ)
local notation "rB" => (9 : ℕ)
local notation "rMc" => (10 : ℕ)
local notation "rtmp" => (26 : ℕ)
local notation "rd1" => (28 : ℕ)

/-- `k` increments of `x`. -/
def incN (x : ℕ) : ℕ → Stmt
  | 0 => SK
  | k + 1 => .seq (incN x k) (.inc x)

theorem sem_incN (x : ℕ) : ∀ (k : ℕ) (r : ℕ → ℕ), sem (incN x k) r = update r x (r x + k)
  | 0, r => by simp [incN, SK]
  | k + 1, r => by
    simp only [incN, sem_seq, sem_inc, sem_incN x k]
    simp only [update_self, update_idem]; congr 1

/-- `N := N + a * b ^ e`. -/
def INIT (a b e : ℕ) : Stmt :=
  .seq (incN rMc a) (.seq (incN rB b) (.seq (incN rd1 e) (.seq POW
    (.seq (.add rN rMc) (.seq (.clr rMc) (.clr rB))))))

theorem sem_INIT (a b e n : ℕ) :
    sem (INIT a b e) (update (fun _ => 0) rN n) = canon (n + a * b ^ e) 0 0 := by
  simp only [INIT, sem_seq, sem_incN, sem_add, sem_clr]
  have : update (update (update (update (fun _ => 0) rN n) rMc
      (update (fun _ => 0) rN n rMc + a)) rB
      (update (update (fun _ => 0) rN n) rMc (update (fun _ => 0) rN n rMc + a) rB + b)) rd1
      (update (update (update (fun _ => 0) rN n) rMc (update (fun _ => 0) rN n rMc + a)) rB
        (update (update (fun _ => 0) rN n) rMc (update (fun _ => 0) rN n rMc + a) rB + b) rd1 + e) =
      update (update (update (update (fun _ => 0) rN n) rB b) rd1 e) rMc a := by regs
  rw [this, sem_POW _ (by simp [update_apply])]
  simp only [canon]
  regs

/-! ## Programs and the constant -/

def SR : ℕ := 30

/-- Register count. -/
def Rr : ℕ := 30 + 3 * (depth ROUND + 1)

instance : NeZero Rr := ⟨by unfold Rr; omega⟩

def PiN (a b e : ℕ) : NProg := .seq (gather (Rr - 1)) (comp SR 0 (INIT a b e))
def PN : NProg := comp SR 0 ROUND

/-- **The constant** (state count overhead) for `K = a * b ^ e`. -/
def cB (a b e : ℕ) : ℕ :=
  (2 + nsize Rr (PiN a b e)) + ((nsize Rr PN + (3 * Rr + (4 * Rr + 4 * Rr))) + 2)

theorem ok_ROUND : ROUND.Ok SR := Ok_of_okB (by decide)

theorem ok_INIT (a b e : ℕ) : (INIT a b e).Ok SR := by
  have hI : ∀ x k, x < 30 → (incN x k).Ok SR := by
    intro x k hx
    induction k with
    | zero => simp [incN, SK, skip, Ok, SR]
    | succ k ih => exact ⟨ih, hx⟩
  exact ⟨hI _ _ (by omega), hI _ _ (by omega), hI _ _ (by omega), Ok_of_okB (by decide),
    Ok_of_okB (by decide), Ok_of_okB (by decide), Ok_of_okB (by decide)⟩

theorem depth_incN (x : ℕ) : ∀ k, depth (incN x k) = 0
  | 0 => rfl
  | k + 1 => by simp [incN, depth, depth_incN x k]

theorem depth_INIT (a b e : ℕ) : depth (INIT a b e) ≤ depth ROUND := by
  simp only [INIT, depth, depth_incN]
  decide

theorem bnd_PN : PN.Bounded Rr :=
  bmono (comp_bounded ROUND 0 ok_ROUND) (by simp only [Rr, SR]; omega)

theorem bnd_PiN (a b e : ℕ) : (PiN a b e).Bounded Rr :=
  ⟨gather_bounded Rr _ (by unfold Rr; omega),
    bmono (comp_bounded (INIT a b e) 0 (ok_INIT a b e))
      (by have := depth_INIT a b e; simp only [Rr, SR]; omega)⟩

/-! ## The register sequence -/

/-- Previous chain value at round `j`. -/
def pv (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Gh.V j N

theorem clear_canon (N t p : ℕ) : Clear SR 0 (canon N t p) := by
  intro z hz
  simp only [canon, update_apply, SR] at hz ⊢
  split_ifs <;> omega

theorem hf_val : (fidx Rr rf).val = rf := fidx_val (by unfold Rr; omega)

/-- **Main theorem, parametric.** If the state overhead `cB a b e` is at most
`K = a * b ^ e`, then `BBB M > G M = BB^[BB M] M` for every `M ≥ K`. -/
theorem G_lt_BBB (a b e : ℕ) (hK : cB a b e ≤ a * b ^ e) (hpos : 0 < a * b ^ e) :
    ∀ M ≥ a * b ^ e, G M < BBB M := by
  intro M hM
  set n := M - a * b ^ e
  have hN : n + a * b ^ e = M := by omega
  obtain ⟨hfin, j1, hb1, hle⟩ := Gh.beeps (N := M) (by omega)
  let r : ℕ → Fin Rr → ℕ := fun j => restrict Rr (canon M j (pv M j))
  have key := lt_BBB_of_progs ((PiN a b e).toProg Rr) (PN.toProg Rr) (fidx Rr rf) n r
    (Gh.bit M) ?_ ?_ hfin hb1 (N := M) ?_
  · omega
  · -- initialisation
    let rawN : ℕ → ℕ := fun i => if h : i < Rr then raw Rr n ⟨i, h⟩ else 0
    have hraw : restrict Rr rawN = raw Rr n := by funext i; simp [restrict, rawN, i.isLt]
    have hg := gather_eval rawN (Rr - 1)
    have hG : (fun i => if i = 0 then ∑ j ∈ Finset.range (Rr - 1 + 1), rawN j
        else if i ≤ Rr - 1 then 0 else rawN i) = update (fun _ => 0) rN n := by
      funext i
      by_cases hi : i = 0
      · subst hi
        simp only [ite_true, update_self]
        rw [Nat.sub_add_cancel (by unfold Rr; omega), ← sum_raw Rr n,
          ← Fin.sum_univ_eq_sum_range (fun j => rawN j) Rr]
        apply Finset.sum_congr rfl; intro j _; simp [rawN, j.isLt]
      · simp only [hi, ite_false, update_of_ne hi]
        split_ifs with h
        · rfl
        · simp [rawN, show ¬ i < Rr by omega]
    rw [hG] at hg
    have hc := comp_eval (S := SR) (INIT a b e) 0 (update (fun _ => 0) rN n) (ok_INIT a b e)
      (by intro z hz; simp [update_apply, SR] at hz ⊢; omega)
    rw [sem_INIT, hN] at hc
    have := toProg_eval (R := Rr) (Eval.seq hg hc) (bnd_PiN a b e)
    rw [hraw] at this
    exact this
  · -- one round
    intro j
    have hc := comp_eval (S := SR) ROUND 0 (canon M j (pv M j)) ok_ROUND (clear_canon _ _ _)
    rw [sem_ROUND] at hc
    have hP := toProg_eval (R := Rr) hc bnd_PN
    refine ⟨_, hP, ?_, ?_⟩
    · clear hP hc
      funext z
      simp only [r, restrict, canon, update_apply]
      by_cases hz : z = fidx Rr rf
      · subst hz; simp only [hf_val]; split_ifs <;> simp_all
      · have : z.val ≠ rf := fun h => hz (Fin.ext (by rw [h, hf_val]))
        simp only [hz, this, ite_false, pv]
    · clear hP hc
      simp only [restrict, hf_val, update_self]
      rcases j with _ | j
      · simp only [pv, Gh.bit]; split_ifs <;> simp_all
      · simp only [pv, Gh.bit]; split_ifs <;> simp_all
  · -- state count
    have e : (2 + Fintype.card ((PiN a b e).toProg Rr).St) +
        (Fintype.card ((PN.toProg Rr).St ⊕ (TestSt Rr ⊕ (DecSt Rr ⊕ DecSt Rr))) + 2) =
        cB a b e := by
      simp only [Fintype.card_sum, card_St, cB]
      simp [Fintype.card_sum]; ring
    omega

/-- The state overhead for `K = 7 * 3 ^ 9 = 137781`, checked by the kernel. -/
theorem cB_value : cB 7 3 9 = 136939 := by decide +kernel

end BP

/-- **`BBB N > BB^[BB N] N` for every `N ≥ 137 781`** (our convention). -/
theorem BBB_gt_iterBB_small : ∀ N ≥ 137781, BB^[BB N] N < BBB N := fun N hN =>
  BP.G_lt_BBB 7 3 9 (by rw [BP.cB_value]; norm_num) (by norm_num) N (by norm_num; omega)

/-- The same in the literature convention (one-based last-beep score). -/
theorem BBBlit_gt_iterBB_small : ∀ N ≥ 137781, BB^[BB N] N < BBBlit N := fun N hN =>
  lt_of_lt_of_le (BBB_gt_iterBB_small N hN) (BBB_le_BBBlit N)

end BBB
