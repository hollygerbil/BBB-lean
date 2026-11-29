import BBB.Example
import BBB.CertTM

/-!
# Specification of the specialised beeper

`gh t k` = the largest runtime `≤ t` of a `k`-state machine that has halted within `t`
steps (0 if none), computed by simulating every code `m < Bk k ^ (2k)` for `t` steps with
a step counter. Properties: `gh t k ≤ t`, and `gh t k = BB k` once `t ≥ BB k`.

`V t N` = the chain `gh_t^[gh_t N] N` (0 if `gh_t N = 0`), computed by a phase loop
exactly as the counter program does it. The round-`j` beep bit is `V j N ≠ V (j-1) N`
(`V (-1) := 0`). Main lemma `beeps`: the bits are eventually false, and some bit
`j1` is true with `G N ≤ j1`.
-/

namespace BBB
namespace Gh

/-! ## One machine -/

structure SS where
  q : ℕ
  L : ℕ
  a : ℕ
  R : ℕ
  cnt : ℕ

def sstep (k m : ℕ) (s : SS) : SS :=
  if s.q = 0 then s else
  if digit k m (2 * (s.q - 1) + s.a) / 2 % 2 = 1 then
    ⟨digit k m (2 * (s.q - 1) + s.a) / 4, 2 * s.L + digit k m (2 * (s.q - 1) + s.a) % 2,
      s.R % 2, s.R / 2, s.cnt + 1⟩
  else ⟨digit k m (2 * (s.q - 1) + s.a) / 4, s.L / 2, s.L % 2,
      2 * s.R + digit k m (2 * (s.q - 1) + s.a) % 2, s.cnt + 1⟩

def encS (c : NZ) (cnt : ℕ) : SS := ⟨c.1, bin c.2.1, c.2.2.1.toNat, bin c.2.2.2, cnt⟩

theorem encS_step (k m : ℕ) (c : NZ) (cnt : ℕ) :
    sstep k m (encS c cnt) = encS (nstep k m c) (if c.1 = 0 then cnt else cnt + 1) := by
  rcases c with ⟨q, L, a, R⟩
  simp only [encS, sstep, nstep]
  by_cases hq : q = 0
  · simp [hq]
  · simp only [hq, ite_false]
    by_cases hm : digit k m (2 * (q - 1) + a.toNat) / 2 % 2 = 1
    · simp only [hm, beq_self_eq_true, ite_true, bin, toNat_beq, bin_mod, bin_div]
    · simp only [hm, beq_iff_eq, ite_false, bin, toNat_beq, bin_mod, bin_div]

def sinit (k : ℕ) : SS := ⟨if 0 < k then 1 else 0, 0, 0, 0, 0⟩

/-- Number of the first `t` configurations that are not halted. -/
def cntf (k m : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if ((nstep k m)^[t] (nzInit k)).1 = 0 then cntf k m t else cntf k m t + 1

theorem iter_sstep (k m : ℕ) : ∀ t,
    (sstep k m)^[t] (sinit k) = encS ((nstep k m)^[t] (nzInit k)) (cntf k m t)
  | 0 => by simp [sinit, encS, nzInit, bin, cntf]
  | t + 1 => by
    rw [Function.iterate_succ_apply', iter_sstep k m t, encS_step,
      ← Function.iterate_succ_apply' (nstep k m)]
    rfl

theorem cntf_eq (k m : ℕ) (h : (tmOfCode k m).Halts) :
    ∀ t, cntf k m t = min t (tmOfCode k m).rt
  | 0 => by simp [cntf]
  | t + 1 => by
    have hb := haltsBy_iff h t
    rw [haltsBy_code] at hb
    simp only [cntf, cntf_eq k m h t]
    split_ifs with hq
    · have := hb.mp hq; omega
    · have := mt hb.mpr hq; omega

/-- Contribution of machine `m`: its runtime if it halted within `t` steps, else 0. -/
def val (k m t : ℕ) : ℕ :=
  if ((sstep k m)^[t] (sinit k)).q = 0 then ((sstep k m)^[t] (sinit k)).cnt else 0

theorem val_eq (k m t : ℕ) :
    val k m t = if (tmOfCode k m).HaltsBy t then (tmOfCode k m).rt else 0 := by
  simp only [val, iter_sstep, encS, ← haltsBy_code]
  split_ifs with h
  · rw [cntf_eq k m ⟨t, h⟩, (haltsBy_iff ⟨t, h⟩ t).mp h |> min_eq_right]
  · rfl

theorem val_le (k m t : ℕ) : val k m t ≤ t := by
  rw [val_eq]; split_ifs with h
  · exact (haltsBy_iff ⟨t, h⟩ t).mp h
  · exact Nat.zero_le _

/-! ## The approximation -/

def gh (t k : ℕ) : ℕ := (List.range (Bk k ^ (2 * k))).foldl (fun b m => max b (val k m t)) 0

theorem foldl_max_le (f : ℕ → ℕ) (B : ℕ) : ∀ (l : List ℕ) (b : ℕ), b ≤ B → (∀ m ∈ l, f m ≤ B) →
    l.foldl (fun b m => max b (f m)) b ≤ B
  | [], b, hb, _ => hb
  | m :: l, b, hb, h => foldl_max_le f B l _ (max_le hb (h m (by simp)))
      fun x hx => h x (by simp [hx])

theorem le_foldl_max (f : ℕ → ℕ) : ∀ (l : List ℕ) (b : ℕ),
    b ≤ l.foldl (fun b m => max b (f m)) b ∧ ∀ m ∈ l, f m ≤ l.foldl (fun b m => max b (f m)) b
  | [], b => ⟨le_rfl, by simp⟩
  | m :: l, b => by
    obtain ⟨h1, h2⟩ := le_foldl_max f l (max b (f m))
    refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx

theorem gh_le (t k : ℕ) : gh t k ≤ t :=
  foldl_max_le _ t _ 0 (Nat.zero_le _) fun m _ => val_le k m t

theorem gh_eq {t k : ℕ} (ht : BB k ≤ t) : gh t k = BB k := by
  apply le_antisymm
  · refine foldl_max_le _ _ _ 0 (Nat.zero_le _) fun m _ => ?_
    rw [val_eq]; split_ifs with h
    · exact rt_le_BB _ ⟨t, h⟩
    · exact Nat.zero_le _
  · obtain ⟨r, hr, hmax⟩ : ∃ r ∈ rtsTM k, r = BB k :=
      ⟨(rtsTM k).max' (rtsTM_nonempty k), Finset.max'_mem _ _, rfl⟩
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hr
    have hH : M.Halts := by classical exact (Finset.mem_filter.mp hM).2
    have hm := (le_foldl_max (fun m => val k m t) (List.range (Bk k ^ (2 * k))) 0).2
      (codeOfTM M) (List.mem_range.mpr (codeOfTM_lt M))
    rw [val_eq, tmOfCode_codeOfTM, ite_eq_left ((haltsBy_iff hH t).mpr (hmax ▸ ht))] at hm
    rw [← hmax]; exact hm

/-! ## The chain -/

structure CS where
  x : ℕ
  c : ℕ
  ph : ℕ
  w : ℕ

def cstep (t : ℕ) (s : CS) : CS :=
  if s.w = 0 then s else
  if s.ph ≠ 0 then (if gh t s.x = 0 then ⟨0, 0, 0, 0⟩ else ⟨s.x, gh t s.x, 0, s.w⟩)
  else ⟨gh t s.x, s.c - 1, 0, if s.c - 1 = 0 then 0 else s.w⟩

def V (t N : ℕ) : ℕ := ((cstep t)^[t + 1] ⟨N, 0, 1, 1⟩).x

theorem cstep_fix (t : ℕ) (s : CS) (h : s.w = 0) : ∀ i, (cstep t)^[i] s = s
  | 0 => rfl
  | i + 1 => by rw [Function.iterate_succ_apply, show cstep t s = s by simp [cstep, h]]; exact cstep_fix t s h i

theorem cstep_run (t N : ℕ) (h0 : gh t N ≠ 0) : ∀ j, j ≤ gh t N →
    (cstep t)^[j + 1] ⟨N, 0, 1, 1⟩ =
      ⟨(gh t)^[j] N, gh t N - j, 0, if j < gh t N then 1 else 0⟩
  | 0, _ => by simp [cstep, h0, Nat.pos_of_ne_zero h0]
  | j + 1, hj => by
    rw [Function.iterate_succ_apply', cstep_run t N h0 j (by omega)]
    simp only [cstep, show j < gh t N from by omega, ite_true, one_ne_zero, ite_false, ne_eq,
      not_true_eq_false]
    rw [Function.iterate_succ_apply']
    congr 1 <;> (try split_ifs) <;> omega

theorem V_eq (t N : ℕ) : V t N = if gh t N = 0 then 0 else (gh t)^[gh t N] N := by
  unfold V
  split_ifs with h0
  · rw [Function.iterate_succ_apply, show cstep t ⟨N, 0, 1, 1⟩ = ⟨0, 0, 0, 0⟩ by simp [cstep, h0],
      cstep_fix t _ rfl]
  · have hle := gh_le t N
    obtain ⟨e, he⟩ : ∃ e, t = gh t N + e := ⟨t - gh t N, by omega⟩
    rw [show t + 1 = e + (gh t N + 1) by omega, Function.iterate_add_apply,
      cstep_run t N h0 _ le_rfl, cstep_fix t _ (by simp)]

theorem V_le (t N : ℕ) : V t N ≤ t := by
  rw [V_eq]; split_ifs with h0
  · exact Nat.zero_le _
  · obtain ⟨c, hc⟩ : ∃ c, gh t N = c + 1 := ⟨gh t N - 1, by omega⟩
    rw [hc, Function.iterate_succ_apply']; exact gh_le _ _

theorem iterBB_pos {N : ℕ} (hN : 0 < N) : ∀ i, 0 < BB^[i] N
  | 0 => hN
  | i + 1 => by
    rw [Function.iterate_succ_apply']; exact one_le_BB' (iterBB_pos hN i)

theorem V_eventually {N : ℕ} (hN : 0 < N) : ∃ T, ∀ t ≥ T, V t N = G N := by
  refine ⟨∑ i ∈ Finset.range (BB N + 1), BB (BB^[i] N), fun t ht => ?_⟩
  have hb : ∀ i ≤ BB N, BB (BB^[i] N) ≤ t := fun i hi =>
    le_trans (Finset.single_le_sum (f := fun i => BB (BB^[i] N)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))) ht
  have h1 : gh t N = BB N := gh_eq (by simpa using hb 0 (Nat.zero_le _))
  have hit : ∀ j ≤ BB N, (gh t)^[j] N = BB^[j] N := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
        gh_eq (hb j (by omega))]
  rw [V_eq, h1, ite_eq_right (by have := one_le_BB' hN; omega), hit _ le_rfl]; rfl

/-! ## Beep bits -/

def bit (N : ℕ) : ℕ → Bool
  | 0 => decide (V 0 N ≠ 0)
  | j + 1 => decide (V (j + 1) N ≠ V j N)

theorem G_pos {N : ℕ} (hN : 0 < N) : 0 < G N := by
  have := one_le_BB' hN
  unfold G
  obtain ⟨c, hc⟩ : ∃ c, BB N = c + 1 := ⟨BB N - 1, by omega⟩
  rw [hc, Function.iterate_succ_apply']; exact one_le_BB' (iterBB_pos hN c)

/-- **Main lemma.** The bits are eventually false, and some true bit `j1` has
`G N ≤ j1`. -/
theorem beeps {N : ℕ} (hN : 0 < N) :
    (∃ T, ∀ j > T, bit N j = false) ∧ ∃ j1, bit N j1 = true ∧ G N ≤ j1 := by
  classical
  obtain ⟨T, hT⟩ := V_eventually hN
  refine ⟨⟨T, fun j hj => ?_⟩, ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp [bit, hT (i + 1) (by omega), hT i (by omega)]
  · have ex : ∃ j, ∀ j' ≥ j, V j' N = G N := ⟨T, hT⟩
    have hspec := Nat.find_spec ex
    have hG := G_pos hN
    rcases h : Nat.find ex with _ | j
    · have := hspec 0 (by omega); have := V_le 0 N; omega
    · refine ⟨j + 1, ?_, ?_⟩
      · simp only [bit, decide_eq_true_eq]
        intro heq
        apply Nat.find_min ex (show j < Nat.find ex by omega)
        intro j' hj'
        rcases Nat.eq_or_lt_of_le hj' with rfl | hlt
        · rw [← heq]; exact hspec (j + 1) (by omega)
        · exact hspec j' (by omega)
      · rw [← hspec (j + 1) (by omega)]; exact V_le _ _

end Gh
end BBB
