import BBB.Cert
import BBB.TMCode

/-!
# Certified code for the BB approximation

Numeric (binary-tape) version of the `k`-state machine simulation `nstep`, and an
explicit `Cert` for `approxN` (encoded as `0` = none, `s + 1` = some `s`).
-/

namespace BBB

open Cert

/-! ## Binary encoding of tapes -/

def bin : List Bool → ℕ
  | [] => 0
  | b :: L => 2 * bin L + b.toNat

theorem bin_mod (L : List Bool) : bin L % 2 = (L.headD false).toNat := by
  cases L with
  | nil => rfl
  | cons b L => cases b <;> simp [bin]

theorem bin_div (L : List Bool) : bin L / 2 = bin L.tail := by
  cases L with
  | nil => rfl
  | cons b L => cases b <;> simp [bin] <;> omega

def encN (c : NZ) : ℕ :=
  Nat.pair c.1 (Nat.pair (bin c.2.1) (Nat.pair c.2.2.1.toNat (bin c.2.2.2)))

/-- Numeric step; `p = pair k m`. -/
def nstepN (p z : ℕ) : ℕ :=
  if z.unpair.1 = 0 then z else
  if digit p.unpair.1 p.unpair.2 (2 * (z.unpair.1 - 1) + z.unpair.2.unpair.2.unpair.1) / 2 % 2 = 1
  then Nat.pair (digit p.unpair.1 p.unpair.2 (2 * (z.unpair.1 - 1) + z.unpair.2.unpair.2.unpair.1) / 4)
    (Nat.pair (2 * z.unpair.2.unpair.1 +
        digit p.unpair.1 p.unpair.2 (2 * (z.unpair.1 - 1) + z.unpair.2.unpair.2.unpair.1) % 2)
      (Nat.pair (z.unpair.2.unpair.2.unpair.2 % 2) (z.unpair.2.unpair.2.unpair.2 / 2)))
  else Nat.pair (digit p.unpair.1 p.unpair.2 (2 * (z.unpair.1 - 1) + z.unpair.2.unpair.2.unpair.1) / 4)
    (Nat.pair (z.unpair.2.unpair.1 / 2)
      (Nat.pair (z.unpair.2.unpair.1 % 2) (2 * z.unpair.2.unpair.2.unpair.2 +
        digit p.unpair.1 p.unpair.2 (2 * (z.unpair.1 - 1) + z.unpair.2.unpair.2.unpair.1) % 2)))

theorem toNat_beq (d : ℕ) : (d % 2 == 1).toNat = d % 2 := by
  rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp [h]

theorem encN_step (k m : ℕ) (c : NZ) : encN (nstep k m c) = nstepN (Nat.pair k m) (encN c) := by
  rcases c with ⟨q, L, a, R⟩
  simp only [encN, nstep, nstepN, Nat.unpair_pair]
  by_cases hq : q = 0
  · simp [hq, encN]
  · simp only [hq, ite_false]
    set d := digit k m (2 * (q - 1) + a.toNat)
    by_cases hm : d / 2 % 2 = 1
    · simp only [hm, beq_self_eq_true, ite_true, bin, toNat_beq, bin_mod, bin_div]
    · simp only [hm, beq_iff_eq, ite_false, bin, toNat_beq, bin_mod, bin_div]

def nzInitN (k : ℕ) : ℕ := Nat.pair (if 0 < k then 1 else 0) 0

theorem encN_init (k : ℕ) : encN (nzInit k) = nzInitN k := by
  simp [encN, nzInit, nzInitN, bin, Nat.pair]

theorem encN_iter (k m : ℕ) : ∀ t,
    encN ((nstep k m)^[t] (nzInit k)) = (nstepN (Nat.pair k m))^[t] (nzInitN k)
  | 0 => encN_init k
  | t + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', encN_step, encN_iter k m t]

theorem haltC_eq (k m t : ℕ) :
    haltC k m t = true ↔ ((nstepN (Nat.pair k m))^[t] (nzInitN k)).unpair.1 = 0 := by
  rw [← encN_iter]; simp [haltC, encN]

/-! ## Certificates -/

/-- `pair (pair k m) i ↦ digit k m i`. -/
def digitC : Cert fun x => digit x.unpair.1.unpair.1 x.unpair.1.unpair.2 x.unpair.2 :=
  have hB : Cert fun x => Bk x.unpair.1.unpair.1 :=
    (mul (const 4) (comp succ (comp left left))).cast fun x => by simp [Bk]
  (mod (div (comp right left) (pow hB right)) hB).cast fun x => rfl

/-- `pair p z ↦ nstepN p z`. -/
def nstepC : Cert fun x => nstepN x.unpair.1 x.unpair.2 :=
  have hz : Cert fun x => x.unpair.2 := right
  have hq : Cert fun x => x.unpair.2.unpair.1 := comp left hz
  have hL : Cert fun x => x.unpair.2.unpair.2.unpair.1 := comp left (comp right hz)
  have ha : Cert fun x => x.unpair.2.unpair.2.unpair.2.unpair.1 :=
    comp left (comp right (comp right hz))
  have hR : Cert fun x => x.unpair.2.unpair.2.unpair.2.unpair.2 :=
    comp right (comp right (comp right hz))
  have hd : Cert fun x => digit x.unpair.1.unpair.1 x.unpair.1.unpair.2
      (2 * (x.unpair.2.unpair.1 - 1) + x.unpair.2.unpair.2.unpair.2.unpair.1) :=
    (comp digitC (pair left (add (mul (const 2) (sub hq (const 1))) ha))).cast fun x => by simp
  -- `v1 = half d`, `v2 = half (d / 2)`; inside, `x = p.1.1`, `v1 = p.1.2`, `v2 = p.2`
  have hx2 : Cert fun p => p.unpair.1.unpair.1 := comp left left
  have hv1 : Cert fun p => p.unpair.1.unpair.2 := comp right left
  have hv2 : Cert fun p => p.unpair.2 := right
  have hL2 := comp hL hx2
  have hR2 := comp hR hx2
  have hw := comp right hv1
  have hnq := comp left hv2
  have body := ifz (comp right hv2)
    (pair hnq (pair (comp left (comp half hL2))
      (pair (comp right (comp half hL2)) (add (mul (const 2) hR2) hw))))
    (pair hnq (pair (add (mul (const 2) hL2) hw)
      (pair (comp right (comp half hR2)) (comp left (comp half hR2)))))
  (ifz hq hz (letC (comp half hd) (letC (comp half (comp left right)) body))).cast fun x => by
    simp only [nstepN, Nat.unpair_pair, show ∀ d : ℕ, d / 4 = d / 2 / 2 from fun d => by omega]
    split_ifs <;> first | rfl | omega

/-- `pair (pair k m) t ↦ [haltC k m t]`. -/
def haltCC : Pred fun x => haltC x.unpair.1.unpair.1 x.unpair.1.unpair.2 x.unpair.2 = true :=
  have hit : Cert fun x => (nstepN x.unpair.1)^[x.unpair.2] (nzInitN x.unpair.1.unpair.1) :=
    iter (H := fun x z => nstepN x.unpair.1 z)
      ((pair (ite (ltP (const 0) (comp left left)) (const 1) (const 0)) (const 0)).cast
        fun x => by simp only [nzInitN])
      (ap2 (F := nstepN) nstepC (comp left left) right) right
  (isZero (comp left hit)).cast fun x => by
    have := haltC_eq x.unpair.1.unpair.1 x.unpair.1.unpair.2 x.unpair.2
    simp only [Nat.pair_unpair] at this
    by_cases h : haltC x.unpair.1.unpair.1 x.unpair.1.unpair.2 x.unpair.2 = true
    · rw [ite_eq_left h, ite_eq_left (this.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt this.mpr h)]

/-- Simulation step that also remembers whether the previous configuration was halted. -/
def step2 (P w : ℕ) : ℕ := Nat.pair (nstepN P w.unpair.1) (if w.unpair.1.unpair.1 = 0 then 1 else 0)

theorem step2_iter (P z0 : ℕ) : ∀ s, (step2 P)^[s + 1] (Nat.pair z0 0) =
    Nat.pair ((nstepN P)^[s + 1] z0) (if ((nstepN P)^[s] z0).unpair.1 = 0 then 1 else 0)
  | 0 => by
    show step2 P (Nat.pair z0 0) = _
    simp only [step2, Nat.unpair_pair, zero_add, Function.iterate_one, Function.iterate_zero_apply]
    split_ifs <;> simp_all
  | s + 1 => by
    rw [Function.iterate_succ_apply', step2_iter P z0 s]
    simp only [step2, Nat.unpair_pair]
    rw [← Function.iterate_succ_apply' (nstepN P)]

theorem step2_fst (P z0 : ℕ) : ∀ s, ((step2 P)^[s] (Nat.pair z0 0)).unpair.1 = (nstepN P)^[s] z0
  | 0 => by simp
  | s + 1 => by rw [step2_iter]; simp

/-- `pair (pair k m) s ↦ [firstC k m s]`, with a single simulation. -/
def firstCC : Pred fun x => firstC x.unpair.1.unpair.1 x.unpair.1.unpair.2 x.unpair.2 = true :=
  have hit : Cert fun x => (step2 x.unpair.1)^[x.unpair.2]
      (Nat.pair (nzInitN x.unpair.1.unpair.1) 0) :=
    iter (H := fun x w => step2 x.unpair.1 w)
      (pair ((pair (ite (ltP (const 0) (comp left left)) (const 1) (const 0)) (const 0)).cast
        fun x => by simp only [nzInitN]) (const 0))
      ((pair (ap2 (F := nstepN) nstepC (comp left left) (comp left right))
        (isZero (comp left (comp left right)))).cast fun p => by simp only [step2]) right
  (letC hit (andP (isZero (comp left (comp left right)))
    (orP (isZero (comp right left)) (isZero (comp right right))))).cast fun x => by
    simp only [Nat.unpair_pair, step2_fst]
    have h1 := haltC_eq x.unpair.1.unpair.1 x.unpair.1.unpair.2 x.unpair.2
    simp only [Nat.pair_unpair] at h1
    simp only [firstC, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', ← h1]
    rcases hs : x.unpair.2 with _ | s
    · simp
    · have h2 := haltC_eq x.unpair.1.unpair.1 x.unpair.1.unpair.2 s
      simp only [Nat.pair_unpair] at h2
      rw [step2_iter]
      simp only [Nat.unpair_pair, Nat.add_sub_cancel, Nat.add_one_ne_zero, false_or]
      by_cases ha : haltC x.unpair.1.unpair.1 x.unpair.1.unpair.2 (s + 1) = true <;>
        by_cases hb : haltC x.unpair.1.unpair.1 x.unpair.1.unpair.2 s = true <;>
        simp_all

/-- `pair k s ↦ [obsP k s]`. -/
def obsPC : Pred fun x => obsP x.unpair.1 x.unpair.2 = true :=
  (bex (P := fun x m => firstC x.unpair.1 m x.unpair.2 = true)
    ((comp firstCC (pair (pair (comp left left) right) (comp right left))).cast fun p => by simp)
    ((pow ((mul (const 4) (comp succ left)).cast fun x => rfl) (mul (const 2) left)).cast
      fun x => rfl)).cast fun x => by
    simp only [obsP, List.any_eq_true, List.mem_range]
    congr 1

/-! ## The approximation -/

def optN : Option ℕ → ℕ
  | none => 0
  | some s => s + 1

theorem approxN_foldR (t k : ℕ) : ∀ j,
    (List.range j).foldl (fun acc s => if obsP k s then some s else acc) none =
      (foldR (fun x s acc => if obsP x.unpair.2 s = true then s + 1 else acc)
        (Nat.pair t k) j 0 |> fun v => if v = 0 then none else some (v - 1))
  | 0 => rfl
  | j + 1 => by
    rw [List.range_succ, List.foldl_append, approxN_foldR t k j]
    simp only [List.foldl_cons, List.foldl_nil, foldR, Nat.unpair_pair]
    by_cases h : obsP k j = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ite_false]

theorem optN_approxN (t k : ℕ) :
    optN (approxN t k) = foldR (fun x s acc => if obsP x.unpair.2 s = true then s + 1 else acc)
      (Nat.pair t k) (t + 1) 0 := by
  rw [approxN, approxN_foldR t k]
  simp only
  split_ifs with h
  · rw [h]; rfl
  · simp [optN]; omega

/-- `pair t k ↦ optN (approxN t k)`. -/
def approxC' : Cert fun x => optN (approxN x.unpair.1 x.unpair.2) :=
  (loopR (F := fun x s acc => if obsP x.unpair.2 s = true then s + 1 else acc) zero
    (ite ((comp obsPC (pair (comp right left) (comp left right))).cast fun p => by simp)
      (comp succ (comp left right)) (comp right right)) (comp succ left)).cast fun x => by
    rw [optN_approxN]; simp

end BBB
