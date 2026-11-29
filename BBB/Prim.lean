import BBB.TMCode
import Mathlib.Computability.Primrec.List

/-!
# Layer 4b: primitive recursiveness of the BB approximation

`approxN_primrec : Primrec₂ approxN` — the round-`t` guess for `BB k` is a
primitive recursive function of `(t, k)`.
-/

namespace BBB

open Primrec

theorem pow_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have : Primrec fun p : ℕ × ℕ => (fun x => x * p.1)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
  refine this.of_eq fun p => ?_
  rcases p with ⟨b, e⟩
  simp only
  induction e with
  | zero => simp
  | succ e ih => rw [Function.iterate_succ_apply', ih, pow_succ]

theorem Bk_primrec : Primrec Bk :=
  (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.succ)).of_eq fun k => by simp [Bk]

/-- `digit` as a function of `((k, m), i)`. -/
theorem digit_primrec : Primrec fun p : (ℕ × ℕ) × ℕ => digit p.1.1 p.1.2 p.2 := by
  have hB : Primrec fun p : (ℕ × ℕ) × ℕ => Bk p.1.1 := Bk_primrec.comp (fst.comp fst)
  exact (Primrec.nat_mod.comp (Primrec.nat_div.comp (snd.comp fst)
    (pow_primrec.comp hB snd)) hB).of_eq fun p => rfl

theorem toNat_primrec : Primrec Bool.toNat :=
  (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b => by cases b <;> rfl

/-- `nstep` written with `cond` and `headI`. -/
def nstepB (k m : ℕ) (c : NZ) : NZ :=
  cond (c.1 == 0) c
    (cond (digit k m (2 * (c.1 - 1) + c.2.2.1.toNat) / 2 % 2 == 1)
      (digit k m (2 * (c.1 - 1) + c.2.2.1.toNat) / 4,
        (digit k m (2 * (c.1 - 1) + c.2.2.1.toNat) % 2 == 1) :: c.2.1, c.2.2.2.headI, c.2.2.2.tail)
      (digit k m (2 * (c.1 - 1) + c.2.2.1.toNat) / 4, c.2.1.tail, c.2.1.headI,
        (digit k m (2 * (c.1 - 1) + c.2.2.1.toNat) % 2 == 1) :: c.2.2.2))

theorem headI_eq (L : List Bool) : L.headI = L.headD false := by cases L <;> rfl

theorem nstepB_eq (k m : ℕ) (c : NZ) : nstepB k m c = nstep k m c := by
  unfold nstepB nstep
  by_cases h : c.1 = 0
  · simp [h]
  · simp only [h, ite_false, beq_iff_eq, h, Bool.false_eq_true, Bool.cond_false, headI_eq]
    split_ifs <;> simp_all

theorem nstep_primrec : Primrec₂ fun (km : ℕ × ℕ) (c : NZ) => nstep km.1 km.2 c := by
  -- arguments: a = (km, c)
  have hc1 : Primrec fun a : (ℕ × ℕ) × NZ => a.2.1 := fst.comp snd
  have hl : Primrec fun a : (ℕ × ℕ) × NZ => a.2.2.1 := fst.comp (snd.comp snd)
  have ha : Primrec fun a : (ℕ × ℕ) × NZ => a.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have hr : Primrec fun a : (ℕ × ℕ) × NZ => a.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have hidx : Primrec fun a : (ℕ × ℕ) × NZ => 2 * (a.2.1 - 1) + a.2.2.2.1.toNat :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_sub.comp hc1 (Primrec.const 1))) (toNat_primrec.comp ha)
  have hd : Primrec fun a : (ℕ × ℕ) × NZ => digit a.1.1 a.1.2 (2 * (a.2.1 - 1) + a.2.2.2.1.toNat) :=
    digit_primrec.comp (Primrec.pair fst hidx)
  have hw : Primrec fun a : (ℕ × ℕ) × NZ =>
      (digit a.1.1 a.1.2 (2 * (a.2.1 - 1) + a.2.2.2.1.toNat) % 2 == 1) :=
    Primrec.beq.comp (Primrec.nat_mod.comp hd (Primrec.const 2)) (Primrec.const 1)
  have hmv : Primrec fun a : (ℕ × ℕ) × NZ =>
      (digit a.1.1 a.1.2 (2 * (a.2.1 - 1) + a.2.2.2.1.toNat) / 2 % 2 == 1) :=
    Primrec.beq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp hd (Primrec.const 2))
      (Primrec.const 2)) (Primrec.const 1)
  have hq : Primrec fun a : (ℕ × ℕ) × NZ =>
      digit a.1.1 a.1.2 (2 * (a.2.1 - 1) + a.2.2.2.1.toNat) / 4 :=
    Primrec.nat_div.comp hd (Primrec.const 4)
  have hR : Primrec fun a : (ℕ × ℕ) × NZ => ((digit a.1.1 a.1.2 (2 * (a.2.1 - 1) + a.2.2.2.1.toNat) / 4,
      (digit a.1.1 a.1.2 (2 * (a.2.1 - 1) + a.2.2.2.1.toNat) % 2 == 1) :: a.2.2.1,
      a.2.2.2.2.headI, a.2.2.2.2.tail) : NZ) :=
    Primrec.pair hq (Primrec.pair (Primrec.list_cons.comp hw hl)
      (Primrec.pair (Primrec.list_headI.comp hr) (Primrec.list_tail.comp hr)))
  have hL : Primrec fun a : (ℕ × ℕ) × NZ => ((digit a.1.1 a.1.2 (2 * (a.2.1 - 1) + a.2.2.2.1.toNat) / 4,
      a.2.2.1.tail, a.2.2.1.headI,
      (digit a.1.1 a.1.2 (2 * (a.2.1 - 1) + a.2.2.2.1.toNat) % 2 == 1) :: a.2.2.2.2) : NZ) :=
    Primrec.pair hq (Primrec.pair (Primrec.list_tail.comp hl)
      (Primrec.pair (Primrec.list_headI.comp hl) (Primrec.list_cons.comp hw hr)))
  have hz : Primrec fun a : (ℕ × ℕ) × NZ => (a.2.1 == 0) :=
    Primrec.beq.comp hc1 (Primrec.const 0)
  refine (Primrec.cond hz snd (Primrec.cond hmv hR hL)).of_eq fun a => ?_
  show _ = nstep a.1.1 a.1.2 a.2
  rw [← nstepB_eq]; rfl

theorem nzInit_primrec : Primrec nzInit := by
  refine (Primrec.pair (Primrec.nat_sub.comp Primrec.id (Primrec.nat_sub.comp Primrec.id
    (Primrec.const 1))) (Primrec.const (([], false, []) : List Bool × Bool × List Bool))).of_eq ?_
  intro k; rcases k with _ | k <;> simp [nzInit]

/-- `haltC` as a function of `((k, m), t)`. -/
theorem haltC_primrec : Primrec fun p : (ℕ × ℕ) × ℕ => haltC p.1.1 p.1.2 p.2 := by
  have hit : Primrec fun p : (ℕ × ℕ) × ℕ => (nstep p.1.1 p.1.2)^[p.2] (nzInit p.1.1) :=
    Primrec.nat_iterate snd (nzInit_primrec.comp (fst.comp fst))
      (nstep_primrec.comp (fst.comp fst) snd)
  exact (Primrec.beq.comp (fst.comp hit) (Primrec.const 0)).of_eq fun p => rfl

theorem firstC_primrec : Primrec fun p : (ℕ × ℕ) × ℕ => firstC p.1.1 p.1.2 p.2 := by
  have h1 := haltC_primrec
  have h2 : Primrec fun p : (ℕ × ℕ) × ℕ => haltC p.1.1 p.1.2 (p.2 - 1) :=
    haltC_primrec.comp (Primrec.pair fst (Primrec.nat_sub.comp snd (Primrec.const 1)))
  exact (Primrec.and.comp h1 (Primrec.or.comp (Primrec.beq.comp snd (Primrec.const 0))
    (Primrec.not.comp h2))).of_eq fun p => rfl

theorem rangeB_primrec : Primrec fun p : ℕ × ℕ => List.range (Bk p.1 ^ (2 * p.1)) :=
  Primrec.list_range.comp (pow_primrec.comp (Bk_primrec.comp fst)
    (Primrec.nat_mul.comp (Primrec.const 2) fst))

theorem firstC_primrec₂ : Primrec₂ fun (p : ℕ × ℕ) (m : ℕ) => firstC p.1 m p.2 := by
  have := firstC_primrec.comp (Primrec.pair (Primrec.pair (fst.comp fst) snd) (snd.comp fst))
    (α := (ℕ × ℕ) × ℕ)
  exact this

/-- `obsP` as a function of `(k, s)`. -/
theorem obsP_primrec : Primrec fun p : ℕ × ℕ => obsP p.1 p.2 := by
  have := Primrec.list_any rangeB_primrec firstC_primrec₂
  exact this

theorem approxN_primrec : Primrec₂ approxN := by
  have hf : Primrec fun p : ℕ × ℕ => List.range (p.1 + 1) := Primrec.list_range.comp (Primrec.succ.comp fst)
  have hh : Primrec₂ fun (p : ℕ × ℕ) (q : Option ℕ × ℕ) =>
      cond (obsP p.2 q.2) (some q.2) q.1 :=
    Primrec.cond (obsP_primrec.comp (Primrec.pair (snd.comp fst) (snd.comp snd)))
      (Primrec.option_some.comp (snd.comp snd)) (fst.comp snd)
  refine (Primrec.list_foldl hf (Primrec.const none) hh).of_eq fun p => ?_
  simp only [approxN]
  congr 1
  funext acc s
  cases obsP p.2 s <;> rfl

end BBB
