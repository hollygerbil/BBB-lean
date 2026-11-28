import BBB.CertRun
import BBB.Example

/-!
# Explicit constants

`BBB_ge_CPOM`: for a certified oracle machine the constant `c` in
`BBB (n + c) ≥ runtime` is the explicit number `cOf initCode roundCode`.

For the example machine `itS` this gives an explicit `N0 = 2 * cIt` with
`BBB N > BB^[BB N] N` for all `N ≥ N0`.
-/

namespace BBB

open Cert

namespace CPOM

variable (S : CPOM) (inp : ℕ → ℕ) (cinp : Cert inp)

theorem mem_of_cert {f : ℕ → ℕ} (h : Cert f) (n : ℕ) : f n ∈ h.code.eval n := by
  rw [h.ev]; exact Part.mem_some _

/-- The explicit constant for `S` with input map `inp`. -/
def const : ℕ := cOf (S.initC inp).code (S.roundC inp cinp).code

theorem BBB_ge_CPOM : ∀ n F res, run S.toPOM.toOM (fun k => some (BB k)) F (inp n) = some res →
    res.1 ≤ BBB (n + S.const inp cinp) :=
  BBB_ge_of_codes S.toPOM.toOM inp _ _ (S.stN inp) (fun n => mem_of_cert (S.initC inp) n)
    (fun n t => by rw [← S.roundN_st]; exact mem_of_cert (S.roundC inp cinp) _)

end CPOM

/-! ## The example machine, certified -/

section ex

def gPhC : Cert gPh := left
def gNC : Cert gN := (comp left right).cast fun _ => rfl
def gMC : Cert gM := (comp left (comp right right)).cast fun _ => rfl
def gItC : Cert gIt := (comp left (comp right (comp right right))).cast fun _ => rfl
def gXC : Cert gX := (comp left (comp right (comp right (comp right right)))).cast fun _ => rfl
def gAccC : Cert gAcc := (comp right (comp right (comp right (comp right right)))).cast fun _ => rfl

variable {a b c d e f : ℕ → ℕ}

def mkC (ha : Cert a) (hb : Cert b) (hc : Cert c) (hd : Cert d) (he : Cert e) (hf : Cert f) :
    Cert fun z => mk (a z) (b z) (c z) (d z) (e z) (f z) :=
  pair ha (pair hb (pair hc (pair hd (pair he hf))))

def eqk (ha : Cert a) (k : ℕ) : Pred fun z => a z = k := eqP ha (const k)

theorem cond_beq (x k u v : ℕ) : cond (x == k) u v = if x = k then u else v := by
  by_cases h : x = k <;> simp [h]

/-- Phase minus `j`. -/
def ph1 : Cert fun z => gPh z - 1 := comp pred gPhC
def ph2 : Cert fun z => gPh z - 1 - 1 := comp pred ph1
def ph3 : Cert fun z => gPh z - 1 - 1 - 1 := comp pred ph2

def itKindC : Cert itKind :=
  (ifz gPhC (ifz (sub gMC gNC) (const 2) (const 1))
    (ifz ph1 (ifz gItC (const 1) (const 2))
      (ifz ph2 (const 1)
        (ifz ph3 (ifz gXC (const 0) (const 1)) (const 0))))).cast
    fun z => by simp only [itKind, cond_beq]; split_ifs <;> first | rfl | omega

def itNxtC : Cert itNxt :=
  (ifz gPhC (mkC (const 3) gNC gMC gItC (comp succ gAccC) gAccC)
    (ifz ph1 (mkC (const 2) gNC gMC gItC gXC gAccC)
      (ifz ph2 (mkC (const 0) gNC (comp succ gMC) gItC gXC (Cert.max gAccC gXC))
        (mkC (const 3) gNC gMC gItC (comp pred gXC) gAccC)))).cast
    fun z => by
      simp only [itNxt, cond_beq]
      rcases h : gPh z with _ | _ | _ | k <;> simp

def itQkC : Cert itQk := (ifz gPhC gMC gXC).cast fun z => by simp only [itQk, cond_beq]

def itContC : Cert fun p => itCont p.unpair.1 p.unpair.2 :=
  (ifz (comp gPhC left)
    (mkC (const 1) (comp gNC left) (comp gMC left) right (comp gMC left) (comp gAccC left))
    (mkC (const 1) (comp gNC left) (comp gMC left) (comp pred (comp gItC left)) right
      (comp gAccC left))).cast
    fun z => by simp only [itCont, cond_beq]

def itInpC : Cert itInp :=
  mkC (const 0) (mul (const 2) Cert.id) (const 0) (const 0) (const 0) (const 0)

def itC : CPOM := { itS with ckind := itKindC, cnxt := itNxtC, cqk := itQkC, ccont := itContC }

end ex

/-- The explicit constant for the example machine. -/
def cIt : ℕ := itC.const itInp itInpC

/-- **Explicit corollary.** `BBB N > BB^[BB N] N` for every `N ≥ 2 * cIt`, where
`cIt` is an explicit (computable) natural number. -/
theorem BBB_gt_iterBB_explicit : ∀ N ≥ 2 * cIt, BB^[BB N] N < BBB N := by
  intro N hN
  have hc : ∀ n F res, run itS.toOM (fun k => some (BB k)) F (itInp n) = some res →
      res.1 ≤ BBB (n + cIt) := itC.BBB_ge_CPOM itInp itInpC
  obtain ⟨F, s, ⟨L, hL⟩, -, hj⟩ := outer (2 * (N - cIt)) (2 * (N - cIt) + 1) 0 0 0 0 (by omega)
  have hle := hc (N - cIt) F (s, L) (by simpa [itInp] using hL)
  rw [show N - cIt + cIt = N by omega] at hle
  have := hj N (Nat.zero_le _) (by omega)
  simp only [G] at this
  omega

end BBB
