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
    Below res (BBB (n + S.const inp cinp)) :=
  BBB_ge_of_codes S.toPOM.toOM inp _ _ (S.stN inp) (fun n => mem_of_cert (S.initC inp) n)
    (fun n t => by rw [← S.roundN_st]; exact mem_of_cert (S.roundC inp cinp) _)

end CPOM

/-! ## The example machine, certified -/

section ex

def gMC : Cert gM := left
def gItC : Cert gIt := (comp left right).cast fun _ => rfl
def gXC : Cert gX := (comp right right).cast fun _ => rfl

variable {a b c : ℕ → ℕ}

def mkC (ha : Cert a) (hb : Cert b) (hc : Cert c) : Cert fun z => mk (a z) (b z) (c z) :=
  pair ha (pair hb hc)

theorem cond_beq (x k u v : ℕ) : cond (x == k) u v = if x = k then u else v := by
  by_cases h : x = k <;> simp [h]

def itKindC : Cert itKind :=
  (ifz (comp pred gItC) (ifz gItC (const 2) (ifz gMC (const 0) (const 1))) (const 2)).cast
    fun z => by simp only [itKind, cond_beq]; split_ifs <;> first | rfl | omega

def itNxtC : Cert itNxt := (mkC (comp pred gMC) (const 0) (comp pred gMC)).cast fun _ => rfl

def itQkC : Cert itQk := gXC

def itContC : Cert fun p => itCont p.unpair.1 p.unpair.2 :=
  (ifz (comp gItC left) (mkC (comp gMC left) (comp succ right) (comp gXC left))
    (mkC (comp gMC left) (comp pred (comp gItC left)) right)).cast
    fun z => by simp only [itCont, cond_beq]

def itInpC : Cert itInp := mkC (mul (const 2) Cert.id) (const 0) (mul (const 2) Cert.id)

def itC : CPOM := { itS with ckind := itKindC, cnxt := itNxtC, cqk := itQkC, ccont := itContC }

end ex

/-- The explicit constant for the example machine. -/
def cIt : ℕ := itC.const itInp itInpC

theorem cIt_pos : 0 < cIt := by unfold cIt CPOM.const cOf; omega

/-- **Explicit corollary.** `BBB N > BB^[BB N] N` for every `N ≥ 2 * cIt`, where
`cIt` is an explicit (computable) natural number. -/
theorem BBB_gt_iterBB_explicit : ∀ N ≥ 2 * cIt, BB^[BB N] N < BBB N := by
  intro N hN
  have hc : ∀ n F res, run itS.toOM (fun k => some (BB k)) F (itInp n) = some res →
      Below res (BBB (n + cIt)) := itC.BBB_ge_CPOM itInp itInpC
  have := cIt_pos
  obtain ⟨F, res, h, p, hp, hpv⟩ := itS_asks (N - cIt) N (by omega) (by omega)
  have := (hc (N - cIt) F res h).2 p hp
  rwa [show N - cIt + cIt = N by omega, hpv] at this

end BBB
