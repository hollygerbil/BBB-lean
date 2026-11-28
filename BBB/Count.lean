import BBB.Lit

/-!
# Kernel-checkable state count

`nsize R p = R * nsize 1 p`, and `nsize 1 (compileC c b)` is a structural sum `csz c`
over the code (independent of the base register `b`). This lets the kernel compute
`cIt` by walking the code tree only, without building the compiled counter program.
-/

namespace BBB
namespace NProg

open Nat.Partrec

theorem nsize_mul (R : ℕ) : ∀ p : NProg, nsize R p = R * nsize 1 p
  | .inc _ => by simp [nsize]; ring
  | .dec _ => by simp [nsize]; ring
  | .seq p q => by simp only [nsize, nsize_mul R p, nsize_mul R q]; ring
  | .loop _ b => by simp only [nsize, nsize_mul R b]; ring

/-- Structural state count of `compileC c b` (per register width). -/
def csz : Code → ℕ
  | .zero => 7
  | .succ => 3
  | .left => 343
  | .right => 343
  | .comp cf cg => csz cf + csz cg
  | .pair cf cg => 343 + csz cf + csz cg
  | .prec cf cg => 1009 + csz cf + csz cg
  | .rfind' cf => 1028 + 2 * csz cf

theorem nsize_compileC : ∀ (c : Code) (b : ℕ), nsize 1 (compileC c b) = csz c
  | .zero, b => by simp [compileC, csz, nsize, clr]
  | .succ, b => by simp [compileC, csz, nsize]
  | .left, b => by
    simp [compileC, csz, nsize, unpairB, unpairInto, nextProg, ltF, copy, addTo, incs, ite, clr,
      pairInto, mulAdd]
  | .right, b => by
    simp [compileC, csz, nsize, unpairB, unpairInto, nextProg, ltF, copy, addTo, incs, ite, clr,
      pairInto, mulAdd]
  | .comp cf cg, b => by simp [compileC, csz, nsize, nsize_compileC cf, nsize_compileC cg]; omega
  | .pair cf cg, b => by
    simp [compileC, csz, nsize, nsize_compileC cf, nsize_compileC cg, unpairB, unpairInto,
      nextProg, ltF, copy, addTo, incs, ite, clr, pairInto, mulAdd]; omega
  | .prec cf cg, b => by
    simp [compileC, csz, nsize, nsize_compileC cf, nsize_compileC cg, unpairB, unpairInto,
      nextProg, ltF, copy, addTo, incs, ite, clr, pairInto, mulAdd]; omega
  | .rfind' cf, b => by
    simp [compileC, csz, nsize, nsize_compileC cf, unpairB, unpairInto,
      nextProg, ltF, copy, addTo, incs, ite, clr, pairInto, mulAdd]; omega

theorem nsize_gather : ∀ k, nsize 1 (gather k) = 7 + 10 * k
  | 0 => by simp [gather, nsize]
  | k + 1 => by simp [gather, nsize, nsize_gather k, addTo, incs]; omega

end NProg

open NProg

/-- Fast formula for `cOf`. -/
def cFast (cI cR : Nat.Partrec.Code) : ℕ :=
  (2 + Rof cI cR * (7 + 10 * (Rof cI cR - 1) + csz cI)) +
    ((Rof cI cR * (csz cR + 336) + (3 * Rof cI cR + (4 * Rof cI cR + 4 * Rof cI cR))) + 2)

theorem cOf_eq (cI cR : Nat.Partrec.Code) : cOf cI cR = cFast cI cR := by
  have h1 : nsize 1 (unpairB 0) = 326 := by
    simp [nsize, unpairB, unpairInto, nextProg, ltF, copy, addTo, incs, NProg.ite, clr, pairInto,
      mulAdd]
  have h2 : nsize 1 (addTo 2 0 []) = 10 := by simp [nsize, addTo, incs]
  simp only [cOf, cFast, piProg, rProg]
  rw [nsize_mul (Rof cI cR) (.seq _ _), nsize_mul (Rof cI cR) (.seq _ _)]
  simp only [nsize, nsize_gather, nsize_compileC, h1, h2]

/-- The value of `cIt`, checked by the kernel. -/
theorem cIt_value_kernel : cIt = 69623756 := by
  rw [cIt, CPOM.const, cOf_eq]
  decide +kernel

/-- **`BBB N > BB^[BB N] N` for every `N ≥ 139 247 512`** (our convention). -/
theorem BBB_gt_iterBB_numeric : ∀ N ≥ 139247512, BB^[BB N] N < BBB N := fun N hN =>
  BBB_gt_iterBB_explicit N (by rw [cIt_value_kernel]; omega)

/-- The same in the literature convention (one-based last-beep score). -/
theorem BBBlit_gt_iterBB_numeric : ∀ N ≥ 139247512, BB^[BB N] N < BBBlit N := fun N hN =>
  BBBlit_gt_iterBB_explicit N (by rw [cIt_value_kernel]; omega)

end BBB
