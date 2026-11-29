import BBB.CodeC
import BBB.Body

/-!
# Glue: from two partial-recursive codes to the main theorem

`BBB_ge_of_codes`: suppose `cInit` maps `n` to an initial state code `st n 0`, and
`cRound` maps the state code `st n t` to `pair (beep bit) (st n (t+1))`, where the
beep bit is `beepB S (inp n) t`. Then there is a constant `c` with
`BBB (n + c) ≥` runtime of `S^BB` on input `n`, for every `n`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace BBB
namespace NProg

open Nat.Partrec

/-! ## Register bounds -/

theorem Bounded.mono {p : NProg} {R R' : ℕ} (h : p.Bounded R) (hR : R ≤ R') : p.Bounded R' := by
  induction p with
  | inc i => exact lt_of_lt_of_le h hR
  | dec i => exact lt_of_lt_of_le h hR
  | seq p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | loop i b ih => exact ⟨lt_of_lt_of_le h.1 hR, ih h.2⟩

/-- Register width used by `compileC c`. -/
def W : Code → ℕ
  | .zero => 1
  | .succ => 1
  | .left => 10
  | .right => 10
  | .comp cf cg => max (W cf) (W cg)
  | .pair cf cg => max (W cf + 1) (max (W cg + 2) 8)
  | .prec cf cg => max (W cf + 4) (max (W cg + 4) 13)
  | .rfind' cf => max (W cf + 4) 11

theorem bounded_incs (j : ℕ) (l : List ℕ) (R : ℕ) (h : ∀ x ∈ j :: l, x < R) :
    (incs j l).Bounded R := by
  induction l generalizing j with
  | nil => exact h j (by simp)
  | cons k l ih => exact ⟨h j (by simp), ih k fun x hx => h x (by simp_all)⟩

/-- Split a `Bounded` goal into its inequalities. -/
macro "bnd" : tactic =>
  `(tactic| (simp only [Bounded, unpairB, unpairInto, nextProg, ltF, copy, addTo, incs, ite, clr,
      pairInto, mulAdd]; (repeat' apply And.intro) <;> first | omega | assumption))

theorem compileC_bounded : ∀ (c : Code) (b : ℕ), (compileC c b).Bounded (b + W c)
  | .zero, b => by simp only [compileC, W]; bnd
  | .succ, b => by simp only [compileC, W]; bnd
  | .left, b => by simp only [compileC, W]; bnd
  | .right, b => by simp only [compileC, W]; bnd
  | .comp cf cg, b => by
    have hf := (compileC_bounded cf b).mono (R' := b + W (.comp cf cg)) (by simp [W])
    have hg := (compileC_bounded cg b).mono (R' := b + W (.comp cf cg)) (by simp [W])
    simp only [compileC]; bnd
  | .pair cf cg, b => by
    have hf := (compileC_bounded cf (b + 1)).mono (R' := b + W (.pair cf cg)) (by simp [W]; omega)
    have hg := (compileC_bounded cg (b + 2)).mono (R' := b + W (.pair cf cg)) (by simp [W]; omega)
    have h8 : b + 8 ≤ b + W (.pair cf cg) := by simp [W]
    simp only [compileC]; bnd
  | .prec cf cg, b => by
    have hf := (compileC_bounded cf (b + 4)).mono (R' := b + W (.prec cf cg)) (by simp [W]; omega)
    have hg := (compileC_bounded cg (b + 4)).mono (R' := b + W (.prec cf cg)) (by simp [W]; omega)
    have h13 : b + 13 ≤ b + W (.prec cf cg) := by simp [W]
    simp only [compileC]; bnd
  | .rfind' cf, b => by
    have hf := (compileC_bounded cf (b + 4)).mono (R' := b + W (.rfind' cf)) (by simp [W]; omega)
    have h11 : b + 11 ≤ b + W (.rfind' cf) := by simp [W]
    simp only [compileC]; bnd

/-! ## Gathering the raw input -/

def gather : ℕ → NProg
  | 0 => .seq (.inc 0) (.dec 0)
  | k + 1 => .seq (gather k) (addTo (k + 1) 0 [])

theorem gather_eval (r : Regs) : ∀ k, (gather k).Eval r
    (fun i => if i = 0 then ∑ j ∈ Finset.range (k + 1), r j else if i ≤ k then 0 else r i)
  | 0 => by
    refine Eval.cast (.seq (Eval.inc 0 r) (Eval.dec 0 _)) ?_
    funext i; by_cases hi : i = 0 <;> simp [hi]
  | k + 1 => by
    refine .seq (gather_eval r k) (Eval.cast (addTo_eval (k + 1) 0 [] (by simp) _ _ rfl) ?_)
    funext i
    simp only [addToSpec, List.count_cons, List.count_nil, beq_iff_eq]
    by_cases hi : i = k + 1
    · subst hi; simp
    · by_cases h0 : i = 0
      · subst h0; simp [Finset.sum_range_succ]
      · simp only [hi, h0, ite_false]
        by_cases hk : i ≤ k
        · simp [hk, show i ≤ k + 1 by omega, Ne.symm h0]
        · simp [hk, show ¬ i ≤ k + 1 by omega, Ne.symm h0]

theorem gather_bounded (R : ℕ) : ∀ k, k < R → (gather k).Bounded R
  | 0, h => ⟨h, h⟩
  | k + 1, h => ⟨gather_bounded R k (by omega), by simp only [addTo, incs, Bounded]; omega⟩

end NProg

/-! ## Hermite: the raw columns sum to `n` -/

theorem sum_raw (R n : ℕ) [NeZero R] : ∑ i : Fin R, raw R n i = n := by
  have hR := NeZero.pos R
  have h1 : ∑ i : Fin R, raw R n i = ∑ i ∈ Finset.range R, (n + R - 1 - i) / R :=
    Fin.sum_univ_eq_sum_range (fun i => (n + R - 1 - i) / R) R
  have h2 : ∑ i ∈ Finset.range R, (n + R - 1 - i) / R = ∑ i ∈ Finset.range R, (n + i) / R := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    simp at hi
    congr 1; omega
  have h3 : ((∑ i ∈ Finset.range R, (n + i) / R : ℕ) : ℤ) = n := by
    have e : ((∑ i ∈ Finset.range R, (n + i) / R : ℕ) : ℤ) =
        ∑ i ∈ Finset.range R, ((n : ℤ) + i) / R := by
      rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro i _; norm_cast
    rw [e, Int.sum_range_add_ediv (n : ℤ) hR]
  rw [h1, h2]; exact_mod_cast h3

/-! ## The main theorem, code form -/

/-! ## Explicit state count -/

namespace NProg

/-- Number of states of `(p.toProg R).compile`. -/
def nsize (R : ℕ) : NProg → ℕ
  | .inc _ => 3 * R
  | .dec _ => 4 * R
  | .seq p q => nsize R p + nsize R q
  | .loop _ b => 3 * R + nsize R b

theorem card_St (R : ℕ) [NeZero R] : ∀ p : NProg, Fintype.card (p.toProg R).St = nsize R p
  | .inc _ => by
    change Fintype.card (Fin R ⊕ Fin R ⊕ Fin R) = _; simp [nsize, Fintype.card_sum]; ring
  | .dec _ => by
    change Fintype.card (Fin R ⊕ Fin R ⊕ Fin R ⊕ Fin R) = _; simp [nsize, Fintype.card_sum]; ring
  | .seq p q => by
    change Fintype.card ((p.toProg R).St ⊕ (q.toProg R).St) = _
    rw [Fintype.card_sum, card_St R p, card_St R q]; rfl
  | .loop _ b => by
    change Fintype.card (TestSt R ⊕ (b.toProg R).St) = _
    rw [Fintype.card_sum, card_St R b]; simp [nsize, Fintype.card_sum]; ring

end NProg

open Nat.Partrec NProg

/-- Register count used for codes `cI`, `cR`. -/
def Rof (cI cR : Code) : ℕ := W cI + W cR + 12

instance (cI cR : Code) : NeZero (Rof cI cR) := ⟨by unfold Rof; omega⟩

def piProg (cI cR : Code) : NProg := .seq (gather (Rof cI cR - 1)) (compileC cI 0)
def rProg (cR : Code) : NProg := .seq (compileC cR 0) (.seq (unpairB 0) (addTo 2 0 []))

/-- **The explicit constant** for codes `cI` (init) and `cR` (round). -/
def cOf (cI cR : Code) : ℕ :=
  (2 + nsize (Rof cI cR) (piProg cI cR)) +
    ((nsize (Rof cI cR) (rProg cR) + (3 * Rof cI cR + (4 * Rof cI cR + 4 * Rof cI cR))) + 2)

theorem BBB_ge_of_codes (S : OracleMachine) (inp : ℕ → S.Cfg) (cInit cRound : Code)
    (st : ℕ → ℕ → ℕ)
    (h0 : ∀ n, st n 0 ∈ cInit.eval n)
    (hr : ∀ n t, Nat.pair (if beepB S (inp n) t then 1 else 0) (st n (t + 1)) ∈
      cRound.eval (st n t)) :
    ∀ n F res, run S (fun k => some (BB k)) F (inp n) = some res →
      Below res (BBB (n + cOf cInit cRound)) := by
  set R := Rof cInit cRound with hRdef
  have hR12 : 12 ≤ R := by simp only [hRdef, Rof]; omega
  let PiN : NProg := piProg cInit cRound
  let PN : NProg := rProg cRound
  have hbPi : PiN.Bounded R := ⟨gather_bounded R _ (by omega),
    (compileC_bounded cInit 0).mono (by simp only [hRdef, Rof]; omega)⟩
  have hbP : PN.Bounded R := ⟨(compileC_bounded cRound 0).mono (by simp only [hRdef, Rof]; omega),
    (by bnd), by simp only [addTo, incs, Bounded]; omega⟩
  have hf1 : (fidx R 1).val = 1 := fidx_val (by omega)
  intro n F res htrue
  have key := BBB_ge_of_progs S inp (PiN.toProg R) (PN.toProg R) (fidx R 1) (fun n => ?_) n F htrue
  · have e : (2 + Fintype.card (PiN.toProg R).St) +
        (Fintype.card ((PN.toProg R).St ⊕ (TestSt R ⊕ (DecSt R ⊕ DecSt R))) + 2) =
        cOf cInit cRound := by
      simp only [Fintype.card_sum, card_St, cOf, ← hRdef, PiN, PN]
      simp [Fintype.card_sum]; ring
    rw [← e]; exact key
  let base : ℕ → Regs := fun x => Function.update (fun _ => 0) 0 x
  refine ⟨fun t => restrict R (base (st n t)), ?_, fun t => ?_⟩
  · -- initialisation
    let rawN : Regs := fun i => if h : i < R then raw R n ⟨i, h⟩ else 0
    have hraw : restrict R rawN = raw R n := by funext i; simp [restrict, rawN, i.isLt]
    have hg := gather_eval rawN (R - 1)
    have hG : (fun i => if i = 0 then ∑ j ∈ Finset.range (R - 1 + 1), rawN j
        else if i ≤ R - 1 then 0 else rawN i) = base n := by
      funext i
      by_cases hi : i = 0
      · subst hi
        simp only [ite_true, base, Function.update_self]
        rw [Nat.sub_add_cancel (by omega), ← sum_raw R n,
          ← Fin.sum_univ_eq_sum_range (fun j => rawN j) R]
        apply Finset.sum_congr rfl; intro j _; simp [rawN, j.isLt]
      · simp only [hi, ite_false, base, Function.update_of_ne hi]
        split_ifs with h
        · rfl
        · simp [rawN, show ¬ i < R by omega]
    rw [hG] at hg
    have hc := compileC_eval cInit 0 n (st n 0) (base n) (h0 n) (by simp [base])
      (by intro z hz; simp [base, show z ≠ 0 by omega])
    have := toProg_eval (R := R) (Eval.seq hg hc) hbPi
    rw [hraw, show Function.update (base n) 0 (st n 0) = base (st n 0) by
      funext z; simp only [base, Function.update_apply]; split_ifs <;> rfl] at this
    exact this
  · -- one round
    set bit := if beepB S (inp n) t then 1 else 0 with hbit
    have hbit1 : bit ≤ 1 := by rw [hbit]; split_ifs <;> omega
    let E3 : Regs := Function.update (Function.update (fun _ => 0) 0 (st n (t + 1))) 1 bit
    have e1 := compileC_eval cRound 0 (st n t) _ (base (st n t)) (hr n t) (by simp [base])
      (by intro z hz; simp [base, show z ≠ 0 by omega])
    have e2 := Eval.cast (unpairB_eval 0 (Function.update (base (st n t)) 0
        (Nat.pair bit (st n (t + 1)))) (by intro z hz; simp [base, show z ≠ 0 by omega]))
      (show _ = Function.update (Function.update (base 0) 1 bit) 2 (st n (t + 1)) by
        funext z; simp [base, Function.update_apply, Nat.unpair_pair])
    have e3 := Eval.cast (addTo_eval 2 0 [] (by simp) _
        (Function.update (Function.update (base 0) 1 bit) 2 (st n (t + 1))) rfl)
      (show _ = E3 by
        funext z; simp only [addToSpec, E3, base, Function.update_apply, List.count_cons,
          List.count_nil, beq_iff_eq]
        split_ifs <;> omega)
    have hP := toProg_eval (R := R) (Eval.seq e1 (.seq e2 e3)) hbP
    refine ⟨restrict R E3, hP, ?_, ?_⟩
    · funext z
      simp only [restrict, E3, base, Function.update_apply]
      by_cases hz : z = fidx R 1
      · subst hz; simp [hf1]; omega
      · have : z.val ≠ 1 := fun h => hz (Fin.ext (by rw [h, hf1]))
        simp [hz, this]
    · simp only [restrict, E3, Function.update_apply, hf1]
      rw [hbit]; split_ifs <;> simp_all

end BBB
