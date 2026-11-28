import BBB.Arith

/-!
# Layer 3b: compiling Mathlib's `Nat.Partrec.Code` to counter programs

`compileC c b` computes `eval c` in place on register `b`, using registers above
`b` as scratch. Invariant (`Clean b r`): every register above `b` is 0, before and
after. Registers below `b` are never touched.

`compileC_eval`: `w ∈ eval c v → r b = v → Clean b r → (compileC c b).Eval r (update r b w)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace BBB
namespace NProg

open Nat.Partrec

def Clean (b : ℕ) (r : Regs) : Prop := ∀ z, b < z → r z = 0

/-- Prove `Clean` for a register file built from `r` by updates. -/
macro "clean_tac" hc:ident : tactic =>
  `(tactic| (intro z hz; simp only [Function.update_apply]; split_ifs <;> (try subst_vars) <;>
      (try omega) <;> (try simp_all) <;> exact $hc _ (by omega)))

/-- `regs_ext`, then close residual goals `r z = 0` using `Clean`. -/
macro "regs_c" hc:ident : tactic =>
  `(tactic| (regs_ext <;> (try exact $hc _ (by omega)) <;> (try exact ($hc _ (by omega)).symm)))

/-- Unpair register `b` into `b+1, b+2` (scratch up to `b+9`). -/
def unpairB (b : ℕ) : NProg :=
  unpairInto b (b + 1) (b + 2) (b + 3) (b + 4) (b + 5) (b + 6) (b + 7) (b + 8) (b + 9)

theorem nodup_range (b : ℕ) :
    [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7, b + 8, b + 9].Nodup := by
  simp [List.nodup_cons]

theorem unpairB_eval (b : ℕ) (r : Regs) (hc : Clean b r) :
    (unpairB b).Eval r (Function.update (Function.update (Function.update r b 0) (b + 1)
      (Nat.unpair (r b)).1) (b + 2) (Nat.unpair (r b)).2) := by
  have := unpairLoop_eval (nodup_range b) (r b) 0 r rfl
    (by rw [hc _ (by omega)]; simp) (by rw [hc _ (by omega)]; simp)
    (hc _ (by omega)) (hc _ (by omega)) (hc _ (by omega)) (hc _ (by omega)) (hc _ (by omega))
    (hc _ (by omega)) (hc _ (by omega))
  simp only [zero_add] at this; exact this

def compileC : Code → ℕ → NProg
  | .zero, b => clr b
  | .succ, b => .inc b
  | .left, b => .seq (unpairB b) (.seq (addTo (b + 1) b []) (clr (b + 2)))
  | .right, b => .seq (unpairB b) (.seq (addTo (b + 2) b []) (clr (b + 1)))
  | .comp cf cg, b => .seq (compileC cg b) (compileC cf b)
  | .pair cf cg, b =>
    .seq (copy b (b + 1) (b + 2)) (.seq (compileC cf (b + 1)) (.seq (copy b (b + 2) (b + 3))
      (.seq (compileC cg (b + 2)) (.seq (clr b)
        (.seq (pairInto (b + 1) (b + 2) (b + 3) (b + 4) (b + 5) (b + 6) (b + 7))
          (addTo (b + 1) b []))))))
  | .prec cf cg, b =>
    .seq (unpairB b) (.seq (copy (b + 1) (b + 4) (b + 5)) (.seq (compileC cf (b + 4))
      (.seq (.loop (b + 2) (.seq (.dec (b + 2)) (.seq
        (.seq (copy (b + 3) (b + 6) (b + 5)) (.seq (addTo (b + 4) (b + 7) [])
          (.seq (pairInto (b + 6) (b + 7) (b + 8) (b + 9) (b + 10) (b + 11) (b + 12))
          (.seq (copy (b + 1) (b + 5) (b + 7))
          (.seq (pairInto (b + 5) (b + 6) (b + 7) (b + 8) (b + 9) (b + 10) (b + 11))
            (addTo (b + 5) (b + 4) []))))))
        (.seq (compileC cg (b + 4)) (.inc (b + 3))))))
      (.seq (clr (b + 1)) (.seq (clr (b + 3)) (addTo (b + 4) b []))))))
  | .rfind' cf, b =>
    let comp : NProg :=
      .seq (copy (b + 1) (b + 4) (b + 5)) (.seq (copy (b + 2) (b + 5) (b + 6))
        (.seq (pairInto (b + 4) (b + 5) (b + 6) (b + 7) (b + 8) (b + 9) (b + 10))
          (.seq (compileC cf (b + 4)) (addTo (b + 4) (b + 3) []))))
    .seq (unpairB b) (.seq comp (.seq (.loop (b + 3) (.seq (clr (b + 3)) (.seq (.inc (b + 2)) comp)))
      (.seq (clr (b + 1)) (addTo (b + 2) b []))))

/-! ## prec: semantics helpers -/

theorem prec_dom {cf cg : Code} {a : ℕ} : ∀ (d k : ℕ) {w : ℕ},
    w ∈ (Code.prec cf cg).eval (Nat.pair a (k + d)) → ∃ acc, acc ∈ (Code.prec cf cg).eval (Nat.pair a k)
  | 0, k, w, h => ⟨w, by simpa using h⟩
  | d + 1, k, w, h => by
    rw [show k + (d + 1) = (k + d) + 1 by ring, Code.eval_prec_succ] at h
    obtain ⟨ih, hih, -⟩ := Part.mem_bind_iff.mp h
    exact prec_dom d k hih

theorem prec_step {cf cg : Code} {a y acc acc' : ℕ}
    (h1 : acc ∈ (Code.prec cf cg).eval (Nat.pair a y))
    (h2 : acc' ∈ (Code.prec cf cg).eval (Nat.pair a (y + 1))) :
    acc' ∈ cg.eval (Nat.pair a (Nat.pair y acc)) := by
  rw [Code.eval_prec_succ] at h2
  obtain ⟨ih, hih, h⟩ := Part.mem_bind_iff.mp h2
  rwa [Part.mem_unique hih h1] at h

/-- Loop state of the `prec` program. -/
def stP (r : Regs) (b a d y acc : ℕ) : Regs :=
  Function.update (Function.update (Function.update (Function.update (Function.update r b 0)
    (b + 1) a) (b + 2) d) (b + 3) y) (b + 4) acc

theorem Eval.cast {p : NProg} {r r1 r2 : Regs} (h : p.Eval r r1) (e : r1 = r2) : p.Eval r r2 :=
  e ▸ h

/-- `stP` with the three working slots `b+5, b+6, b+7` exposed. -/
def stQ (r : Regs) (b a d y acc s5 s6 s7 : ℕ) : Regs :=
  Function.update (Function.update (Function.update (stP r b a d y acc) (b + 5) s5) (b + 6) s6)
    (b + 7) s7

theorem stQ_zero (r : Regs) (b a d y acc : ℕ) (hc : Clean b r) :
    stP r b a d y acc = stQ r b a d y acc 0 0 0 := by
  simp only [stQ, stP]; regs_c hc

theorem stQ_hi (r : Regs) (b a d y acc s5 s6 s7 k : ℕ) (hc : Clean b r) (hk : 8 ≤ k) :
    stQ r b a d y acc s5 s6 s7 (b + k) = 0 := by
  simp only [stQ, stP, Function.update_apply]
  split_ifs <;> (try omega); exact hc _ (by omega)

theorem build_eval (b a d y acc : ℕ) (r : Regs) (hc : Clean b r) :
    (NProg.seq (copy (b + 3) (b + 6) (b + 5)) (.seq (addTo (b + 4) (b + 7) [])
      (.seq (pairInto (b + 6) (b + 7) (b + 8) (b + 9) (b + 10) (b + 11) (b + 12))
      (.seq (copy (b + 1) (b + 5) (b + 7))
      (.seq (pairInto (b + 5) (b + 6) (b + 7) (b + 8) (b + 9) (b + 10) (b + 11))
        (addTo (b + 5) (b + 4) [])))))).Eval (stP r b a d y acc)
      (stP r b a d y (Nat.pair a (Nat.pair y acc))) := by
  have hi := stQ_hi r b a d y
  rw [stQ_zero r b a d y acc hc]
  refine .seq (Eval.cast (copy_eval (by omega) (by omega) (by omega) _ (by simp [stQ]))
    (by simp only [stQ, stP]; regs_c hc : _ = stQ r b a d y acc 0 y 0)) ?_
  refine .seq (Eval.cast (addTo_eval (b + 4) (b + 7) [] (by simp) _ _ rfl)
    (by simp only [stQ, stP]; regs_c hc : _ = stQ r b a d y 0 0 y acc)) ?_
  refine .seq (Eval.cast (pairInto_eval (by simp [List.nodup_cons]) _ (hi _ _ _ _ _ hc (by omega))
    (hi _ _ _ _ _ hc (by omega)) (hi _ _ _ _ _ hc (by omega)) (hi _ _ _ _ _ hc (by omega))
    (hi _ _ _ _ _ hc (by omega)))
    (by simp only [stQ, stP]; regs_c hc : _ = stQ r b a d y 0 0 (Nat.pair y acc) 0)) ?_
  refine .seq (Eval.cast (copy_eval (by omega) (by omega) (by omega) _ (by simp [stQ]))
    (by simp only [stQ, stP]; regs_c hc : _ = stQ r b a d y 0 a (Nat.pair y acc) 0)) ?_
  refine .seq (Eval.cast (pairInto_eval (by simp [List.nodup_cons]) _ (by simp [stQ])
    (hi _ _ _ _ _ hc (by omega)) (hi _ _ _ _ _ hc (by omega)) (hi _ _ _ _ _ hc (by omega))
    (hi _ _ _ _ _ hc (by omega)))
    (by simp only [stQ, stP]; regs_c hc : _ = stQ r b a d y 0 (Nat.pair a (Nat.pair y acc)) 0 0)) ?_
  refine Eval.cast (addTo_eval (b + 5) (b + 4) [] (by simp) _ _ rfl) ?_
  simp only [stQ, stP]; regs_c hc

/-- Correctness statement of `compileC c`, used as induction hypothesis. -/
def CSpec (c : Code) : Prop :=
  ∀ (b v w : ℕ) (r : Regs), w ∈ c.eval v → r b = v → Clean b r →
    (compileC c b).Eval r (Function.update r b w)

theorem clean_stP (r : Regs) (b a d y acc : ℕ) (hc : Clean b r) : Clean (b + 4) (stP r b a d y acc) := by
  intro z hz; simp only [stP, Function.update_apply]
  split_ifs <;> (try omega); exact hc _ (by omega)

theorem precLoop_eval {cf cg : Code} (hg : CSpec cg) (b a : ℕ) (r : Regs) (hc : Clean b r)
    {w : ℕ} : ∀ (d y acc : ℕ), acc ∈ (Code.prec cf cg).eval (Nat.pair a y) →
      w ∈ (Code.prec cf cg).eval (Nat.pair a (y + d)) →
      (NProg.loop (b + 2) (.seq (.dec (b + 2)) (.seq
        (.seq (copy (b + 3) (b + 6) (b + 5)) (.seq (addTo (b + 4) (b + 7) [])
          (.seq (pairInto (b + 6) (b + 7) (b + 8) (b + 9) (b + 10) (b + 11) (b + 12))
          (.seq (copy (b + 1) (b + 5) (b + 7))
          (.seq (pairInto (b + 5) (b + 6) (b + 7) (b + 8) (b + 9) (b + 10) (b + 11))
            (addTo (b + 5) (b + 4) []))))))
        (.seq (compileC cg (b + 4)) (.inc (b + 3)))))).Eval
        (stP r b a d y acc) (stP r b a 0 (y + d) w)
  | 0, y, acc, h1, h2 => by
    rw [add_zero] at h2 ⊢
    rw [Part.mem_unique h1 h2]
    exact .loopZ (by simp [stP])
  | d + 1, y, acc, h1, h2 => by
    obtain ⟨acc', hacc'⟩ := prec_dom (cf := cf) (cg := cg) d (y + 1)
      (by rw [show y + 1 + d = y + (d + 1) by ring]; exact h2)
    have hcg := prec_step h1 hacc'
    refine .loopS (by simp [stP]) (.seq (Eval.cast (Eval.dec (b + 2) _)
      (by simp only [stP]; regs_c hc : _ = stP r b a d y acc)) (.seq (build_eval b a d y acc r hc)
        (.seq (Eval.cast (hg (b + 4) _ acc' _ hcg (by simp [stP]) (clean_stP r b a d y _ hc))
          (by simp only [stP]; regs_c hc : _ = stP r b a d y acc'))
          (Eval.cast (Eval.inc (b + 3) _) (by simp only [stP]; regs_c hc :
            _ = stP r b a d (y + 1) acc'))))) ?_
    have := precLoop_eval hg b a r hc d (y + 1) acc' hacc'
      (by rw [show y + 1 + d = y + (d + 1) by ring]; exact h2)
    rwa [show y + 1 + d = y + (d + 1) by ring] at this

/-! ## rfind' helpers -/

def stR (r : Regs) (b a cand flag : ℕ) : Regs :=
  Function.update (Function.update (Function.update (Function.update r b 0) (b + 1) a)
    (b + 2) cand) (b + 3) flag

def stS (r : Regs) (b a cand flag s4 s5 : ℕ) : Regs :=
  Function.update (Function.update (stR r b a cand flag) (b + 4) s4) (b + 5) s5

theorem stS_hi (r : Regs) (b a cand flag s4 s5 k : ℕ) (hc : Clean b r) (hk : 6 ≤ k) :
    stS r b a cand flag s4 s5 (b + k) = 0 := by
  simp only [stS, stR, Function.update_apply]
  split_ifs <;> (try omega); exact hc _ (by omega)

theorem rcomp_eval {cf : Code} (hf : CSpec cf) (b a cand z : ℕ) (r : Regs) (hc : Clean b r)
    (hz : z ∈ cf.eval (Nat.pair a cand)) :
    (NProg.seq (copy (b + 1) (b + 4) (b + 5)) (.seq (copy (b + 2) (b + 5) (b + 6))
        (.seq (pairInto (b + 4) (b + 5) (b + 6) (b + 7) (b + 8) (b + 9) (b + 10))
          (.seq (compileC cf (b + 4)) (addTo (b + 4) (b + 3) []))))).Eval
      (stR r b a cand 0) (stR r b a cand z) := by
  have hi := stS_hi r b a cand
  rw [show stR r b a cand 0 = stS r b a cand 0 0 0 by simp only [stS, stR]; regs_c hc]
  refine .seq (Eval.cast (copy_eval (by omega) (by omega) (by omega) _ (by simp [stS]))
    (by simp only [stS, stR]; regs_c hc : _ = stS r b a cand 0 a 0)) ?_
  refine .seq (Eval.cast (copy_eval (by omega) (by omega) (by omega) _ (hi _ _ _ _ hc (by omega)))
    (by simp only [stS, stR]; regs_c hc : _ = stS r b a cand 0 a cand)) ?_
  refine .seq (Eval.cast (pairInto_eval (by simp [List.nodup_cons]) _ (hi _ _ _ _ hc (by omega))
    (hi _ _ _ _ hc (by omega)) (hi _ _ _ _ hc (by omega)) (hi _ _ _ _ hc (by omega))
    (hi _ _ _ _ hc (by omega)))
    (by simp only [stS, stR]; regs_c hc : _ = stS r b a cand 0 (Nat.pair a cand) 0)) ?_
  refine .seq (Eval.cast (hf (b + 4) _ z _ hz (by simp [stS]) (by
      intro x hx; simp only [stS, stR, Function.update_apply]
      split_ifs <;> (try omega); exact hc _ (by omega)))
    (by simp only [stS, stR]; regs_c hc : _ = stS r b a cand 0 z 0)) ?_
  refine Eval.cast (addTo_eval (b + 4) (b + 3) [] (by simp) _ _ rfl) ?_
  simp only [stS, stR]; regs_c hc

theorem rfindLoop_eval {cf : Code} (hf : CSpec cf) (b a m k : ℕ) (r : Regs) (hc : Clean b r)
    (htrue : ∃ z ∈ cf.eval (Nat.pair a (k + m)), z = 0)
    (hfalse : ∀ j < k, ∃ z ∈ cf.eval (Nat.pair a (j + m)), z ≠ 0) :
    ∀ (d j z : ℕ), j + d = k → z ∈ cf.eval (Nat.pair a (j + m)) →
      (NProg.loop (b + 3) (.seq (clr (b + 3)) (.seq (.inc (b + 2))
        (.seq (copy (b + 1) (b + 4) (b + 5)) (.seq (copy (b + 2) (b + 5) (b + 6))
          (.seq (pairInto (b + 4) (b + 5) (b + 6) (b + 7) (b + 8) (b + 9) (b + 10))
            (.seq (compileC cf (b + 4)) (addTo (b + 4) (b + 3) [])))))))).Eval
        (stR r b a (j + m) z) (stR r b a (k + m) 0)
  | 0, j, z, hjk, hz => by
    obtain ⟨z0, hz0, rfl⟩ := htrue
    rw [add_zero] at hjk; subst hjk
    rw [Part.mem_unique hz hz0]
    exact .loopZ (by simp [stR])
  | d + 1, j, z, hjk, hz => by
    obtain ⟨z1, hz1, hne⟩ := hfalse j (by omega)
    rw [Part.mem_unique hz hz1]
    have hnext : ∃ z', z' ∈ cf.eval (Nat.pair a (j + 1 + m)) := by
      by_cases hj : j + 1 = k
      · obtain ⟨z0, hz0, -⟩ := htrue; exact ⟨z0, by rw [hj]; exact hz0⟩
      · obtain ⟨z0, hz0, -⟩ := hfalse (j + 1) (by omega); exact ⟨z0, hz0⟩
    obtain ⟨z', hz'⟩ := hnext
    refine .loopS (by simp [stR]; exact hne) (.seq (Eval.cast (clr_eval (b + 3) _ _ rfl)
        (by simp only [stR]; regs_c hc : _ = stR r b a (j + m) 0))
      (.seq (Eval.cast (Eval.inc (b + 2) _) (by simp only [stR]; regs_c hc :
          _ = stR r b a (j + 1 + m) 0))
        (rcomp_eval hf b a (j + 1 + m) z' r hc hz'))) ?_
    exact rfindLoop_eval hf b a m k r hc htrue hfalse d (j + 1) z' (by omega) hz'

/-- **Compiler correctness** for partial recursive codes. -/
theorem compileC_eval : ∀ c : Code, CSpec c := by
  intro c
  induction c with
  | zero =>
    intro b v w r hw hv hc
    simp [Code.eval, pure, PFun.pure] at hw; subst hw
    exact clr_eval b _ r rfl
  | succ =>
    intro b v w r hw hv hc
    simp [Code.eval] at hw; subst hw; subst hv
    exact Eval.inc b r
  | left =>
    intro b v w r hw hv hc
    simp [Code.eval] at hw; subst hw; subst hv
    refine .seq (unpairB_eval b r hc) (.seq (addTo_eval (b + 1) b [] (by simp) _ _ rfl) ?_)
    refine Eval.cast (clr_eval (b + 2) _ _ rfl) ?_
    generalize (Nat.unpair (r b)).1 = x
    generalize (Nat.unpair (r b)).2 = y
    regs_c hc
  | right =>
    intro b v w r hw hv hc
    simp [Code.eval] at hw; subst hw; subst hv
    refine .seq (unpairB_eval b r hc) (.seq (addTo_eval (b + 2) b [] (by simp) _ _ rfl) ?_)
    refine Eval.cast (clr_eval (b + 1) _ _ rfl) ?_
    generalize (Nat.unpair (r b)).1 = x
    generalize (Nat.unpair (r b)).2 = y
    regs_c hc
  | comp cf cg ihf ihg =>
    intro b v w r hw hv hc
    obtain ⟨u, hu, hw'⟩ := Part.mem_bind_iff.mp hw
    refine .seq (ihg b v u r hu hv hc) (Eval.cast (ihf b u w _ hw' (by simp) ?_) ?_)
    · intro z hz; rw [Function.update_of_ne (by omega)]; exact hc z hz
    · simp
  | pair cf cg ihf ihg =>
    intro b v w r hw hv hc
    simp [Code.eval, Seq.seq] at hw
    obtain ⟨w1, h1, w2, h2, rfl⟩ := hw
    subst hv
    refine .seq (copy_eval (by omega) (by omega) (by omega) r (hc _ (by omega))) ?_
    refine .seq (Eval.cast (ihf (b + 1) (r b) w1 _ h1 (by simp [hc (b + 1) (by omega)]) (by
        intro z hz; simp only [Function.update_apply]; split_ifs <;> (try omega)
        exact hc _ (by omega)))
      (by regs_c hc : _ = Function.update r (b + 1) w1)) ?_
    refine .seq (copy_eval (by omega) (by omega) (by omega) _ (by simp; exact hc _ (by omega))) ?_
    refine .seq (Eval.cast (ihg (b + 2) (r b) w2 _ h2 (by simp [hc (b + 2) (by omega)]) (by
        intro z hz; simp only [Function.update_apply]; split_ifs <;> (try omega)
        exact hc _ (by omega)))
      (by regs_c hc : _ = Function.update (Function.update r (b + 1) w1) (b + 2) w2)) ?_
    refine .seq (Eval.cast (clr_eval b _ _ rfl) (by regs_c hc :
      _ = Function.update (Function.update (Function.update r b 0) (b + 1) w1) (b + 2) w2)) ?_
    refine .seq (Eval.cast (pairInto_eval (by simp [List.nodup_cons]) _
      (by simp; exact hc _ (by omega))
      (by simp; exact hc _ (by omega)) (by simp; exact hc _ (by omega))
      (by simp; exact hc _ (by omega)) (by simp; exact hc _ (by omega)))
      (by regs_c hc : _ = Function.update (Function.update (Function.update r b 0) (b + 1)
        (Nat.pair w1 w2)) (b + 2) 0)) ?_
    refine Eval.cast (addTo_eval (b + 1) b [] (by simp) _ _ rfl) ?_
    regs_c hc
  | prec cf cg ihf ihg =>
    intro b v w r hw hv hc
    subst hv
    obtain ⟨a, n, hv⟩ : ∃ a n, r b = Nat.pair a n := ⟨_, _, (Nat.pair_unpair _).symm⟩
    rw [hv] at hw
    obtain ⟨acc0, hacc0⟩ := prec_dom (cf := cf) (cg := cg) n 0 (by rw [zero_add]; exact hw)
    have hacc0' : acc0 ∈ cf.eval a := by simpa using hacc0
    refine .seq (Eval.cast (unpairB_eval b r hc) (by rw [hv, Nat.unpair_pair]; simp only [stP]; regs_c hc :
      _ = stP r b a n 0 0)) ?_
    refine .seq (Eval.cast (copy_eval (by omega) (by omega) (by omega) _ (by
        simp [stP]; exact hc _ (by omega))) (by simp only [stP]; regs_c hc : _ = stP r b a n 0 a)) ?_
    refine .seq (Eval.cast (ihf (b + 4) a acc0 _ hacc0' (by simp [stP]) (clean_stP r b a n 0 a hc))
      (by simp only [stP]; regs_c hc : _ = stP r b a n 0 acc0)) ?_
    refine .seq (Eval.cast (precLoop_eval ihg b a r hc n 0 acc0 hacc0 (by rw [zero_add]; exact hw))
      (by rw [zero_add])) ?_
    refine .seq (clr_eval (b + 1) _ _ rfl) (.seq (clr_eval (b + 3) _ _ rfl) ?_)
    refine Eval.cast (addTo_eval (b + 4) b [] (by simp) _ _ rfl) ?_
    simp only [stP]; regs_c hc
  | rfind' cf ihf =>
    intro b v w r hw hv hc
    subst hv
    obtain ⟨a, m, hv⟩ : ∃ a m, r b = Nat.pair a m := ⟨_, _, (Nat.pair_unpair _).symm⟩
    rw [hv] at hw
    simp [Code.eval] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    obtain ⟨htrue, hfalse⟩ := Nat.mem_rfind.mp hk
    have htrue' : ∃ z ∈ cf.eval (Nat.pair a (k + m)), z = 0 := by
      obtain ⟨z, hz, h⟩ := (Part.mem_map_iff _).mp htrue; exact ⟨z, hz, by simpa using h⟩
    have hfalse' : ∀ j < k, ∃ z ∈ cf.eval (Nat.pair a (j + m)), z ≠ 0 := by
      intro j hj
      obtain ⟨z, hz, h⟩ := (Part.mem_map_iff _).mp (hfalse hj); exact ⟨z, hz, by simpa using h⟩
    have h0 : ∃ z0, z0 ∈ cf.eval (Nat.pair a (0 + m)) := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · obtain ⟨z, hz, -⟩ := htrue'; exact ⟨z, by rw [← hk0]; exact hz⟩
      · obtain ⟨z, hz, -⟩ := hfalse' 0 hk0; exact ⟨z, hz⟩
    obtain ⟨z0, hz0⟩ := h0
    refine .seq (Eval.cast (unpairB_eval b r hc) (by rw [hv, Nat.unpair_pair]; simp only [stR]; regs_c hc :
      _ = stR r b a (0 + m) 0)) ?_
    refine .seq (rcomp_eval ihf b a (0 + m) z0 r hc hz0) ?_
    refine .seq (rfindLoop_eval ihf b a m k r hc htrue' hfalse' k 0 z0 (by omega) hz0) ?_
    refine .seq (clr_eval (b + 1) _ _ rfl) ?_
    refine Eval.cast (addTo_eval (b + 2) b [] (by simp) _ _ rfl) ?_
    simp only [stR]; regs_c hc

end NProg
end BBB
