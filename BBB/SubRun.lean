import BBB.SubPh3
import BBB.SubExh

/-!
# sub100: the machine runs the guest

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 56-state construction by Codex (OpenAI).

`CurB ... s`: the cursor configuration of the guest state `s` (program `p`, `F` fuel pairs at the
start of the run, `1 + app - |D|` dead pairs, `F - app` fuel pairs left).
`run_halt`: a run that halts with `r ≤ F` appends ends at the next code start.
`run_exh`: a run that exhausts ends, after the rollback, at the next code start.
-/

namespace BBB
namespace Sub

open V2

def CurB (A0 : List Pr) (p : List Bool) (com : ℕ) (F : ℕ) (b : ℤ) (s : BS) : GCfg (Fin 56) :=
  CurC A0 (p.take s.pc) (p.drop s.pc) (Rr com (1 + s.app - s.D.length) s.D (F - s.app)) b

theorem split1 {p : List Bool} {pc : ℕ} (h : pc < p.length) :
    p.drop pc = p.getD pc false :: p.drop (pc + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h]

theorem take1 {p : List Bool} {pc : ℕ} (h : pc < p.length) :
    p.take (pc + 1) = p.take pc ++ [p.getD pc false] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]; rfl

theorem Nx_eq (A0 : List Pr) (p : List Bool) (q : ℕ) (hq : q ≤ p.length)
    (Rt : List Pr) (b : ℤ) :
    Nx A0 (p.take q) (p.drop q) Rt b = CurC A0 (p.take (nx p q)) (p.drop (nx p q)) Rt b := by
  unfold Nx nx
  by_cases h : q < p.length
  · rw [ite_eq_right (by simp; omega), ite_eq_left h]
  · have : q = p.length := by omega
    subst this
    rw [ite_eq_left (by simp), ite_eq_right h]; simp

/-- A zero can only reach the front after the initial one has been deleted. -/
theorem spent_of_zero {p : List Bool} (hp : p ≠ []) :
    ∀ n s, bN p n = some s → s.D.head? = some false → s.D.length < 1 + s.app
  | 0, s, h, hf => by
    simp only [bN, bRun, Option.some.injEq] at h
    subst s
    contradiction
  | n + 1, s', h, hf => by
    rw [bN_succ] at h
    rcases hs : bN p n with _ | ⟨pc, D, app⟩
    · simp [hs] at h
    simp only [hs, Option.bind_some] at h
    have hi := (binv_run hp n _ hs).2.2
    have hdel := (bstep_facts h).2.2.1
    cases hc : p.getD pc false with
    | false =>
      specialize hdel hc
      omega
    | true =>
      unfold bstep at h
      simp only [hc] at h
      rcases D with _ | ⟨x, D⟩
      · simp at h
      cases x <;> simp only [Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at h <;>
        subst s'
      · exact spent_of_zero hp n ⟨pc, false :: D, app⟩ hs rfl
      · simp at hf

/-- One guest command. -/
theorem micro (A0 : List Pr) {p : List Bool} (hl : p.getLast? = some false)
    (com : ℕ) (F : ℕ) (b : ℤ) {s s' : BS}
    (hi : BInv p s) (hf : s.D.head? = some false → s.D.length < 1 + s.app)
    (h : bstep p s = some s')
    (hF : s'.app ≤ F) : Rq (CurB A0 p com F b s) (CurB A0 p com F b s') := by
  obtain ⟨pc, D, app⟩ := s
  obtain ⟨i1, i2, i3⟩ := hi
  simp only at i1 i2 i3
  have hp : p = p.take pc ++ p.drop pc := (List.take_append_drop _ _).symm
  unfold CurB
  rcases hc : p.getD pc false with _ | _
  · -- delete
    unfold bstep at h; simp only [hc] at h
    rcases D with _ | ⟨x, _ | ⟨y, D⟩⟩ <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    simp only [List.length_cons] at i3 ⊢
    rw [split1 i1, hc, ← Nx_eq A0 p (pc + 1) (by omega), take1 i1, hc,
      show 1 + app - (D.length + 1) = (1 + app - (D.length + 1 + 1)) + 1 by omega]
    exact mDel A0 (p.take pc) (p.drop (pc + 1)) (by
      rw [show p.take pc ++ false :: p.drop (pc + 1) = p from by
        rw [← hc, ← split1 i1, ← hp]]; exact hl)
      com _ x y D (F - app) b
  · -- conditional append
    unfold bstep at h; simp only [hc] at h
    rcases D with _ | ⟨x, D⟩
    · simp at h
    have hp2 : p.drop pc = true :: p.drop (pc + 1) := by rw [split1 i1, hc]
    have hpl : (p.take pc ++ true :: p.drop (pc + 1)).getLast? =
        some false := by rw [← hp2, ← hp]; exact hl
    cases x <;> simp only [Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at h <;>
      subst h
    · -- front 0
      simp only [List.length_cons] at i3 ⊢
      rw [hp2, ← Nx_eq A0 p (pc + 1) (by omega), take1 i1, hc]
      specialize hf rfl
      simp only [List.length_cons] at hf
      exact mSkip A0 (p.take pc) (p.drop (pc + 1)) hpl com _ (by omega) D (F - app) b
    · -- front 1: append
      simp only [List.length_cons, List.length_append, List.length_map, List.length_nil] at i3 hF ⊢
      rw [hp2, ← Nx_eq A0 p (pc + 1) (by omega), take1 i1, hc,
        show F - app = (F - (app + 1)) + 1 by omega,
        show 1 + (app + 1) - (D.length + 1 + 1) = 1 + app - (D.length + 1) by omega]
      exact mApp A0 (p.take pc) (p.drop (pc + 1)) hpl com _ D (F - (app + 1)) b

/-- The guest run up to step `n`. -/
theorem run_to (A0 : List Pr) {p : List Bool} (hp : p ≠ []) (hl : p.getLast? = some false)
    (com : ℕ) (F : ℕ) (b : ℤ) :
    ∀ n s, bN p n = some s → s.app ≤ F → Rq (CurB A0 p com F b bs0) (CurB A0 p com F b s)
  | 0, s, h, _ => by
    simp only [bN, bRun, Option.some.injEq] at h; subst h; exact Rq.refl _
  | n + 1, s', h, hF => by
    rw [bN_succ] at h
    rcases hs : bN p n with _ | s
    · simp [hs] at h
    · simp only [hs, Option.bind_some] at h
      have f := bstep_facts h
      have hF' : s.app ≤ F := by rcases f.2.2.2.1 with e | ⟨e, -⟩ <;> omega
      exact (run_to A0 hp hl com F b n s hs hF').trans
        (micro A0 hl com F b (binv_run hp n s hs) (spent_of_zero hp n s hs) h hF)

end Sub
end BBB
