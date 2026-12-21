import BBB.SubPh3
import BBB.SubExh

/-!
# sub100: the machine runs the guest

Designed by Claude (Anthropic) under Alon Yuval's direction.

`CurB ... s`: the cursor configuration of the guest state `s` (program `p`, `F` fuel pairs at the
start of the run, `1 + app - |D|` dead pairs, `F - app` fuel pairs left).
`run_halt`: a run that halts with `r ≤ F` appends ends at the next code start.
`run_exh`: a run that exhausts ends, after the rollback, at the next code start.
-/

namespace BBB
namespace Sub

open V2

def CurB (A0 : List Pr) (j : ℕ) (p com : List Bool) (F : ℕ) (b : ℤ) (s : BS) : GCfg (Fin 74) :=
  CurC A0 j (p.take s.pc) (p.drop s.pc) (Rr com (1 + s.app - s.D.length) s.D (F - s.app)) b

theorem split1 {p : List Bool} {pc : ℕ} (h : pc < p.length) :
    p.drop pc = p.getD pc false :: p.drop (pc + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h]

theorem take1 {p : List Bool} {pc : ℕ} (h : pc < p.length) :
    p.take (pc + 1) = p.take pc ++ [p.getD pc false] := by
  rw [List.take_succ, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]; rfl

theorem Nx_eq (A0 : List Pr) (j : ℕ) (p : List Bool) (q : ℕ) (hq : q ≤ p.length)
    (Rt : List Pr) (b : ℤ) :
    Nx A0 j (p.take q) (p.drop q) Rt b = CurC A0 j (p.take (nx p q)) (p.drop (nx p q)) Rt b := by
  unfold Nx nx
  by_cases h : q < p.length
  · rw [if_neg (by simp; omega), if_pos h]
  · have : q = p.length := by omega
    subst this
    rw [if_pos (by simp), if_neg h]; simp

theorem last_true {p : List Bool} (hl : p.getLast? = some false) {pc : ℕ} (h : pc < p.length)
    (hc : p.getD pc false = true) : pc + 1 < p.length := by
  by_contra hn
  have e : pc = p.length - 1 := by omega
  have : p.getLast? = some (p.getD pc false) := by
    rw [List.getLast?_eq_getElem?, ← e, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
  rw [this, hc] at hl; simp at hl

theorem take2 {p : List Bool} {pc : ℕ} (h : pc + 1 < p.length) :
    p.take (pc + 2) = p.take pc ++ [p.getD pc false, p.getD (pc + 1) false] := by
  rw [show pc + 2 = (pc + 1) + 1 by omega, take1 h, take1 (by omega)]; simp

/-- One guest command. -/
theorem micro (A0 : List Pr) (j : ℕ) {p : List Bool} (hl : p.getLast? = some false)
    (com : List Bool) (hcom : com = [] ∨ com.head? = some false) (F : ℕ) (b : ℤ) {s s' : BS} (hi : BInv p s) (h : bstep p s = some s')
    (hF : s'.app ≤ F) : Rq (CurB A0 j p com F b s) (CurB A0 j p com F b s') := by
  obtain ⟨pc, D, app⟩ := s
  obtain ⟨i1, i2, i3⟩ := hi
  simp only at i1 i2 i3
  have hp : p = p.take pc ++ p.drop pc := (List.take_append_drop _ _).symm
  unfold CurB
  rcases hc : p.getD pc false with _ | _
  · -- delete
    unfold bstep at h; simp only [hc] at h
    rcases D with _ | ⟨x, _ | ⟨y, D⟩⟩ <;> simp at h
    subst h
    simp only [List.length_cons] at i3 ⊢
    rw [split1 i1, hc, ← Nx_eq A0 j p (pc + 1) (by omega), take1 i1, hc,
      show 1 + app - (D.length + 1) = (1 + app - (D.length + 1 + 1)) + 1 by omega]
    exact mDel A0 j (p.take pc) (p.drop (pc + 1)) (by
      rw [show p.take pc ++ false :: p.drop (pc + 1) = p from by
        rw [← hc, ← split1 i1, ← hp]]; exact hl)
      com hcom _ x y D (F - app) b
  · -- 1x
    have h1 := last_true hl i1 hc
    unfold bstep at h; simp only [hc] at h
    rcases D with _ | ⟨x, D⟩
    · simp at h
    have hp2 : p.drop pc = true :: p.getD (pc + 1) false :: p.drop (pc + 2) := by
      rw [split1 i1, hc, split1 h1]
    have hpl : (p.take pc ++ true :: p.getD (pc + 1) false :: p.drop (pc + 2)).getLast? =
        some false := by rw [← hp2, ← hp]; exact hl
    cases x <;> simp at h <;> subst h
    · -- front 0
      simp only [List.length_cons] at i3 ⊢
      rw [hp2, ← Nx_eq A0 j p (pc + 2) (by omega), take2 h1, hc]
      exact mSkip A0 j (p.take pc) (p.drop (pc + 2)) _ hpl com hcom _ D (F - app) b
    · -- front 1: append
      simp only [List.length_cons, List.length_append, List.length_nil] at i3 hF ⊢
      rw [hp2, ← Nx_eq A0 j p (pc + 2) (by omega), take2 h1, hc,
        show F - app = (F - (app + 1)) + 1 by omega,
        show 1 + (app + 1) - (D.length + 1 + 1) = 1 + app - (D.length + 1) by omega]
      exact mApp A0 j (p.take pc) (p.drop (pc + 2)) _ hpl com hcom _ D (F - (app + 1)) b

/-- The guest run up to step `n`. -/
theorem run_to (A0 : List Pr) (j : ℕ) {p : List Bool} (hp : p ≠ []) (hl : p.getLast? = some false)
    (com : List Bool) (hcom : com = [] ∨ com.head? = some false) (F : ℕ) (b : ℤ) :
    ∀ n s, bN p n = some s → s.app ≤ F → Rq (CurB A0 j p com F b bs0) (CurB A0 j p com F b s)
  | 0, s, h, _ => by
    simp [bN, bRun] at h; subst h; exact Rq.refl _
  | n + 1, s', h, hF => by
    rw [bN_succ] at h
    rcases hs : bN p n with _ | s
    · simp [hs] at h
    · simp only [hs, Option.bind_some] at h
      have f := bstep_facts h
      have hF' : s.app ≤ F := by rcases f.2.2.2.1 with e | ⟨e, -⟩ <;> omega
      exact (run_to A0 j hp hl com hcom F b n s hs hF').trans
        (micro A0 j hl com hcom F b (binv_run hp n s hs) h hF)

end Sub
end BBB
