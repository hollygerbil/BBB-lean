import BBB.BLC
import BBB.Bits

/-!
# Writer and round body for the block layout
-/

set_option linter.unusedSectionVars false

namespace BBB
namespace BL

open Frag NProg

/-! ## Writing a fixed list, then walking home -/

def writeL (L : List Bool) (hL : 0 < L.length) : Frag (Fin L.length ⊕ Fin 3) Unit where
  δ
    | .inl i, _ => (L[i], decide (i.val + 1 < L.length),
        if h : i.val + 1 < L.length then .inl (.inl ⟨i.val + 1, h⟩) else .inl (.inr 0))
    | .inr 0, true => (true, false, .inl (.inr 0))
    | .inr 0, false => (false, false, .inl (.inr 1))
    | .inr 1, true => (true, false, .inl (.inr 0))
    | .inr 1, false => (false, true, .inl (.inr 2))
    | .inr 2, s => (s, true, .inr ())
  start := .inl ⟨0, hL⟩

theorem tapeL_take_succ (L : List Bool) (i : ℕ) (hi : i < L.length) :
    Function.update (tapeL (L.take i)) i L[i] = tapeL (L.take (i + 1)) := by
  have h1 : (L.take i).length = i := by simp; omega
  have := tapeL_update_mid (L.take i) [] false L[i]
  rw [show (L.take i ++ [false]) = L.take i ++ false :: [] from rfl] at this
  rw [← tapeL_snoc_false (L.take i), show (L.take i ++ [false]) = L.take i ++ false :: [] from rfl,
    show ((i : ℕ) : ℤ) = ((L.take i).length : ℤ) by rw [h1], this, List.take_add_one,
    List.getElem?_eq_getElem hi]
  rfl

theorem writeL_runs (vs : List ℕ) (hvs : vs ≠ []) (hL : 0 < (encL vs).length) :
    ∃ K, (writeL (encL vs) hL).Runs (writeL (encL vs) hL).start (fun _ => false) 0 K ()
      (tapeL (encL vs)) 0 := by
  set L := encL vs
  set A := writeL L hL
  have hL2 : 2 ≤ L.length := by
    obtain ⟨v, vs', rfl⟩ := List.exists_cons_of_ne_nil hvs
    simp [L]; omega
  -- writing phase
  have hw : ∀ i (hi : i < L.length), Reach A (.inl ⟨0, hL⟩) (fun _ => false) 0 i (.inl ⟨i, hi⟩)
      (tapeL (L.take i)) i := by
    intro i
    induction i with
    | zero =>
      intro hi
      have : (fun _ : ℤ => false) = tapeL (L.take 0) := by funext p; simp [tapeL]
      rw [this]; exact Reach.refl A _ _ _
    | succ i ih =>
      intro hi
      have r := ih (by omega)
      have r2 := Reach.step1 (A := A) (q := .inl ⟨i, by omega⟩) (t := tapeL (L.take i)) (h := i)
        (w := L[i]) (d := true) (q' := .inl ⟨i + 1, hi⟩) (by simp [A, writeL, hi])
      rw [tapeL_take_succ L i (by omega), moveHead_true] at r2
      have := r.trans r2
      rwa [show (↑i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; ring] at this
  have r1 := hw (L.length - 1) (by omega)
  have r2 := Reach.step1 (A := A) (q := .inl ⟨L.length - 1, by omega⟩)
    (t := tapeL (L.take (L.length - 1))) (h := ((L.length - 1 : ℕ) : ℤ))
    (w := L[L.length - 1]) (d := false) (q' := .inr 0) (by simp [A, writeL]; omega)
  rw [tapeL_take_succ L _ (by omega), show L.length - 1 + 1 = L.length by omega, List.take_length,
    moveHead_false] at r2
  obtain ⟨K, hK⟩ := runs_home (A := A) (.inr 0) (.inr 1) (.inr 2) () rfl rfl rfl rfl rfl L
    (chain_encL' _) (encL_head _ hvs) (L.length - 2) (by omega) (by
      rcases Nat.lt_or_ge 2 L.length with h | h
      · right; omega
      · left; rw [show L.length - 2 = 0 by omega]; exact encL_head _ hvs)
  exact ⟨_, (r1.trans r2).runs' hK rfl (by omega)⟩

/-! ## Round body: program, flag test, flag decrement -/

def clrBodyB (lay : List ℕ) (P : NProg) (f : ℕ) :
    Frag (St lay P ⊕ (TestS (lay.idxOf f) ⊕ (DecS (lay.idxOf f) ⊕ DecS (lay.idxOf f)))) Bool :=
  Frag.wire (compile lay P)
    (Frag.wire (testB (lay.idxOf f))
      (Frag.wire ((decB (lay.idxOf f)).mapExit fun _ => false)
        ((decB (lay.idxOf f)).mapExit fun _ => true) .inr)
      fun b => if b then .inl (.inr (decB _).start) else .inl (.inl (decB _).start))
    fun _ => .inl (.inl (testB _).start)

theorem clrBodyB_runs {lay : List ℕ} (hnd : lay.Nodup) {P : NProg} (hP : InLay lay P) {f : ℕ}
    (hf : f ∈ lay) {r r' : ℕ → ℕ} (he : P.Eval r r') :
    ∃ K, (clrBodyB lay P f).Runs (clrBodyB lay P f).start (encT lay r) 0 K (decide (0 < r' f))
      (encT lay (Function.update r' f (r' f - 1))) 0 := by
  obtain ⟨K1, h1⟩ := compile_correct hnd he hP
  obtain ⟨K2, h2⟩ := testB_runs ((lay.take (lay.idxOf f)).map r')
    ((lay.drop (lay.idxOf f + 1)).map r') (r' f)
  rw [pre_len hf, ← lay_split' hnd hf r'] at h2
  obtain ⟨K3, h3⟩ := decB_runs ((lay.take (lay.idxOf f)).map r')
    ((lay.drop (lay.idxOf f + 1)).map r') (r' f)
  rw [pre_len hf, ← lay_split' hnd hf r', ← lay_split hnd hf r'] at h3
  refine ⟨K1 + (K2 + K3), Frag.Runs.wire_through _ _ _ h1 rfl ?_⟩
  cases hb : decide (0 < r' f)
  · rw [hb] at h2
    exact Frag.Runs.wire_through _ _ _ h2 rfl
      (Frag.Runs.wire_out _ _ _ (h3.mapExit fun _ => false) rfl)
  · rw [hb] at h2
    exact Frag.Runs.wire_through _ _ _ h2 rfl
      (Frag.Runs.wire_right _ _ _ (h3.mapExit fun _ => true))

/-! ## Layout membership from register bounds -/

theorem inLay_of_bounded {lay : List ℕ} {R : ℕ} (hR : ∀ i < R, i ∈ lay) :
    ∀ {p : NProg}, p.Bounded R → InLay lay p
  | .inc i, h => hR i h
  | .dec i, h => hR i h
  | .seq _p _q, h => ⟨inLay_of_bounded hR h.1, inLay_of_bounded hR h.2⟩
  | .loop i _b, h => ⟨hR i h.1, inLay_of_bounded hR h.2⟩

end BL
end BBB
