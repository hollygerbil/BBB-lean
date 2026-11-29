import BBB.CM
import BBB.NProg

/-!
# Block layout: registers as contiguous unary blocks

The tape holds the blocks `1^(v+1) 0` of the register values in a fixed layout order,
starting at cell 0, blank elsewhere. Reaching the block at layout position `p` costs `p`
states (one per separator); increment inserts a `1` (shift right), decrement deletes one
(shift left with look-ahead). Every operation returns the head to cell 0.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BBB
namespace BL

open Frag

/-! ## Lists on the tape -/

def blk (v : ℕ) : List Bool := List.replicate (v + 1) true ++ [false]

def encL (vs : List ℕ) : List Bool := (vs.map blk).flatten

@[simp] theorem encL_nil : encL [] = [] := rfl
@[simp] theorem encL_cons (v : ℕ) (vs : List ℕ) : encL (v :: vs) = blk v ++ encL vs := by
  simp [encL]
theorem encL_append (as bs : List ℕ) : encL (as ++ bs) = encL as ++ encL bs := by
  simp [encL]

@[simp] theorem blk_length (v : ℕ) : (blk v).length = v + 2 := by simp [blk]

/-- The tape holding list `L` from cell 0, blank elsewhere. -/
def tapeL (L : List Bool) (p : ℤ) : Bool := if 0 ≤ p then L.getD p.toNat false else false

/-- `t` holds list `L` at cells `x, x+1, …`. -/
def Place (t : ℤ → Bool) (x : ℤ) (L : List Bool) : Prop := ∀ i < L.length, t (x + i) = L.getD i false

@[simp] theorem moveHead_true (h : ℤ) : moveHead true h = h + 1 := rfl
@[simp] theorem moveHead_false (h : ℤ) : moveHead false h = h - 1 := rfl

theorem Place.append {t : ℤ → Bool} {x : ℤ} {A B : List Bool} :
    Place t x (A ++ B) ↔ Place t x A ∧ Place t (x + A.length) B := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getD_append _ _ _ _ hi] at this
    · have := h (A.length + i) (by simp; omega)
      rw [List.getD_append_right _ _ _ _ (by omega), show A.length + i - A.length = i by omega] at this
      simpa [add_assoc] using this
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_or_ge i A.length with h | h
    · rw [List.getD_append _ _ _ _ h]; exact h1 i h
    · obtain ⟨j, rfl⟩ : ∃ j, i = A.length + j := ⟨i - A.length, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), show A.length + j - A.length = j by omega]
      have := h2 j (by simp at hi; omega)
      simpa [add_assoc] using this

theorem Place.cons {t : ℤ → Bool} {x : ℤ} {b : Bool} {L : List Bool} :
    Place t x (b :: L) ↔ t x = b ∧ Place t (x + 1) L := by
  have := Place.append (t := t) (x := x) (A := [b]) (B := L)
  simp only [List.singleton_append, List.length_singleton, Nat.cast_one] at this
  rw [this]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by simpa using h1 0 (by simp), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, h2⟩
    obtain rfl : i = 0 := by simp at hi; omega
    simpa using h1

theorem Place.replicate {t : ℤ → Bool} {x : ℤ} {b : Bool} {n : ℕ} :
    Place t x (List.replicate n b) ↔ ∀ i < n, t (x + i) = b := by
  simp only [Place, List.length_replicate]
  constructor
  · intro h i hi; rw [h i hi, List.getD_replicate _ hi]
  · intro h i hi; rw [h i hi, List.getD_replicate _ hi]

theorem place_tapeL (L : List Bool) : Place (tapeL L) 0 L := fun i hi => by
  simp [tapeL]

theorem tapeL_blank (L : List Bool) {p : ℤ} (hp : p < 0 ∨ L.length ≤ p) : tapeL L p = false := by
  unfold tapeL
  split_ifs with h
  · rcases hp with hp | hp
    · omega
    · simp [List.getD_eq_getElem?_getD, show L.length ≤ p.toNat by omega]
  · rfl

/-! ## Partial runs -/

variable {Λ E : Type}

/-- Reach internal state `q'` after exactly `k` steps without exiting. -/
def Reach (A : Frag Λ E) (q : Λ) (t : ℤ → Bool) (h : ℤ) (k : ℕ) (q' : Λ) (t' : ℤ → Bool)
    (h' : ℤ) : Prop :=
  A.step^[k] ⟨.inl q, t, h⟩ = ⟨.inl q', t', h'⟩ ∧
    ∀ j < k, (A.step^[j] ⟨.inl q, t, h⟩).state.isLeft = true

theorem Reach.refl (A : Frag Λ E) (q : Λ) (t : ℤ → Bool) (h : ℤ) : Reach A q t h 0 q t h :=
  ⟨rfl, fun j hj => absurd hj (by omega)⟩

theorem Reach.step1 {A : Frag Λ E} {q q' : Λ} {t : ℤ → Bool} {h : ℤ} {w d : Bool}
    (hδ : A.δ q (t h) = (w, d, .inl q')) :
    Reach A q t h 1 q' (Function.update t h w) (moveHead d h) :=
  ⟨by simp [step, hδ], fun j hj => by obtain rfl : j = 0 := by omega
                                      rfl⟩

theorem Reach.trans {A : Frag Λ E} {q1 q2 q3 : Λ} {t1 t2 t3 : ℤ → Bool} {h1 h2 h3 : ℤ}
    {k1 k2 : ℕ} (r1 : Reach A q1 t1 h1 k1 q2 t2 h2) (r2 : Reach A q2 t2 h2 k2 q3 t3 h3) :
    Reach A q1 t1 h1 (k1 + k2) q3 t3 h3 := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [show k1 + k2 = k2 + k1 by omega, Function.iterate_add_apply, r1.1]; exact r2.1
  · by_cases hjk : j < k1
    · exact r1.2 j hjk
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + k1 := ⟨j - k1, by omega⟩
      rw [Function.iterate_add_apply, r1.1]
      exact r2.2 i (by omega)

theorem Reach.runs {A : Frag Λ E} {q q' : Λ} {t t1 t2 : ℤ → Bool} {h h1 h2 : ℤ} {k1 k2 : ℕ}
    {e : E} (r : Reach A q t h k1 q' t1 h1) (hr : A.Runs q' t1 h1 k2 e t2 h2) :
    A.Runs q t h (k1 + k2) e t2 h2 :=
  Runs.prepend r.1 r.2 hr

/-- Exit after one step. -/
theorem runs_one {A : Frag Λ E} {q : Λ} {t : ℤ → Bool} {h : ℤ} {w d : Bool} {e : E}
    (hδ : A.δ q (t h) = (w, d, .inr e)) :
    A.Runs q t h 1 e (Function.update t h w) (moveHead d h) := Runs.one hδ

/-- A state that skips `true` cells to the right (unchanged). -/
theorem reach_skip {A : Frag Λ E} {q : Λ} (hq : A.δ q true = (true, true, .inl q)) :
    ∀ (m : ℕ) (t : ℤ → Bool) (x : ℤ), (∀ i < m, t (x + i) = true) → Reach A q t x m q t (x + m)
  | 0, t, x, _ => by simpa using Reach.refl A q t x
  | m + 1, t, x, h => by
    have h0 : t x = true := by simpa using h 0 (by omega)
    have r1 := Reach.step1 (A := A) (q := q) (t := t) (h := x) (by rw [h0]; exact hq)
    rw [show Function.update t x true = t by rw [← h0]; exact Function.update_eq_self _ _] at r1
    have r2 := reach_skip hq m t (x + 1) fun i hi => by
      have := h (i + 1) (by omega); push_cast at this; rwa [add_assoc, add_comm (1 : ℤ)]
    have := r1.trans r2
    try simp only [moveHead_true] at this
    rwa [show 1 + m = m + 1 by omega, show x + 1 + (m : ℤ) = x + ((m + 1 : ℕ) : ℤ) by push_cast; ring]
      at this

/-- A state that skips `true` cells to the left (unchanged). -/
theorem reach_skipL {A : Frag Λ E} {q : Λ} (hq : A.δ q true = (true, false, .inl q)) :
    ∀ (m : ℕ) (t : ℤ → Bool) (x : ℤ), (∀ i < m, t (x - i) = true) → Reach A q t x m q t (x - m)
  | 0, t, x, _ => by simpa using Reach.refl A q t x
  | m + 1, t, x, h => by
    have h0 : t x = true := by simpa using h 0 (by omega)
    have r1 := Reach.step1 (A := A) (q := q) (t := t) (h := x) (by rw [h0]; exact hq)
    rw [show Function.update t x true = t by rw [← h0]; exact Function.update_eq_self _ _] at r1
    have r2 := reach_skipL hq m t (x - 1) fun i hi => by
      have := h (i + 1) (by omega); push_cast at this; rwa [sub_sub, add_comm (1 : ℤ)]
    have := r1.trans r2
    try simp only [moveHead_false] at this
    rwa [show 1 + m = m + 1 by omega, show x - 1 - (m : ℤ) = x - ((m + 1 : ℕ) : ℤ) by push_cast; ring]
      at this

/-! ## Tape updates on lists -/

theorem tapeL_update_mid (F W : List Bool) (s c : Bool) :
    Function.update (tapeL (F ++ s :: W)) F.length c = tapeL (F ++ c :: W) := by
  funext p
  simp only [Function.update_apply, tapeL]
  by_cases hp : p = F.length
  · subst hp; simp [List.getD_append_right]
  · rw [ite_eq_right hp]
    split_ifs with h0
    · rcases Nat.lt_or_ge p.toNat F.length with h | h
      · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ h]
      · rw [List.getD_append_right _ _ _ _ h, List.getD_append_right _ _ _ _ h]
        have : p.toNat - F.length ≠ 0 := by omega
        obtain ⟨j, hj⟩ : ∃ j, p.toNat - F.length = j + 1 := ⟨p.toNat - F.length - 1, by omega⟩
        rw [hj]; rfl
    · rfl

theorem tapeL_snoc_false (F : List Bool) : tapeL (F ++ [false]) = tapeL F := by
  funext p
  simp only [tapeL]
  split_ifs with h0
  · rcases Nat.lt_or_ge p.toNat F.length with h | h
    · rw [List.getD_append _ _ _ _ h]
    · rw [List.getD_append_right _ _ _ _ h]
      simp only [List.getD_eq_getElem?_getD]
      rcases Nat.eq_or_lt_of_le h with e | e
      · rw [← e]; simp [show F.length ≤ p.toNat by omega]
      · simp [show [false].length ≤ p.toNat - F.length by simp; omega,
          show F.length ≤ p.toNat by omega]
  · rfl

theorem tapeL_update_end (F : List Bool) : Function.update (tapeL F) F.length false = tapeL F := by
  rw [← tapeL_snoc_false F, show (F ++ [false]) = F ++ false :: [] from rfl]
  have := tapeL_update_mid F [] false false
  rw [this]

theorem tapeL_at (F W : List Bool) (s : Bool) : tapeL (F ++ s :: W) F.length = s := by
  simp [tapeL, List.getD_append_right]

theorem tapeL_len (F : List Bool) : tapeL F F.length = false :=
  tapeL_blank F (Or.inr le_rfl)

theorem tapeL_rep (P W : List Bool) (m : ℕ) (b : Bool) {i : ℕ} (hi : i < m) :
    tapeL (P ++ (List.replicate m b ++ W)) ((P.length : ℤ) + i) = b := by
  simp only [tapeL, show (0 : ℤ) ≤ (P.length : ℤ) + i by positivity, ite_true]
  rw [show ((P.length : ℤ) + i).toNat = P.length + i by omega,
    List.getD_append_right _ _ _ _ (by omega), show P.length + i - P.length = i by omega,
    List.getD_append _ _ _ _ (by simpa using hi), List.getD_replicate _ hi]

theorem tapeL_at' (F W : List Bool) (s : Bool) {x : ℤ} (hx : x = F.length) :
    tapeL (F ++ s :: W) x = s := by subst hx; exact tapeL_at F W s

/-! ## Passing blocks -/

theorem reach_blocks {A : Frag Λ E} (nv : ℕ → Λ)
    (h1 : ∀ j, A.δ (nv j) true = (true, true, .inl (nv j)))
    (h0 : ∀ j, A.δ (nv j) false = (false, true, .inl (nv (j + 1)))) :
    ∀ (pre : List ℕ) (P R : List Bool) (j : ℕ),
      Reach A (nv j) (tapeL (P ++ (encL pre ++ R))) P.length (encL pre).length
        (nv (j + pre.length)) (tapeL (P ++ (encL pre ++ R))) (P.length + (encL pre).length)
  | [], P, R, j => by simpa using Reach.refl A (nv j) _ _
  | v :: pre, P, R, j => by
    have eT : P ++ (encL (v :: pre) ++ R) =
        P ++ (List.replicate (v + 1) true ++ false :: (encL pre ++ R)) := by
      simp [blk]
    rw [eT]
    set T := tapeL (P ++ (List.replicate (v + 1) true ++ false :: (encL pre ++ R)))
    have r1 := reach_skip (h1 j) (v + 1) T P.length (fun i hi => tapeL_rep _ _ _ _ hi)
    have hz : T ((P.length : ℤ) + (v + 1 : ℕ)) = false := by
      have := tapeL_at' (P ++ List.replicate (v + 1) true) (encL pre ++ R) false
        (x := (P.length : ℤ) + (v + 1 : ℕ)) (by simp)
      simpa [T, List.append_assoc] using this
    have r2 := Reach.step1 (A := A) (q := nv j) (t := T) (h := (P.length : ℤ) + (v + 1 : ℕ))
      (by rw [hz]; exact h0 j)
    rw [show Function.update T ((P.length : ℤ) + (v + 1 : ℕ)) false = T by
      rw [← hz]; exact Function.update_eq_self _ _] at r2
    have r3 := reach_blocks nv h1 h0 pre (P ++ blk v) R (j + 1)
    have eT2 : P ++ blk v ++ (encL pre ++ R) =
        P ++ (List.replicate (v + 1) true ++ false :: (encL pre ++ R)) := by simp [blk]
    rw [eT2, show (((P ++ blk v).length : ℕ) : ℤ) = moveHead true ((P.length : ℤ) + (v + 1 : ℕ)) by
      simp [blk]; ring] at r3
    have := (r1.trans r2).trans r3
    have e1 : v + 1 + 1 + (encL pre).length = (encL (v :: pre)).length := by simp
    have e2 : j + 1 + pre.length = j + (v :: pre).length := by simp; omega
    have e3 : moveHead true ((P.length : ℤ) + (v + 1 : ℕ)) + (encL pre).length =
        P.length + (encL (v :: pre)).length := by simp; ring
    rw [e1, e2, e3] at this
    exact this

/-! ## No two adjacent blanks -/

abbrev OrR (a b : Bool) : Prop := (a || b) = true

theorem chain_encL : ∀ (vs : List ℕ) (c : Bool), List.IsChain OrR (c :: encL vs)
  | [], c => List.isChain_singleton c
  | v :: vs, c => by
    have ih := chain_encL vs false
    simp only [encL_cons, blk, List.replicate_succ, List.cons_append, List.append_assoc,
      List.singleton_append]
    refine List.IsChain.cons_cons (by simp [OrR]) ?_
    induction v with
    | zero => exact List.IsChain.cons_cons (by simp [OrR]) ih
    | succ v ihv =>
      simp only [List.replicate_succ, List.cons_append]
      exact List.IsChain.cons_cons (by simp [OrR]) ihv

theorem chain_pair {D : List Bool} (h : List.IsChain OrR D) :
    ∀ i, i + 1 < D.length → (D.getD i false || D.getD (i + 1) false) = true := by
  induction D with
  | nil => intro i hi; simp at hi
  | cons a D ih =>
    intro i hi
    rcases i with _ | i
    · cases D with
      | nil => simp at hi
      | cons b D => simpa using (List.isChain_cons_cons.mp h).1
    · simp only [List.getD_cons_succ]
      exact ih h.tail i (by simp at hi; omega)

/-! ## Insertion: carry to the right -/

theorem reach_carry {A : Frag Λ E} (C : Bool → Λ)
    (hC : ∀ c s, (c || s) = true → A.δ (C c) s = (c, true, .inl (C s))) :
    ∀ (W F : List Bool) (c : Bool), List.IsChain OrR (c :: W) →
      Reach A (C c) (tapeL (F ++ W)) F.length W.length (C ((c :: W).getLast (by simp)))
        (tapeL (F ++ (c :: W).dropLast)) (F.length + W.length)
  | [], F, c, _ => by simpa using Reach.refl A (C c) _ _
  | s :: W, F, c, hch => by
    obtain ⟨hcs, hch'⟩ := List.isChain_cons_cons.mp hch
    have r1 := Reach.step1 (A := A) (q := C c) (t := tapeL (F ++ s :: W)) (h := F.length)
      (by rw [tapeL_at]; exact hC c s hcs)
    rw [tapeL_update_mid, moveHead_true] at r1
    have r2 := reach_carry C hC W (F ++ [c]) s hch'
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton, Nat.cast_add, Nat.cast_one] at r2
    have := r1.trans r2
    simp only [List.getLast_cons_cons, List.dropLast_cons₂]
    have e1 : (s :: W).length = 1 + W.length := by simp; omega
    have e2 : (F.length : ℤ) + ((s :: W).length : ℕ) = F.length + 1 + W.length := by simp; ring
    rw [e1, show (F.length : ℤ) + ((1 + W.length : ℕ) : ℤ) = F.length + 1 + W.length by push_cast; ring]
    exact this

theorem getLast_encL : ∀ (vs : List ℕ) (h : encL vs ≠ []), (encL vs).getLast h = false
  | [], h => absurd rfl h
  | v :: vs, h => by
    simp only [encL_cons]
    by_cases hv : encL vs = []
    · simp only [hv, List.append_nil, blk]; simp
    · rw [List.getLast_append, dite_eq_right (by simpa using hv)]; exact getLast_encL vs hv

theorem tapeL_dropLast_false (F : List Bool) (vs : List ℕ) :
    tapeL (F ++ (false :: encL vs).dropLast) = tapeL (F ++ false :: encL vs) := by
  have hl : (false :: encL vs).getLast (by simp) = false := by
    by_cases hv : encL vs = []
    · simp [hv]
    · rw [List.getLast_cons hv]; exact getLast_encL vs hv
  conv_rhs => rw [← List.dropLast_append_getLast (l := false :: encL vs) (by simp), hl,
    ← List.append_assoc, tapeL_snoc_false]

/-! ## Walking home -/

theorem runs_home {A : Frag Λ E} (h1 h2 h3 : Λ) (e : E)
    (d1t : A.δ h1 true = (true, false, .inl h1)) (d1f : A.δ h1 false = (false, false, .inl h2))
    (d2t : A.δ h2 true = (true, false, .inl h1)) (d2f : A.δ h2 false = (false, true, .inl h3))
    (d3 : A.δ h3 false = (false, true, .inr e)) (D : List Bool) (hch : List.IsChain OrR D)
    (h0 : D.getD 0 false = true) :
    ∀ (y : ℕ), y < D.length → (D.getD y false = true ∨ 0 < y) →
      ∃ K, A.Runs h1 (tapeL D) y K e (tapeL D) 0 := by
  have hneg : ∀ p : ℤ, p < 0 → tapeL D p = false := fun p hp => tapeL_blank D (Or.inl hp)
  -- from position -1 in state h1
  have hm1 : ∃ K, A.Runs h1 (tapeL D) (-1) K e (tapeL D) 0 := by
    have r1 := Reach.step1 (A := A) (q := h1) (t := tapeL D) (h := -1)
      (by rw [hneg _ (by omega)]; exact d1f)
    rw [show Function.update (tapeL D) (-1) false = tapeL D by
      rw [← hneg (-1) (by omega)]; exact Function.update_eq_self _ _] at r1
    have r2 := Reach.step1 (A := A) (q := h2) (t := tapeL D) (h := -2)
      (by rw [hneg _ (by omega)]; exact d2f)
    rw [show Function.update (tapeL D) (-2) false = tapeL D by
      rw [← hneg (-2) (by omega)]; exact Function.update_eq_self _ _] at r2
    have r3 := runs_one (A := A) (q := h3) (t := tapeL D) (h := -1)
      (by rw [hneg _ (by omega)]; exact d3)
    rw [show Function.update (tapeL D) (-1) false = tapeL D by
      rw [← hneg (-1) (by omega)]; exact Function.update_eq_self _ _] at r3
    simp only [moveHead_false, moveHead_true] at r1 r2 r3
    norm_num at r1 r2 r3
    exact ⟨_, (r1.trans r2).runs r3⟩
  have hval : ∀ y : ℕ, tapeL D y = D.getD y false := fun y => by simp [tapeL]
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hy hok
    by_cases hv : D.getD y false = true
    · have r1 := Reach.step1 (A := A) (q := h1) (t := tapeL D) (h := y)
        (by rw [hval, hv]; exact d1t)
      rw [show Function.update (tapeL D) y true = tapeL D by
        rw [← hv, ← hval]; exact Function.update_eq_self _ _, moveHead_false] at r1
      rcases y with _ | y
      · obtain ⟨K, hK⟩ := hm1; exact ⟨_, r1.runs (by simpa using hK)⟩
      · obtain ⟨K, hK⟩ := ih y (by omega) (by omega) (by
          rcases y with _ | y
          · left; exact h0
          · right; omega)
        exact ⟨_, r1.runs (by push_cast at hK ⊢; simpa using hK)⟩
    · have hy0 : 0 < y := by rcases hok with h | h; exact absurd h hv; exact h
      have hf : D.getD y false = false := by simpa using hv
      obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      have hp := chain_pair hch y (by omega)
      rw [hf, Bool.or_false] at hp
      have r1 := Reach.step1 (A := A) (q := h1) (t := tapeL D) (h := ((y + 1 : ℕ) : ℤ))
        (by rw [hval, hf]; exact d1f)
      rw [show Function.update (tapeL D) ((y + 1 : ℕ) : ℤ) false = tapeL D by
        rw [← hf, ← hval]; exact Function.update_eq_self _ _, moveHead_false] at r1
      have r2 := Reach.step1 (A := A) (q := h2) (t := tapeL D) (h := (y : ℤ))
        (by rw [hval, hp]; exact d2t)
      rw [show Function.update (tapeL D) (y : ℤ) true = tapeL D by
        rw [← hp, ← hval]; exact Function.update_eq_self _ _, moveHead_false] at r2
      have r12 := r1.trans (by push_cast at r2 ⊢; simpa using r2)
      rcases y with _ | y
      · obtain ⟨K, hK⟩ := hm1; exact ⟨_, r12.runs (by simpa using hK)⟩
      · obtain ⟨K, hK⟩ := ih y (by omega) (by omega) (by
          rcases y with _ | y
          · left; exact h0
          · right; omega)
        exact ⟨_, r12.runs (by push_cast at hK ⊢; simpa using hK)⟩

/-! ## Deletion: shift left with look-ahead -/

section del
variable {A : Frag Λ E} (Dst Ee Wt Wf X Y Z h1 : Λ)
  (dD : ∀ s, A.δ Dst s = (s, true, .inl Ee))
  (dEt : A.δ Ee true = (true, false, .inl Wt)) (dEf : A.δ Ee false = (false, false, .inl Wf))
  (dWt : ∀ s, A.δ Wt s = (true, true, .inl Dst)) (dWf : ∀ s, A.δ Wf s = (false, true, .inl X))
  (dX : ∀ s, A.δ X s = (s, true, .inl Y))
  (dYt : A.δ Y true = (true, false, .inl Wt)) (dYf : A.δ Y false = (false, false, .inl Z))
  (dZ : ∀ s, A.δ Z s = (s, false, .inl h1))
include dD dEt dEf dWt dWf dX dYt dYf dZ

theorem reach_del : ∀ (W F : List Bool) (j b : Bool), List.IsChain OrR (j :: W) →
    (b = true → j = false) → (b = true ∨ W ≠ []) → (∀ h : W ≠ [], W.getLast h = false) →
    ∃ k, Reach A (if b then Y else Ee) (tapeL (F ++ j :: W)) (F.length + 1) k h1
      (tapeL (F ++ W)) ((F.length + W.length : ℕ) - 1)
  | [], F, j, b, _, hbj, hne, _ => by
    have hb : b = true := by simpa using hne
    have hj := hbj hb
    subst hb hj
    simp only [ite_true]
    have e1 : tapeL (F ++ [false]) ((F.length : ℤ) + 1) = false :=
      tapeL_blank _ (Or.inr (by simp))
    have r1 := Reach.step1 (A := A) (q := Y) (t := tapeL (F ++ [false])) (h := F.length + 1)
      (by rw [e1]; exact dYf)
    rw [show ((F.length : ℤ) + 1) = ((F ++ [false]).length : ℕ) by simp, tapeL_update_end,
      moveHead_false] at r1
    have r2 := Reach.step1 (A := A) (q := Z) (t := tapeL (F ++ [false])) (h := F.length)
      (by rw [show (F ++ [false]) = F ++ false :: [] from rfl, tapeL_at]; exact dZ false)
    rw [show (F ++ [false]) = F ++ false :: [] from rfl, tapeL_update_mid, moveHead_false] at r2
    rw [show ((F ++ [false]).length : ℤ) - 1 = F.length by simp] at r1
    rw [show ((F ++ [false]).length : ℤ) = F.length + 1 by simp] at r1
    rw [show (F ++ false :: []) = F ++ [false] from rfl] at r2
    refine ⟨2, ?_⟩
    simp only [List.append_nil, List.length_nil, add_zero]
    rw [show tapeL F = tapeL (F ++ [false]) from (tapeL_snoc_false F).symm]
    exact r1.trans r2
  | s :: W, F, j, b, hch, hbj, _, hlast => by
    obtain ⟨hjs, hch'⟩ := List.isChain_cons_cons.mp hch
    have hs : tapeL (F ++ j :: s :: W) ((F.length : ℤ) + 1) = s := by
      have := tapeL_at (F ++ [j]) W s
      simpa using this
    cases s with
    | true =>
      have hW : W ≠ [] := by
        intro h; subst h; simpa using hlast (by simp)
      have r1 := Reach.step1 (A := A) (q := if b then Y else Ee) (t := tapeL (F ++ j :: true :: W))
        (h := F.length + 1) (w := true) (d := false) (q' := Wt)
        (by rw [hs]; cases b <;> simp [dEt, dYt])
      rw [Function.update_eq_self_iff.mpr hs.symm,
        moveHead_false, add_sub_cancel_right] at r1
      have r2 := Reach.step1 (A := A) (q := Wt) (t := tapeL (F ++ j :: true :: W)) (h := F.length)
        (dWt _)
      rw [tapeL_update_mid, moveHead_true] at r2
      have r3 := Reach.step1 (A := A) (q := Dst) (t := tapeL (F ++ true :: true :: W))
        (h := F.length + 1) (dD _)
      rw [Function.update_eq_self, moveHead_true] at r3
      obtain ⟨k, r4⟩ := reach_del W (F ++ [true]) true false hch' (by simp) (Or.inr hW)
        (fun h => by rw [← hlast (by simp)]; simp [List.getLast_cons h])
      simp only [Bool.false_eq_true, ite_false, List.append_assoc, List.singleton_append,
        List.length_append, List.length_singleton] at r4
      have r4' : Reach A Ee (tapeL (F ++ true :: true :: W)) ((F.length : ℤ) + 1 + 1) k h1
          (tapeL (F ++ true :: W)) (((F.length + (true :: W).length : ℕ) : ℤ) - 1) := by
        convert r4 using 2 <;> simp <;> ring
      exact ⟨_, ((r1.trans r2).trans r3).trans r4'⟩
    | false =>
      have hb : b = false := by
        rcases b with _ | _
        · rfl
        · have := hbj rfl; subst this; simp [OrR] at hjs
      subst hb
      have r1 := Reach.step1 (A := A) (q := Ee) (t := tapeL (F ++ j :: false :: W))
        (h := F.length + 1) (by rw [hs]; exact dEf)
      rw [Function.update_eq_self_iff.mpr hs.symm,
        moveHead_false, add_sub_cancel_right] at r1
      have r2 := Reach.step1 (A := A) (q := Wf) (t := tapeL (F ++ j :: false :: W)) (h := F.length)
        (dWf _)
      rw [tapeL_update_mid, moveHead_true] at r2
      have r3 := Reach.step1 (A := A) (q := X) (t := tapeL (F ++ false :: false :: W))
        (h := F.length + 1) (dX _)
      rw [Function.update_eq_self, moveHead_true] at r3
      obtain ⟨k, r4⟩ := reach_del W (F ++ [false]) false true hch' (fun _ => rfl) (Or.inl rfl)
        (fun h => by rw [← hlast (by simp)]; simp [List.getLast_cons h])
      simp only [ite_true, List.append_assoc, List.singleton_append,
        List.length_append, List.length_singleton] at r4
      have r4' : Reach A Y (tapeL (F ++ false :: false :: W)) ((F.length : ℤ) + 1 + 1) k h1
          (tapeL (F ++ false :: W)) (((F.length + (false :: W).length : ℕ) : ℤ) - 1) := by
        convert r4 using 2 <;> simp <;> ring
      exact ⟨_, ((r1.trans r2).trans r3).trans r4'⟩

end del

/-! ## Concrete fragments -/

theorem getLast_false_encL (vs : List ℕ) : (false :: encL vs).getLast (by simp) = false := by
  by_cases hv : encL vs = []
  · simp [hv]
  · rw [List.getLast_cons hv]; exact getLast_encL vs hv

theorem encL_head (vs : List ℕ) (hv : vs ≠ []) : (encL vs).getD 0 false = true := by
  obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil hv
  simp [blk, List.replicate_succ]

theorem chain_encL' (vs : List ℕ) : List.IsChain OrR (encL vs) := (chain_encL vs false).tail

/-- Navigation targets: `nav j` for `j < p`, then the phase state `ph`. -/
def nvS {p k : ℕ} (ph : Fin k) (j : ℕ) : Fin p ⊕ Fin k := if h : j < p then .inl ⟨j, h⟩ else .inr ph

abbrev IncS (p : ℕ) := Fin p ⊕ Fin 6

def incB (p : ℕ) : Frag (IncS p) Unit where
  δ
    | .inl j, true => (true, true, .inl (.inl j))
    | .inl j, false => (false, true, .inl (nvS 0 (j.val + 1)))
    | .inr 0, true => (true, true, .inl (.inr 0))
    | .inr 0, false => (true, true, .inl (.inr 1))
    | .inr 1, true => (false, true, .inl (.inr 2))
    | .inr 1, false => (false, false, .inl (.inr 3))
    | .inr 2, true => (true, true, .inl (.inr 2))
    | .inr 2, false => (true, true, .inl (.inr 1))
    | .inr 3, true => (true, false, .inl (.inr 3))
    | .inr 3, false => (false, false, .inl (.inr 4))
    | .inr 4, true => (true, false, .inl (.inr 3))
    | .inr 4, false => (false, true, .inl (.inr 5))
    | .inr 5, s => (s, true, .inr ())
  start := nvS 0 0

theorem nav_props {k : ℕ} (ph : Fin k) {A : Frag (Fin p ⊕ Fin k) E}
    (h1 : ∀ j : Fin p, A.δ (.inl j) true = (true, true, .inl (.inl j)))
    (h0 : ∀ j : Fin p, A.δ (.inl j) false = (false, true, .inl (nvS ph (j.val + 1)))) :
    ∀ (pre : List ℕ) (R : List Bool), pre.length = p →
      Reach A (nvS ph 0) (tapeL (encL pre ++ R)) 0 (encL pre).length (.inr ph)
        (tapeL (encL pre ++ R)) (encL pre).length := by
  intro pre R hp
  -- extend `nvS` to a total navigation function
  let nv : ℕ → Fin p ⊕ Fin k := fun j => nvS ph j
  have hnv1 : ∀ j, j < p → A.δ (nv j) true = (true, true, .inl (nv j)) := fun j hj => by
    simp only [nv, nvS, dite_eq_left hj]; exact h1 ⟨j, hj⟩
  have hnv0 : ∀ j, j < p → A.δ (nv j) false = (false, true, .inl (nv (j + 1))) := fun j hj => by
    simp only [nv, nvS, dite_eq_left hj]; exact h0 ⟨j, hj⟩
  -- induction on a prefix of length ≤ p
  have key : ∀ (pre : List ℕ) (P R : List Bool) (j : ℕ), j + pre.length ≤ p →
      Reach A (nv j) (tapeL (P ++ (encL pre ++ R))) P.length (encL pre).length
        (nv (j + pre.length)) (tapeL (P ++ (encL pre ++ R))) (P.length + (encL pre).length) := by
    intro pre
    induction pre with
    | nil => intro P R j _; simpa using Reach.refl A (nv j) _ _
    | cons v pre ih =>
      intro P R j hj
      simp only [List.length_cons] at hj
      have eT : P ++ (encL (v :: pre) ++ R) =
          P ++ (List.replicate (v + 1) true ++ false :: (encL pre ++ R)) := by simp [blk]
      rw [eT]
      set T := tapeL (P ++ (List.replicate (v + 1) true ++ false :: (encL pre ++ R)))
      have r1 := reach_skip (hnv1 j (by omega)) (v + 1) T P.length
        (fun i hi => tapeL_rep _ _ _ _ hi)
      have hz : T ((P.length : ℤ) + (v + 1 : ℕ)) = false := by
        have := tapeL_at' (P ++ List.replicate (v + 1) true) (encL pre ++ R) false
          (x := (P.length : ℤ) + (v + 1 : ℕ)) (by simp)
        simpa [T, List.append_assoc] using this
      have r2 := Reach.step1 (A := A) (q := nv j) (t := T) (h := (P.length : ℤ) + (v + 1 : ℕ))
        (by rw [hz]; exact hnv0 j (by omega))
      rw [Function.update_eq_self_iff.mpr hz.symm] at r2
      have r3 := ih (P ++ blk v) R (j + 1) (by omega)
      have eT2 : P ++ blk v ++ (encL pre ++ R) =
          P ++ (List.replicate (v + 1) true ++ false :: (encL pre ++ R)) := by simp [blk]
      rw [eT2, show (((P ++ blk v).length : ℕ) : ℤ) =
        moveHead true ((P.length : ℤ) + (v + 1 : ℕ)) by simp [blk]; ring] at r3
      have := (r1.trans r2).trans r3
      have e1 : v + 1 + 1 + (encL pre).length = (encL (v :: pre)).length := by simp
      have e2 : j + 1 + pre.length = j + (v :: pre).length := by simp; omega
      have e3 : moveHead true ((P.length : ℤ) + (v + 1 : ℕ)) + (encL pre).length =
          P.length + (encL (v :: pre)).length := by simp; ring
      rw [e1, e2, e3] at this
      exact this
  have := key pre [] R 0 (by omega)
  simp only [List.nil_append, List.length_nil, Nat.cast_zero, zero_add] at this
  rw [hp] at this
  simpa [nv, nvS] using this

theorem Reach.trans' {A : Frag Λ E} {q1 q2 q3 : Λ} {t1 t2 t2' t3 : ℤ → Bool} {h1 h2 h2' h3 : ℤ}
    {k1 k2 : ℕ} (r1 : Reach A q1 t1 h1 k1 q2 t2 h2) (r2 : Reach A q2 t2' h2' k2 q3 t3 h3)
    (et : t2 = t2') (eh : h2 = h2') : Reach A q1 t1 h1 (k1 + k2) q3 t3 h3 := by
  subst et eh; exact r1.trans r2

theorem Reach.runs' {A : Frag Λ E} {q q' : Λ} {t t1 t1' t2 : ℤ → Bool} {h h1 h1' h2 : ℤ}
    {k1 k2 : ℕ} {e : E} (r : Reach A q t h k1 q' t1 h1) (hr : A.Runs q' t1' h1' k2 e t2 h2)
    (et : t1 = t1') (eh : h1 = h1') : A.Runs q t h (k1 + k2) e t2 h2 := by
  subst et eh; exact r.runs hr

theorem incB_runs (pre post : List ℕ) (v : ℕ) :
    ∃ K, (incB pre.length).Runs (incB pre.length).start (tapeL (encL (pre ++ v :: post))) 0 K ()
      (tapeL (encL (pre ++ (v + 1) :: post))) 0 := by
  set A := incB pre.length
  set F := encL pre ++ List.replicate (v + 1) true with hF
  have eT : encL (pre ++ v :: post) = F ++ false :: encL post := by simp [hF, encL_append, blk]
  have eT' : encL (pre ++ v :: post) = encL pre ++ (List.replicate (v + 1) true ++ false :: encL post) := by
    simp [encL_append, blk]
  have eD : encL (pre ++ (v + 1) :: post) = F ++ true :: false :: encL post := by
    simp [hF, encL_append, blk, List.replicate_succ']
  have hFl : F.length = (encL pre).length + (v + 1) := by simp [hF]
  -- navigation
  have r1 := nav_props (A := A) (0 : Fin 6) (fun _ => rfl) (fun _ => rfl) pre
    (List.replicate (v + 1) true ++ false :: encL post) rfl
  rw [← eT'] at r1
  -- skip the block's ones
  have r2 := reach_skip (A := A) (q := .inr 0) rfl (v + 1) (tapeL (encL (pre ++ v :: post)))
    (encL pre).length (fun i hi => by rw [eT']; exact tapeL_rep _ _ _ _ hi)
  -- write `1` on the separator
  have r3 := Reach.step1 (A := A) (q := .inr 0) (t := tapeL (F ++ false :: encL post))
    (h := F.length) (w := true) (d := true) (q' := .inr 1) (by rw [tapeL_at]; rfl)
  rw [tapeL_update_mid, moveHead_true] at r3
  -- carry
  let C : Bool → IncS pre.length := fun c => if c then .inr 2 else .inr 1
  have hC : ∀ c s, (c || s) = true → A.δ (C c) s = (c, true, .inl (C s)) := by
    intro c s h; cases c <;> cases s <;> first | rfl | simp at h
  have r4 := reach_carry (A := A) C hC (encL post) (F ++ [true]) false (chain_encL post false)
  rw [getLast_false_encL] at r4
  simp only [List.append_assoc, List.singleton_append, List.length_append,
    List.length_singleton] at r4
  have eL : tapeL (F ++ true :: (false :: encL post).dropLast) =
      tapeL (encL (pre ++ (v + 1) :: post)) := by
    rw [eD]
    have := tapeL_dropLast_false (F ++ [true]) post
    simpa only [List.append_assoc, List.singleton_append] using this
  rw [eL] at r4
  -- stop on the blank
  set D := encL (pre ++ (v + 1) :: post)
  have hDlen : D.length = F.length + 1 + 1 + (encL post).length := by
    simp only [D, eD, List.length_append, List.length_cons]; omega
  have hb : tapeL D (((F.length + 1 : ℕ) : ℤ) + ((encL post).length : ℕ)) = false := by
    have hne : D ≠ [] := by rw [eD]; simp
    have hl := getLast_encL (pre ++ (v + 1) :: post) hne
    have hsplit := List.dropLast_append_getLast hne
    rw [hl] at hsplit
    have hlen : D.dropLast.length = F.length + 1 + (encL post).length := by
      rw [List.length_dropLast, hDlen]; omega
    rw [← hsplit, show D.dropLast ++ [false] = D.dropLast ++ false :: [] from rfl]
    exact tapeL_at' _ _ _ (by rw [hlen]; push_cast; ring)
  have r5 := Reach.step1 (A := A) (q := C false) (t := tapeL D)
    (h := ((F.length + 1 : ℕ) : ℤ) + ((encL post).length : ℕ)) (w := false) (d := false)
    (q' := .inr 3) (by rw [hb]; rfl)
  rw [Function.update_eq_self_iff.mpr hb.symm, moveHead_false] at r5
  -- home
  obtain ⟨K, hK⟩ := runs_home (A := A) (.inr 3) (.inr 4) (.inr 5) () rfl rfl rfl rfl rfl D
    (chain_encL' _) (encL_head _ (by simp)) (F.length + (encL post).length) (by omega)
    (Or.inr (by simp [hF]))
  refine ⟨_, ((((r1.trans r2).trans' r3 (by rw [eT]) (by push_cast; omega)).trans' r4 rfl
    (by push_cast; ring)).trans r5).runs' hK rfl (by push_cast; ring)⟩

abbrev DecS (p : ℕ) := Fin p ⊕ Fin 12

def decB (p : ℕ) : Frag (DecS p) Unit where
  δ
    | .inl j, true => (true, true, .inl (.inl j))
    | .inl j, false => (false, true, .inl (nvS 0 (j.val + 1)))
    | .inr 0, s => (s, true, .inl (.inr 1))
    | .inr 1, true => (true, true, .inl (.inr 3))
    | .inr 1, false => (false, false, .inl (.inr 9))
    | .inr 2, s => (s, true, .inl (.inr 3))
    | .inr 3, true => (true, false, .inl (.inr 4))
    | .inr 3, false => (false, false, .inl (.inr 5))
    | .inr 4, _ => (true, true, .inl (.inr 2))
    | .inr 5, _ => (false, true, .inl (.inr 6))
    | .inr 6, s => (s, true, .inl (.inr 7))
    | .inr 7, true => (true, false, .inl (.inr 4))
    | .inr 7, false => (false, false, .inl (.inr 8))
    | .inr 8, s => (s, false, .inl (.inr 9))
    | .inr 9, true => (true, false, .inl (.inr 9))
    | .inr 9, false => (false, false, .inl (.inr 10))
    | .inr 10, true => (true, false, .inl (.inr 9))
    | .inr 10, false => (false, true, .inl (.inr 11))
    | .inr 11, s => (s, true, .inr ())
  start := nvS 0 0

theorem decB_runs (pre post : List ℕ) (v : ℕ) :
    ∃ K, (decB pre.length).Runs (decB pre.length).start (tapeL (encL (pre ++ v :: post))) 0 K ()
      (tapeL (encL (pre ++ (v - 1) :: post))) 0 := by
  set A := decB pre.length
  have eT' : encL (pre ++ v :: post) = encL pre ++ (blk v ++ encL post) := by
    simp [encL_append]
  have r1 := nav_props (A := A) (0 : Fin 12) (fun _ => rfl) (fun _ => rfl) pre
    (blk v ++ encL post) rfl
  rw [← eT'] at r1
  have ha : tapeL (encL (pre ++ v :: post)) (encL pre).length = true := by
    rw [eT', show blk v ++ encL post = true :: (List.replicate v true ++ false :: encL post) by
      simp [blk, List.replicate_succ]]
    exact tapeL_at _ _ _
  have r2 := Reach.step1 (A := A) (q := .inr 0) (t := tapeL (encL (pre ++ v :: post)))
    (h := (encL pre).length) (w := true) (d := true) (q' := .inr 1) (by rw [ha]; rfl)
  rw [Function.update_eq_self_iff.mpr ha.symm, moveHead_true] at r2
  rcases v with _ | w
  · -- value zero: nothing to delete
    have hz : tapeL (encL (pre ++ 0 :: post)) ((encL pre).length + 1) = false := by
      rw [eT']; simpa [blk] using tapeL_at (encL pre ++ [true]) (encL post) false
    have r3 := Reach.step1 (A := A) (q := .inr 1) (t := tapeL (encL (pre ++ 0 :: post)))
      (h := (encL pre).length + 1) (w := false) (d := false) (q' := .inr 9) (by rw [hz]; rfl)
    rw [Function.update_eq_self_iff.mpr hz.symm, moveHead_false, add_sub_cancel_right] at r3
    obtain ⟨K, hK⟩ := runs_home (A := A) (.inr 9) (.inr 10) (.inr 11) () rfl rfl rfl rfl rfl
      (encL (pre ++ 0 :: post)) (chain_encL' _) (encL_head _ (by simp)) (encL pre).length
      (by rw [eT']; simp) (Or.inl (by
        have := ha; simp only [tapeL, Nat.cast_nonneg, ite_true, Int.toNat_natCast] at this
        exact this))
    exact ⟨_, ((r1.trans r2).trans r3).runs' hK rfl (by push_cast; ring)⟩
  · -- delete one cell of the block
    set W := List.replicate w true ++ false :: encL post with hW
    set F := encL pre ++ [true] with hF
    have eT : encL (pre ++ (w + 1) :: post) = F ++ true :: W := by
      simp [hF, hW, encL_append, blk, List.replicate_succ]
    have hb2 : tapeL (encL (pre ++ (w + 1) :: post)) ((encL pre).length + 1) = true := by
      rw [eT]; exact tapeL_at' _ _ _ (by simp [hF])
    have r3 := Reach.step1 (A := A) (q := .inr 1) (t := tapeL (encL (pre ++ (w + 1) :: post)))
      (h := (encL pre).length + 1) (w := true) (d := true) (q' := .inr 3) (by rw [hb2]; rfl)
    rw [Function.update_eq_self_iff.mpr hb2.symm, moveHead_true] at r3
    have hTW : true :: W = encL (w :: post) := by simp [hW, blk, List.replicate_succ]
    obtain ⟨k, r4⟩ := reach_del (A := A) (.inr 2) (.inr 3) (.inr 4) (.inr 5) (.inr 6) (.inr 7)
      (.inr 8) (.inr 9) (fun _ => rfl) rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl
      (fun _ => rfl) W F true false (by rw [hTW]; exact chain_encL' _) (by simp)
      (Or.inr (by simp [hW])) (fun h => by
        have := getLast_encL (w :: post) (by rw [← hTW]; simp)
        simp only [← hTW] at this
        rwa [List.getLast_cons h] at this)
    simp only [Bool.false_eq_true, ite_false] at r4
    have eN : F ++ W = encL (pre ++ w :: post) := by
      rw [hF, List.append_assoc, List.singleton_append, hTW, encL_append]
    rw [eN] at r4
    set D := encL (pre ++ w :: post)
    have hDl : D.length = F.length + W.length := by rw [← eN]; simp
    obtain ⟨K, hK⟩ := runs_home (A := A) (.inr 9) (.inr 10) (.inr 11) () rfl rfl rfl rfl rfl D
      (chain_encL' _) (encL_head _ (by simp)) (D.length - 1)
      (by have : 0 < D.length := by rw [hDl]; simp [hF]
          omega)
      (Or.inr (by rw [hDl]; simp [hF, hW]))
    refine ⟨_, ((((r1.trans r2).trans' r3 (by rw [eT]) rfl).trans' r4 (by rw [eT])
      (by simp [hF])).runs' hK rfl (by
        rw [hDl]; have : 1 ≤ F.length + W.length := by simp [hF]; omega
        omega))⟩

abbrev TestS (p : ℕ) := Fin p ⊕ Fin 8

def testB (p : ℕ) : Frag (TestS p) Bool where
  δ
    | .inl j, true => (true, true, .inl (.inl j))
    | .inl j, false => (false, true, .inl (nvS 0 (j.val + 1)))
    | .inr 0, s => (s, true, .inl (.inr 1))
    | .inr 1, true => (true, false, .inl (.inr 2))
    | .inr 1, false => (false, false, .inl (.inr 5))
    | .inr 2, true => (true, false, .inl (.inr 2))
    | .inr 2, false => (false, false, .inl (.inr 3))
    | .inr 3, true => (true, false, .inl (.inr 2))
    | .inr 3, false => (false, true, .inl (.inr 4))
    | .inr 4, s => (s, true, .inr true)
    | .inr 5, true => (true, false, .inl (.inr 5))
    | .inr 5, false => (false, false, .inl (.inr 6))
    | .inr 6, true => (true, false, .inl (.inr 5))
    | .inr 6, false => (false, true, .inl (.inr 7))
    | .inr 7, s => (s, true, .inr false)
  start := nvS 0 0

theorem testB_runs (pre post : List ℕ) (v : ℕ) :
    ∃ K, (testB pre.length).Runs (testB pre.length).start (tapeL (encL (pre ++ v :: post))) 0 K
      (decide (0 < v)) (tapeL (encL (pre ++ v :: post))) 0 := by
  set A := testB pre.length
  set D := encL (pre ++ v :: post)
  have eT' : D = encL pre ++ (blk v ++ encL post) := by simp [D, encL_append]
  have r1 := nav_props (A := A) (0 : Fin 8) (fun _ => rfl) (fun _ => rfl) pre
    (blk v ++ encL post) rfl
  rw [← eT'] at r1
  have ha : tapeL D (encL pre).length = true := by
    rw [eT', show blk v ++ encL post = true :: (List.replicate v true ++ false :: encL post) by
      simp [blk, List.replicate_succ]]
    exact tapeL_at _ _ _
  have r2 := Reach.step1 (A := A) (q := .inr 0) (t := tapeL D)
    (h := (encL pre).length) (w := true) (d := true) (q' := .inr 1) (by rw [ha]; rfl)
  rw [Function.update_eq_self_iff.mpr ha.symm, moveHead_true] at r2
  have hlen : (encL pre).length < D.length := by rw [eT']; simp
  have hval : D.getD (encL pre).length false = true := by
    have := ha; simp only [tapeL, Nat.cast_nonneg, ite_true, Int.toNat_natCast] at this; exact this
  have hv1 : tapeL D ((encL pre).length + 1) = decide (0 < v) := by
    rw [eT']
    rcases v with _ | w
    · simpa [blk] using tapeL_at (encL pre ++ [true]) (encL post) false
    · simpa [blk, List.replicate_succ] using
        tapeL_at (encL pre ++ [true]) (List.replicate w true ++ false :: encL post) true
  rcases hv : decide (0 < v) with _ | _
  · rw [hv] at hv1
    have r3 := Reach.step1 (A := A) (q := .inr 1) (t := tapeL D)
      (h := (encL pre).length + 1) (w := false) (d := false) (q' := .inr 5) (by rw [hv1]; rfl)
    rw [Function.update_eq_self_iff.mpr hv1.symm, moveHead_false, add_sub_cancel_right] at r3
    obtain ⟨K, hK⟩ := runs_home (A := A) (.inr 5) (.inr 6) (.inr 7) false rfl rfl rfl rfl rfl D
      (chain_encL' _) (encL_head _ (by simp)) (encL pre).length hlen (Or.inl hval)
    exact ⟨_, ((r1.trans r2).trans r3).runs' hK rfl (by push_cast; ring)⟩
  · rw [hv] at hv1
    have r3 := Reach.step1 (A := A) (q := .inr 1) (t := tapeL D)
      (h := (encL pre).length + 1) (w := true) (d := false) (q' := .inr 2) (by rw [hv1]; rfl)
    rw [Function.update_eq_self_iff.mpr hv1.symm, moveHead_false, add_sub_cancel_right] at r3
    obtain ⟨K, hK⟩ := runs_home (A := A) (.inr 2) (.inr 3) (.inr 4) true rfl rfl rfl rfl rfl D
      (chain_encL' _) (encL_head _ (by simp)) (encL pre).length hlen (Or.inl hval)
    exact ⟨_, ((r1.trans r2).trans r3).runs' hK rfl (by push_cast; ring)⟩

abbrev TDS (p : ℕ) := Fin p ⊕ Fin 15

/-- Test-and-decrement: exit `false` if the register is zero (unchanged), else decrement it
and exit `true`. -/
def tdB (p : ℕ) : Frag (TDS p) Bool where
  δ
    | .inl j, true => (true, true, .inl (.inl j))
    | .inl j, false => (false, true, .inl (nvS 0 (j.val + 1)))
    | .inr 0, s => (s, true, .inl (.inr 1))
    | .inr 1, true => (true, true, .inl (.inr 3))
    | .inr 1, false => (false, false, .inl (.inr 12))
    | .inr 2, s => (s, true, .inl (.inr 3))
    | .inr 3, true => (true, false, .inl (.inr 4))
    | .inr 3, false => (false, false, .inl (.inr 5))
    | .inr 4, _ => (true, true, .inl (.inr 2))
    | .inr 5, _ => (false, true, .inl (.inr 6))
    | .inr 6, s => (s, true, .inl (.inr 7))
    | .inr 7, true => (true, false, .inl (.inr 4))
    | .inr 7, false => (false, false, .inl (.inr 8))
    | .inr 8, s => (s, false, .inl (.inr 9))
    | .inr 9, true => (true, false, .inl (.inr 9))
    | .inr 9, false => (false, false, .inl (.inr 10))
    | .inr 10, true => (true, false, .inl (.inr 9))
    | .inr 10, false => (false, true, .inl (.inr 11))
    | .inr 11, s => (s, true, .inr true)
    | .inr 12, true => (true, false, .inl (.inr 12))
    | .inr 12, false => (false, false, .inl (.inr 13))
    | .inr 13, true => (true, false, .inl (.inr 12))
    | .inr 13, false => (false, true, .inl (.inr 14))
    | .inr 14, s => (s, true, .inr false)
  start := nvS 0 0

theorem tdB_runs (pre post : List ℕ) (v : ℕ) :
    ∃ K, (tdB pre.length).Runs (tdB pre.length).start (tapeL (encL (pre ++ v :: post))) 0 K
      (decide (0 < v))
      (tapeL (encL (pre ++ (v - 1) :: post))) 0 := by
  set A := tdB pre.length
  have eT' : encL (pre ++ v :: post) = encL pre ++ (blk v ++ encL post) := by
    simp [encL_append]
  have r1 := nav_props (A := A) (0 : Fin 15) (fun _ => rfl) (fun _ => rfl) pre
    (blk v ++ encL post) rfl
  rw [← eT'] at r1
  have ha : tapeL (encL (pre ++ v :: post)) (encL pre).length = true := by
    rw [eT', show blk v ++ encL post = true :: (List.replicate v true ++ false :: encL post) by
      simp [blk, List.replicate_succ]]
    exact tapeL_at _ _ _
  have r2 := Reach.step1 (A := A) (q := .inr 0) (t := tapeL (encL (pre ++ v :: post)))
    (h := (encL pre).length) (w := true) (d := true) (q' := .inr 1) (by rw [ha]; rfl)
  rw [Function.update_eq_self_iff.mpr ha.symm, moveHead_true] at r2
  rcases v with _ | w
  · -- value zero: nothing to delete
    have hz : tapeL (encL (pre ++ 0 :: post)) ((encL pre).length + 1) = false := by
      rw [eT']; simpa [blk] using tapeL_at (encL pre ++ [true]) (encL post) false
    have r3 := Reach.step1 (A := A) (q := .inr 1) (t := tapeL (encL (pre ++ 0 :: post)))
      (h := (encL pre).length + 1) (w := false) (d := false) (q' := .inr 12) (by rw [hz]; rfl)
    rw [Function.update_eq_self_iff.mpr hz.symm, moveHead_false, add_sub_cancel_right] at r3
    obtain ⟨K, hK⟩ := runs_home (A := A) (.inr 12) (.inr 13) (.inr 14) false rfl rfl rfl rfl rfl
      (encL (pre ++ 0 :: post)) (chain_encL' _) (encL_head _ (by simp)) (encL pre).length
      (by rw [eT']; simp) (Or.inl (by
        have := ha; simp only [tapeL, Nat.cast_nonneg, ite_true, Int.toNat_natCast] at this
        exact this))
    exact ⟨_, ((r1.trans r2).trans r3).runs' hK rfl (by push_cast; ring)⟩
  · -- delete one cell of the block
    set W := List.replicate w true ++ false :: encL post with hW
    set F := encL pre ++ [true] with hF
    have eT : encL (pre ++ (w + 1) :: post) = F ++ true :: W := by
      simp [hF, hW, encL_append, blk, List.replicate_succ]
    have hb2 : tapeL (encL (pre ++ (w + 1) :: post)) ((encL pre).length + 1) = true := by
      rw [eT]; exact tapeL_at' _ _ _ (by simp [hF])
    have r3 := Reach.step1 (A := A) (q := .inr 1) (t := tapeL (encL (pre ++ (w + 1) :: post)))
      (h := (encL pre).length + 1) (w := true) (d := true) (q' := .inr 3) (by rw [hb2]; rfl)
    rw [Function.update_eq_self_iff.mpr hb2.symm, moveHead_true] at r3
    have hTW : true :: W = encL (w :: post) := by simp [hW, blk, List.replicate_succ]
    obtain ⟨k, r4⟩ := reach_del (A := A) (.inr 2) (.inr 3) (.inr 4) (.inr 5) (.inr 6) (.inr 7)
      (.inr 8) (.inr 9) (fun _ => rfl) rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl
      (fun _ => rfl) W F true false (by rw [hTW]; exact chain_encL' _) (by simp)
      (Or.inr (by simp [hW])) (fun h => by
        have := getLast_encL (w :: post) (by rw [← hTW]; simp)
        simp only [← hTW] at this
        rwa [List.getLast_cons h] at this)
    simp only [Bool.false_eq_true, ite_false] at r4
    have eN : F ++ W = encL (pre ++ w :: post) := by
      rw [hF, List.append_assoc, List.singleton_append, hTW, encL_append]
    rw [eN] at r4
    set D := encL (pre ++ w :: post)
    have hDl : D.length = F.length + W.length := by rw [← eN]; simp
    obtain ⟨K, hK⟩ := runs_home (A := A) (.inr 9) (.inr 10) (.inr 11) true rfl rfl rfl rfl rfl D
      (chain_encL' _) (encL_head _ (by simp)) (D.length - 1)
      (by have : 0 < D.length := by rw [hDl]; simp [hF]
          omega)
      (Or.inr (by rw [hDl]; simp [hF, hW]))
    refine ⟨_, ((((r1.trans r2).trans' r3 (by rw [eT]) rfl).trans' r4 (by rw [eT])
      (by simp [hF])).runs' hK rfl (by
        rw [hDl]; have : 1 ≤ F.length + W.length := by simp [hF]; omega
        omega))⟩


end BL
end BBB
