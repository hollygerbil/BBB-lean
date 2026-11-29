import BBB.IPT
import BBB.BL

/-!
# The instruction-pointer Turing machine (tape level)

The machine of `notes/ip-backend.md`, section 8 (prototype `IPProto2`), as a `Frag`:

* Tape: cell 0 holds the marker `1`; then the path (instruction pointer) and the
  selection counter; a gap of zeros; the register file
  `blk 0` (dummy) `blk v_0 ... blk v_{R-1}`, possibly with a *hole* (an extra `0`) before
  the selected block.
* `node i` states descend the program DAG; leaves enter the shared framework.

This file: the machine and the lemmas for the register file (selection, increment,
decrement, return to the instruction pointer).
-/

namespace BBB
namespace IPTM

open Function BL Frag

/-! ## The machine -/

inductive Tg where
  | node (i : ℕ) | leaf (l : IPT.Lf)
  deriving DecidableEq, Repr

/-- Machine data: the DAG table, its root, the zero-run bound `Z` of paths, the chain index
of each register (number of blocks from the end of the file), and the writer output
(right to left). -/
structure Prog where
  tbl : List (Tg × Tg)
  root : ℕ
  Z : ℕ
  kOf : ℕ → ℕ
  cells : List Bool

inductive Q where
  | node (i : ℕ)
  | D (op : Bool) (k : ℕ)
  | SELm | SELg | SELf | SELf0 | SELa | SELb | SELc
  | INCm | INCg | INCf | INCf0
  | DNZm | DNZg | Pc1 | Pd1 | C1 | C2 | C3 | WL | WLz | SK | Pc2 | Pd2
  | R1 | R1z | R1g | R2 | R2z | R2g
  | BRK (k : ℕ) | CONT (k : ℕ) | W (i : ℕ) | SEEK | BEEP
  | Wr (i : ℕ)
  deriving DecidableEq, Repr

abbrev Act := Bool × Bool × (Q ⊕ Unit)

def brkT (k : ℕ) (b : Bool) : Act :=
  if b then (false, false, .inl (.BRK k))
  else if k = 0 then (true, false, .inl (.W 0)) else (false, false, .inl (.BRK (k - 1)))

def contT (k : ℕ) (b : Bool) : Act :=
  let nx : ℕ → Q := fun j => if j = 0 then .W 0 else .CONT j
  if b then (false, false, .inl (nx (k - 1))) else (false, false, .inl (nx k))

def into (P : Prog) (b : Bool) : Tg → Act
  | .node j => (b, true, .inl (.node j))
  | .leaf (.inc x) => (b, true, .inl (.D false (P.kOf x)))
  | .leaf (.dnz x) => (b, true, .inl (.D true (P.kOf x)))
  | .leaf .beep => (b, true, .inl .BEEP)
  | .leaf (.brk k) => brkT k b
  | .leaf (.cont k) => contT k b
  | .leaf .halt => (b, true, .inr ())

def opStart (op : Bool) : Q := if op then .DNZm else .INCm

def δ (P : Prog) : Q → Bool → Act
  | .node i, b =>
      let c := P.tbl.getD i (.leaf .halt, .leaf .halt)
      into P b (if b then c.2 else c.1)
  | .D op k, true => (true, true, .inl (if k ≤ 1 then opStart op else .D op (k - 1)))
  | .D _ _, false => (false, true, .inl .SELm)
  | .SELm, _ => (true, true, .inl .SELg)
  | .SELg, false => (false, true, .inl .SELg)
  | .SELg, true => (true, true, .inl .SELf)
  | .SELf, true => (true, true, .inl .SELf)
  | .SELf, false => (false, true, .inl .SELf0)
  | .SELf0, true => (true, true, .inl .SELf)
  | .SELf0, false => (false, false, .inl .SELa)
  | .SELa, _ => (true, false, .inl .SELb)
  | .SELb, true => (true, false, .inl .SELb)
  | .SELb, false => (false, true, .inl .SELc)
  | .SELc, _ => (false, false, .inl .R1)
  | .INCm, _ => (true, true, .inl .INCg)
  | .INCg, false => (false, true, .inl .INCg)
  | .INCg, true => (true, true, .inl .INCf)
  | .INCf, true => (true, true, .inl .INCf)
  | .INCf, false => (false, true, .inl .INCf0)
  | .INCf0, true => (true, true, .inl .INCf)
  | .INCf0, false => (true, false, .inl .R1)
  | .DNZm, _ => (true, true, .inl .DNZg)
  | .DNZg, false => (false, true, .inl .DNZg)
  | .DNZg, true => (false, true, .inl .Pc1)
  | .Pc1, true => (true, true, .inl .Pc1)
  | .Pc1, false => (true, true, .inl .Pd1)
  | .Pd1, true => (false, true, .inl .Pc1)
  | .Pd1, false => (false, true, .inl .C1)
  | .C1, s => (s, true, .inl .C2)
  | .C2, false => (false, false, .inl .R2)
  | .C2, true => (true, false, .inl .C3)
  | .C3, _ => (false, false, .inl .WL)
  | .WL, true => (true, false, .inl .WL)
  | .WL, false => (false, false, .inl .WLz)
  | .WLz, true => (true, false, .inl .WL)
  | .WLz, false => (false, true, .inl .SK)
  | .SK, false => (false, true, .inl .SK)
  | .SK, true => (false, true, .inl .Pc2)
  | .Pc2, true => (true, true, .inl .Pc2)
  | .Pc2, false => (true, true, .inl .Pd2)
  | .Pd2, true => (false, true, .inl .Pc2)
  | .Pd2, false => (false, false, .inl .R1)
  | .R1, true => (true, false, .inl .R1)
  | .R1, false => (false, false, .inl .R1z)
  | .R1z, true => (true, false, .inl .R1)
  | .R1z, false => (false, false, .inl .R1g)
  | .R1g, false => (false, false, .inl .R1g)
  | .R1g, true => (false, false, .inl (.BRK 0))
  | .R2, true => (true, false, .inl .R2)
  | .R2, false => (false, false, .inl .R2z)
  | .R2z, true => (true, false, .inl .R2)
  | .R2z, false => (false, false, .inl .R2g)
  | .R2g, false => (false, false, .inl .R2g)
  | .R2g, true => (false, false, .inl (.BRK 1))
  | .BRK k, b => brkT k b
  | .CONT k, b => contT k b
  | .W _, true => (true, false, .inl (.W 0))
  | .W i, false =>
      if i + 1 > P.Z then (false, true, .inl .SEEK) else (false, false, .inl (.W (i + 1)))
  | .SEEK, false => (false, true, .inl .SEEK)
  | .SEEK, true => (true, true, .inl (.node P.root))
  | .BEEP, _ => (false, false, .inl (.BRK 0))
  | .Wr i, _ =>
      if i + 1 < P.cells.length then (P.cells.getD i false, false, .inl (.Wr (i + 1)))
      else (true, true, .inl (.node P.root))

/-- The machine as a fragment; the exit is the `halt` leaf. -/
def mach (P : Prog) : Frag Q Unit := ⟨δ P, .Wr 0⟩

variable {P : Prog}

/-! ## Runs over constant cells -/

theorem reach_runR {A : Frag Q Unit} {q : Q} {b : Bool} (hq : A.δ q b = (b, true, .inl q)) :
    ∀ (m : ℕ) (t : ℤ → Bool) (x : ℤ), (∀ i < m, t (x + i) = b) → Reach A q t x m q t (x + m)
  | 0, t, x, _ => by simpa using Reach.refl A q t x
  | m + 1, t, x, h => by
    have h0 : t x = b := by simpa using h 0 (by omega)
    have r1 := Reach.step1 (A := A) (q := q) (t := t) (h := x) (by rw [h0]; exact hq)
    rw [show Function.update t x b = t by rw [← h0]; exact Function.update_eq_self _ _] at r1
    have r2 := reach_runR hq m t (x + 1) fun i hi => by
      have := h (i + 1) (by omega); push_cast at this; rwa [add_assoc, add_comm (1 : ℤ)]
    have := r1.trans r2
    rwa [show 1 + m = m + 1 by omega, show x + 1 + (m : ℤ) = x + ((m + 1 : ℕ) : ℤ) by
      push_cast; ring] at this

theorem reach_runL {A : Frag Q Unit} {q : Q} {b : Bool} (hq : A.δ q b = (b, false, .inl q)) :
    ∀ (m : ℕ) (t : ℤ → Bool) (x : ℤ), (∀ i < m, t (x - i) = b) → Reach A q t x m q t (x - m)
  | 0, t, x, _ => by simpa using Reach.refl A q t x
  | m + 1, t, x, h => by
    have h0 : t x = b := by simpa using h 0 (by omega)
    have r1 := Reach.step1 (A := A) (q := q) (t := t) (h := x) (by rw [h0]; exact hq)
    rw [show Function.update t x b = t by rw [← h0]; exact Function.update_eq_self _ _] at r1
    have r2 := reach_runL hq m t (x - 1) fun i hi => by
      have := h (i + 1) (by omega); push_cast at this; rwa [sub_sub, add_comm (1 : ℤ)]
    have := r1.trans r2
    rwa [show 1 + m = m + 1 by omega, show x - 1 - (m : ℤ) = x - ((m + 1 : ℕ) : ℤ) by
      push_cast; ring] at this

/-- Reading a cell of a `tapeL` list. -/
theorem tapeL_get (L : List Bool) (i : ℕ) (hi : i < L.length) :
    tapeL L (i : ℤ) = L[i] := by
  simp [tapeL, List.getD_eq_getElem?_getD, hi]

/-- Rewrite the end position of a `Reach`. -/
theorem Reach.cast_end {A : Frag Q Unit} {q q' : Q} {t t' : ℤ → Bool} {x y y' : ℤ} {k : ℕ}
    (r : Reach A q t x k q' t' y) (e : y = y') : Reach A q t x k q' t' y' := e ▸ r

/-- Rewrite the end tape and position of a `Reach`. -/
theorem Reach.cast {A : Frag Q Unit} {q q' : Q} {t t' t'' : ℤ → Bool} {x y y' : ℤ} {k : ℕ}
    (r : Reach A q t x k q' t' y) (et : t' = t'') (e : y = y') : Reach A q t x k q' t'' y' :=
  et ▸ e ▸ r

/-- One step at a known cell, as `Reach`. -/
theorem step_at {A : Frag Q Unit} {q q' : Q} {t : ℤ → Bool} {x : ℤ} {s w d : Bool}
    (hs : t x = s) (hδ : A.δ q s = (w, d, .inl q')) :
    Reach A q t x 1 q' (Function.update t x w) (moveHead d x) :=
  Reach.step1 (by rw [hs]; exact hδ)

/-! ## Scanning the register file for the hole -/

/-- A pair of states that scans blocks to the right and stops at the first `00`:
`f` skips ones, `f0` has just seen one zero. From `f` inside a block (with `a` ones left)
followed by blocks `B` and then a zero, reach `f0` reading that zero. -/
theorem reach_scan {A : Frag Q Unit} {f f0 : Q}
    (h1 : A.δ f true = (true, true, .inl f)) (h0 : A.δ f false = (false, true, .inl f0))
    (h01 : A.δ f0 true = (true, true, .inl f)) :
    ∀ (B : List ℕ) (a : ℕ) (X R : List Bool), ∃ k,
      Reach A f (tapeL (X ++ (List.replicate a true ++ false :: (encL B ++ R)))) X.length k f0
        (tapeL (X ++ (List.replicate a true ++ false :: (encL B ++ R))))
        (X.length + a + 1 + (encL B).length)
  | B, a, X, R => by
    set L := X ++ (List.replicate a true ++ false :: (encL B ++ R)) with hL
    have r1 := reach_runR h1 a (tapeL L) X.length (fun i hi => tapeL_rep _ _ _ _ hi)
    have hz : tapeL L ((X.length : ℤ) + a) = false := by
      have := tapeL_at (X ++ List.replicate a true) (encL B ++ R) false
      simpa [hL, List.append_assoc] using this
    have r2 := step_at (A := A) hz h0
    rw [show Function.update (tapeL L) ((X.length : ℤ) + a) false = tapeL L by
      rw [← hz]; exact Function.update_eq_self _ _, moveHead_true] at r2
    cases B with
    | nil => exact ⟨_, by simpa using r1.trans r2⟩
    | cons w B =>
      have eL : L = (X ++ List.replicate a true ++ [false] ++ [true]) ++
          (List.replicate w true ++ false :: (encL B ++ R)) := by
        simp [hL, blk, List.replicate_succ]
      have hw : tapeL L ((X.length : ℤ) + a + 1) = true := by
        have := tapeL_at (X ++ List.replicate a true ++ [false])
          (List.replicate w true ++ false :: (encL B ++ R)) true
        rw [show X ++ List.replicate a true ++ [false] ++ true :: (List.replicate w true ++
          false :: (encL B ++ R)) = L by rw [eL]; simp] at this
        convert this using 2; simp; ring
      have r3 := step_at (A := A) hw h01
      rw [show Function.update (tapeL L) ((X.length : ℤ) + a + 1) true = tapeL L by
        rw [← hw]; exact Function.update_eq_self _ _, moveHead_true] at r3
      obtain ⟨k, r4⟩ := reach_scan h1 h0 h01 B w (X ++ List.replicate a true ++ [false] ++ [true]) R
      rw [← eL] at r4
      refine ⟨_, Reach.cast_end (((r1.trans r2).trans r3).trans' r4 rfl (by simp; ring)) ?_⟩
      simp [blk]; ring

/-! ## The shifting pass of `dnz` -/

/-- `pd`/`pc`: shift the blocks `B` one cell to the right, moving the zero after them to
their front. -/
theorem reach_pass {A : Frag Q Unit} {pd pc : Q}
    (hd1 : A.δ pd true = (false, true, .inl pc)) (hc1 : A.δ pc true = (true, true, .inl pc))
    (hc0 : A.δ pc false = (true, true, .inl pd)) :
    ∀ (B : List ℕ) (X R : List Bool), ∃ k,
      Reach A pd (tapeL (X ++ (encL B ++ false :: R))) X.length k pd
        (tapeL (X ++ (false :: (encL B ++ R)))) (X.length + (encL B).length)
  | [], X, R => ⟨0, by simpa using Reach.refl A pd _ _⟩
  | w :: B, X, R => by
    have eL : X ++ (encL (w :: B) ++ false :: R) =
        X ++ true :: (List.replicate w true ++ false :: (encL B ++ false :: R)) := by
      simp [blk, List.replicate_succ]
    rw [eL]
    have r1 := step_at (A := A)
      (tapeL_at X (List.replicate w true ++ false :: (encL B ++ false :: R)) true) hd1
    rw [tapeL_update_mid, moveHead_true] at r1
    set X1 := X ++ [false] with hX1
    have eX1 : X ++ false :: (List.replicate w true ++ false :: (encL B ++ false :: R)) =
        X1 ++ (List.replicate w true ++ false :: (encL B ++ false :: R)) := by simp [hX1]
    rw [eX1] at r1
    have r2 := reach_runR hc1 w
      (tapeL (X1 ++ (List.replicate w true ++ false :: (encL B ++ false :: R))))
      ((X.length : ℤ) + 1) (fun i hi => by
      have := tapeL_rep X1 (false :: (encL B ++ false :: R)) w true hi
      simpa [hX1] using this)
    have hz : tapeL (X1 ++ (List.replicate w true ++ false :: (encL B ++ false :: R)))
        ((X.length : ℤ) + 1 + w) = false := by
      have := tapeL_at (X1 ++ List.replicate w true) (encL B ++ false :: R) false
      rw [List.append_assoc] at this
      convert this using 2; simp [hX1]; ring
    have r3 := step_at (A := A) hz hc0
    have eu : Function.update (tapeL (X1 ++ (List.replicate w true ++ false ::
        (encL B ++ false :: R)))) ((X.length : ℤ) + 1 + w) true =
        tapeL ((X1 ++ List.replicate (w + 1) true) ++ (encL B ++ false :: R)) := by
      have := tapeL_update_mid (X1 ++ List.replicate w true) (encL B ++ false :: R) false true
      rw [show ((X1 ++ List.replicate w true).length : ℤ) = (X.length : ℤ) + 1 + w by
        simp [hX1]; ring] at this
      rw [List.append_assoc] at this
      rw [this, List.replicate_succ']; simp
    rw [eu, moveHead_true] at r3
    obtain ⟨k, r4⟩ := reach_pass hd1 hc1 hc0 B (X1 ++ List.replicate (w + 1) true) R
    refine ⟨_, Reach.cast (((r1.trans r2).trans r3).trans' r4 ?_ ?_) ?_ ?_⟩
    · simp [hX1]
    · simp [hX1]; ring
    · simp [hX1, blk, List.replicate_succ]
    · simp [hX1, blk]; ring

/-! ## `SEL`: move the hole one block to the left -/

theorem rep_cons_eq (b : Bool) (n : ℕ) (L : List Bool) :
    b :: (List.replicate n b ++ L) = List.replicate n b ++ b :: L := by
  rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc]; rfl

theorem encL_snoc_false : ∀ (B : List ℕ), B ≠ [] → ∃ E, encL B = E ++ [false]
  | [], h => absurd rfl h
  | [b], _ => ⟨List.replicate (b + 1) true, by simp [blk]⟩
  | b :: c :: B, _ => by
    obtain ⟨E, hE⟩ := encL_snoc_false (c :: B) (by simp)
    exact ⟨blk b ++ E, by rw [encL_cons, hE, List.append_assoc]⟩

theorem len_encL_cons (w : ℕ) (A : List ℕ) : (encL (w :: A)).length = w + 2 + (encL A).length := by
  simp

/-- From `SELg` at the first gap cell: the hole after block `v` moves before it; the head
ends on the last cell before block `v` in state `R1`. -/
theorem reach_sel (I : List Bool) (g w : ℕ) (A : List ℕ) (v : ℕ) (R : List Bool) :
    ∃ k, Reach (mach P) .SELg
      (tapeL (I ++ (List.replicate g false ++ (encL (w :: A ++ [v]) ++ false :: R))))
      I.length k .R1
      (tapeL (I ++ (List.replicate g false ++ (encL (w :: A) ++ false :: (blk v ++ R)))))
      (I.length + g + (encL (w :: A)).length - 1) := by
  set M := mach P
  set Y := I ++ List.replicate g false ++ encL (w :: A) with hY
  have e0 : I ++ (List.replicate g false ++ (encL (w :: A ++ [v]) ++ false :: R)) =
      Y ++ (List.replicate v true ++ true :: false :: false :: R) := by
    simp [hY, encL_append, blk, List.replicate_succ']
  rw [e0]
  set T0 := tapeL (Y ++ (List.replicate v true ++ true :: false :: false :: R))
  -- 1. skip the gap
  have r1 := reach_runR (A := M) (q := .SELg) (b := false) rfl g T0 I.length (fun i hi => by
    have := tapeL_rep I (encL (w :: A) ++ (List.replicate v true ++ true :: false :: false :: R))
      g false hi
    simpa [T0, hY, List.append_assoc] using this)
  -- 2. first cell of the dummy block
  have h2 : T0 ((I.length : ℤ) + g) = true := by
    have hl : Y ++ (List.replicate v true ++ true :: false :: false :: R) =
        (I ++ List.replicate g false) ++ true :: (List.replicate w true ++ false :: (encL A ++
          (List.replicate v true ++ true :: false :: false :: R))) := by
      simp [hY, blk, List.replicate_succ]
    simp only [T0, hl]
    exact tapeL_at' _ _ _ (by simp)
  have r2 := step_at (A := M) h2 (rfl : M.δ .SELg true = (true, true, .inl .SELf))
  rw [show Function.update T0 ((I.length : ℤ) + g) true = T0 by
    rw [← h2]; exact Function.update_eq_self _ _, moveHead_true] at r2
  -- 3. scan to the hole
  obtain ⟨k3, r3⟩ := reach_scan (A := M) (f := .SELf) (f0 := .SELf0) rfl rfl rfl (A ++ [v]) w
    (I ++ List.replicate g false ++ [true]) (false :: R)
  have e3 : I ++ List.replicate g false ++ [true] ++ (List.replicate w true ++ false ::
      (encL (A ++ [v]) ++ false :: R)) =
      Y ++ (List.replicate v true ++ true :: false :: false :: R) := by
    simp [hY, encL_append, blk, List.replicate_succ, rep_cons_eq]
  rw [e3] at r3
  have hYl : (Y.length : ℤ) = I.length + g + (w + 2 + (encL A).length) := by
    simp [hY]; ring
  -- 4.-5. at the hole, back to the block's zero, make it a one
  have h4 : T0 ((Y.length : ℤ) + v + 2) = false := by
    have := tapeL_at (Y ++ List.replicate v true ++ [true, false]) R false
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    convert this using 2; simp; ring
  have r4 := step_at (A := M) h4 (rfl : M.δ .SELf0 false = (false, false, .inl .SELa))
  rw [show Function.update T0 ((Y.length : ℤ) + v + 2) false = T0 by
    rw [← h4]; exact Function.update_eq_self _ _, moveHead_false] at r4
  have h5 : T0 ((Y.length : ℤ) + v + 2 - 1) = false := by
    have := tapeL_at (Y ++ List.replicate v true ++ [true]) (false :: R) false
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    convert this using 2; simp; ring
  have r5 := step_at (A := M) h5 (rfl : M.δ .SELa false = (true, false, .inl .SELb))
  set T1 := tapeL (Y ++ (List.replicate (v + 2) true ++ false :: R)) with hT1
  have eT1 : Function.update T0 ((Y.length : ℤ) + v + 2 - 1) true = T1 := by
    have := tapeL_update_mid (Y ++ List.replicate v true ++ [true]) (false :: R) false true
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    rw [show ((Y ++ (List.replicate v true ++ [true])).length : ℤ) =
      (Y.length : ℤ) + v + 2 - 1 by simp; ring] at this
    rw [this, hT1, List.replicate_succ' (n := v + 1), List.replicate_succ']; simp
  rw [eT1, moveHead_false] at r5
  -- 6. skip the ones to the left, then turn at the separator
  have r6 := reach_runL (A := M) (q := .SELb) (b := true) rfl (v + 1) T1
    ((Y.length : ℤ) + v + 2 - 1 - 1) (fun i hi => by
      have := tapeL_rep Y (false :: R) (v + 2) true (i := v - i) (by omega)
      convert this using 2 <;> first | (push_cast; omega) | simp [hT1])
  obtain ⟨E, hE⟩ := encL_snoc_false (w :: A) (by simp)
  have h7 : T1 ((Y.length : ℤ) + v + 2 - 1 - 1 - ((v + 1 : ℕ) : ℤ)) = false := by
    have hYE : Y = I ++ List.replicate g false ++ E ++ [false] := by rw [hY, hE]; simp
    have := tapeL_at (I ++ List.replicate g false ++ E)
      (List.replicate (v + 2) true ++ false :: R) false
    rw [hT1, hYE]
    convert this using 2
    · simp
    · have := congrArg List.length hYE; simp at this ⊢; omega
  have r7 := step_at (A := M) h7 (rfl : M.δ .SELb false = (false, true, .inl .SELc))
  rw [show Function.update T1 ((Y.length : ℤ) + v + 2 - 1 - 1 - ((v + 1 : ℕ) : ℤ)) false = T1 by
    rw [← h7]; exact Function.update_eq_self _ _, moveHead_true] at r7
  -- 7. clear the first one: the hole is now before the block
  have h8 : T1 ((Y.length : ℤ) + v + 2 - 1 - 1 - ((v + 1 : ℕ) : ℤ) + 1) = true := by
    rw [hT1, List.replicate_succ]
    exact tapeL_at' _ _ _ (by push_cast; ring)
  have r8 := step_at (A := M) h8 (rfl : M.δ .SELc true = (false, false, .inl .R1))
  have eT2 : Function.update T1 ((Y.length : ℤ) + v + 2 - 1 - 1 - ((v + 1 : ℕ) : ℤ) + 1) false =
      tapeL (I ++ (List.replicate g false ++ (encL (w :: A) ++ false :: (blk v ++ R)))) := by
    rw [hT1, List.replicate_succ]
    rw [show (Y.length : ℤ) + v + 2 - 1 - 1 - ((v + 1 : ℕ) : ℤ) + 1 = (Y.length : ℤ) by
      push_cast; ring, List.cons_append, tapeL_update_mid]
    congr 1; simp [hY, blk, List.replicate_succ]
  rw [eT2, moveHead_false] at r8
  refine ⟨_, Reach.cast_end ((((((r1.trans r2).trans' r3 rfl (by simp; ring)).trans' r4
    rfl (by rw [hYl]; simp [encL_append]; ring)).trans r5).trans r6).trans r7 |>.trans r8) ?_⟩
  rw [hYl]; simp; ring

end IPTM
end BBB
