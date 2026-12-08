import BBB.IPTC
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
  /-- Trap the rows that a program never uses (state merging, see `V3Merge`): they halt. -/
  trap : Bool := false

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

abbrev Act := Bool × Bool × (Q ⊕ Bool)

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
  -- a beep leaf steps LEFT onto the previous path bit and leaves the body (exit `true`); the top
  -- machine's beep state reads that bit (always `1`), steps back and resumes at `BRK 0`
  | .leaf .beep => (b, false, .inr true)
  | .leaf (.brk k) => brkT k b
  | .leaf (.cont k) => contT k b
  | .leaf .halt => (b, true, .inr false)
  -- end of a round: clear the bit, step left, leave the body with `e`
  | .leaf (.exit e) => (false, false, .inr e)

def opStart (op : Bool) : Q := if op then .DNZm else .INCm

def δ (P : Prog) : Q → Bool → Act
  | .node i, b =>
      let c := P.tbl.getD i (.leaf .halt, .leaf .halt)
      into P b (if b then c.2 else c.1)
  | .D op k, true => (true, true, .inl (if k ≤ 1 then opStart op else .D op (k - 1)))
  | .D _ _, false => (false, true, .inl .SELm)
  | .SELm, b => if b && P.trap then (false, false, .inr false) else (true, true, .inl .SELg)
  | .SELg, false => (false, true, .inl .SELg)
  | .SELg, true => (true, true, .inl .SELf)
  | .SELf, true => (true, true, .inl .SELf)
  | .SELf, false => (false, true, .inl .SELf0)
  | .SELf0, true => (true, true, .inl .SELf)
  | .SELf0, false => (false, false, .inl .SELa)
  | .SELa, _ => (true, false, .inl .SELb)
  | .SELb, true => (true, false, .inl .SELb)
  | .SELb, false => (false, true, .inl .SELc)
  | .SELc, b => if !b && P.trap then (false, false, .inr false) else (false, false, .inl .R1)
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
  | .C1, s => if !s && P.trap then (false, false, .inr false) else (s, true, .inl .C2)
  | .C2, false => (false, false, .inl .R2)
  | .C2, true => (true, false, .inl .C3)
  | .C3, b => if !b && P.trap then (false, false, .inr false) else (false, false, .inl .WL)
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
  | .CONT k, b => if !b && (k == 1) && P.trap then (false, false, .inr false) else contT k b
  | .W _, true => (true, false, .inl (.W 0))
  | .W i, false =>
      if i + 1 > P.Z then (false, true, .inl .SEEK) else (false, false, .inl (.W (i + 1)))
  | .SEEK, false => (false, true, .inl .SEEK)
  | .SEEK, true => (true, true, .inl (.node P.root))
  | .BEEP, _ => (false, false, .inl (.BRK 0))
  | .Wr i, _ =>
      if i + 1 < P.cells.length then (P.cells.getD i false, false, .inl (.Wr (i + 1)))
      else (true, true, .inl (.node P.root))

/-- The machine as a fragment; it is left at the `exit` leaves (and at `halt`). -/
def mach (P : Prog) : Frag Q Bool := ⟨δ P, .Wr 0⟩

variable {P : Prog}

/-! ## Runs over constant cells -/

theorem reach_runR {E : Type} {A : Frag Q E} {q : Q} {b : Bool} (hq : A.δ q b = (b, true, .inl q)) :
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

theorem reach_runL {E : Type} {A : Frag Q E} {q : Q} {b : Bool} (hq : A.δ q b = (b, false, .inl q)) :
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
theorem Reach.cast_end {E : Type} {A : Frag Q E} {q q' : Q} {t t' : ℤ → Bool} {x y y' : ℤ} {k : ℕ}
    (r : Reach A q t x k q' t' y) (e : y = y') : Reach A q t x k q' t' y' := e ▸ r

/-- Rewrite the start tape of a `Reach`. -/
theorem Reach.cast_start {E : Type} {A : Frag Q E} {q q' : Q} {t t0 t' : ℤ → Bool} {x y : ℤ} {k : ℕ}
    (r : Reach A q t x k q' t' y) (e : t = t0) : Reach A q t0 x k q' t' y := e ▸ r

/-- Rewrite the end tape and position of a `Reach`. -/
theorem Reach.cast {E : Type} {A : Frag Q E} {q q' : Q} {t t' t'' : ℤ → Bool} {x y y' : ℤ} {k : ℕ}
    (r : Reach A q t x k q' t' y) (et : t' = t'') (e : y = y') : Reach A q t x k q' t'' y' :=
  et ▸ e ▸ r

theorem upd_same {t : ℤ → Bool} {x : ℤ} {b : Bool} (h : t x = b) : Function.update t x b = t := by
  rw [← h]; exact Function.update_eq_self _ _

/-- One step at a known cell, as `Reach`. -/
theorem step_at {E : Type} {A : Frag Q E} {q q' : Q} {t : ℤ → Bool} {x : ℤ} {s w d : Bool}
    (hs : t x = s) (hδ : A.δ q s = (w, d, .inl q')) :
    Reach A q t x 1 q' (Function.update t x w) (moveHead d x) :=
  Reach.step1 (by rw [hs]; exact hδ)

/-! ## Scanning the register file for the hole -/

/-- A pair of states that scans blocks to the right and stops at the first `00`:
`f` skips ones, `f0` has just seen one zero. From `f` inside a block (with `a` ones left)
followed by blocks `B` and then a zero, reach `f0` reading that zero. -/
theorem reach_scan {E : Type} {A : Frag Q E} {f f0 : Q}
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
theorem reach_pass {E : Type} {A : Frag Q E} {pd pc : Q}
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

/-! ## `INC`: fill the hole -/

/-- From `INCg` at the first gap cell, with the hole before block `v`: the hole becomes a
one of that block; the head ends on the last cell before the block in state `R1`. -/
theorem reach_inc (I : List Bool) (g w : ℕ) (A : List ℕ) (v : ℕ) (R : List Bool) :
    ∃ k, Reach (mach P) .INCg
      (tapeL (I ++ (List.replicate g false ++ (encL (w :: A) ++ false :: (blk v ++ R)))))
      I.length k .R1
      (tapeL (I ++ (List.replicate g false ++ (encL (w :: A) ++ (blk (v + 1) ++ R)))))
      (I.length + g + (encL (w :: A)).length - 1) := by
  set M := mach P
  set Y := I ++ List.replicate g false ++ encL (w :: A) with hY
  have e0 : I ++ (List.replicate g false ++ (encL (w :: A) ++ false :: (blk v ++ R))) =
      Y ++ false :: (blk v ++ R) := by simp [hY]
  rw [e0]
  set T0 := tapeL (Y ++ false :: (blk v ++ R))
  have r1 := reach_runR (A := M) (q := .INCg) (b := false) rfl g T0 I.length (fun i hi => by
    have := tapeL_rep I (encL (w :: A) ++ false :: (blk v ++ R)) g false hi
    simpa [T0, hY, List.append_assoc] using this)
  have h2 : T0 ((I.length : ℤ) + g) = true := by
    have hl : Y ++ false :: (blk v ++ R) = (I ++ List.replicate g false) ++ true ::
        (List.replicate w true ++ false :: (encL A ++ false :: (blk v ++ R))) := by
      simp [hY, blk, List.replicate_succ]
    simp only [T0, hl]
    exact tapeL_at' _ _ _ (by simp)
  have r2 := step_at (A := M) h2 (rfl : M.δ .INCg true = (true, true, .inl .INCf))
  rw [show Function.update T0 ((I.length : ℤ) + g) true = T0 by
    rw [← h2]; exact Function.update_eq_self _ _, moveHead_true] at r2
  obtain ⟨k3, r3⟩ := reach_scan (A := M) (f := .INCf) (f0 := .INCf0) rfl rfl rfl A w
    (I ++ List.replicate g false ++ [true]) (false :: (blk v ++ R))
  have e3 : I ++ List.replicate g false ++ [true] ++ (List.replicate w true ++ false ::
      (encL A ++ false :: (blk v ++ R))) = Y ++ false :: (blk v ++ R) := by
    simp [hY, blk, List.replicate_succ, rep_cons_eq]
  rw [e3] at r3
  have h4 : T0 (Y.length : ℤ) = false := tapeL_at _ _ _
  have r4 := step_at (A := M) h4 (rfl : M.δ .INCf0 false = (true, false, .inl .R1))
  rw [tapeL_update_mid, moveHead_false] at r4
  refine ⟨_, Reach.cast (((r1.trans r2).trans' r3 rfl (by simp; ring)).trans' r4 rfl
    (by simp [hY]; ring)) ?_ ?_⟩
  · congr 1; simp [hY, blk, List.replicate_succ]
  · simp [hY]; ring

/-! ## Walking left through the register file -/

/-- `a`/`az` walk left through blocks (`az` = just passed one zero). From the last cell of
`encL B ++ 1^c`, reach `a` on the cell just before the blocks. -/
theorem reach_walkL {E : Type} {A : Frag Q E} {a az : Q}
    (ha1 : A.δ a true = (true, false, .inl a)) (ha0 : A.δ a false = (false, false, .inl az))
    (hz1 : A.δ az true = (true, false, .inl a)) (Z R : List Bool) (c : ℕ) :
    ∀ B : List ℕ, ∃ k, Reach A a (tapeL (Z ++ (encL B ++ (List.replicate c true ++ R))))
      (Z.length + (encL B).length + c - 1) k a
      (tapeL (Z ++ (encL B ++ (List.replicate c true ++ R)))) (Z.length - 1) := by
  intro B
  set T := tapeL (Z ++ (encL B ++ (List.replicate c true ++ R)))
  -- first the `c` ones
  have r0 := reach_runL ha1 c T ((Z.length : ℤ) + (encL B).length + c - 1) (fun i hi => by
    have := tapeL_rep (Z ++ encL B) R c true (i := c - 1 - i) (by omega)
    simp only [List.append_assoc] at this
    convert this using 2; simp; omega)
  suffices h : ∀ B' B'' : List ℕ, B = B' ++ B'' → ∃ k, Reach A a T
      (Z.length + (encL B').length - 1) k a T (Z.length - 1) by
    obtain ⟨k, hk⟩ := h B [] (by simp)
    exact ⟨_, r0.trans' hk rfl (by push_cast; ring)⟩
  intro B'
  induction B' using List.reverseRecOn with
  | nil => intro B'' _; exact ⟨0, by simpa using Reach.refl A a T _⟩
  | append_singleton B0 b ih =>
    intro B'' hB
    obtain ⟨k, hk⟩ := ih (b :: B'') (by rw [hB]; simp)
    have hTl : T = tapeL ((Z ++ encL B0 ++ List.replicate (b + 1) true) ++ false ::
        (encL B'' ++ (List.replicate c true ++ R))) := by
      simp only [T, hB, encL_append, encL_cons, encL_nil, blk, List.append_assoc,
        List.append_nil, List.singleton_append, List.cons_append, List.nil_append]
    have hp : ((Z.length + (encL (B0 ++ [b])).length - 1 : ℤ)) =
        ((Z ++ encL B0 ++ List.replicate (b + 1) true).length : ℤ) := by
      simp [encL_append, blk]; ring
    have h1 : T ((Z.length + (encL (B0 ++ [b])).length - 1 : ℤ)) = false := by
      rw [hTl, hp]; exact tapeL_at _ _ _
    have r1 := step_at (A := A) h1 ha0
    rw [show Function.update T _ false = T by rw [← h1]; exact Function.update_eq_self _ _,
      moveHead_false] at r1
    have h2 : T ((Z.length + (encL (B0 ++ [b])).length - 1 : ℤ) - 1) = true := by
      rw [hTl, hp]
      have := tapeL_rep (Z ++ encL B0) (false :: (encL B'' ++ (List.replicate c true ++ R)))
        (b + 1) true (i := b) (by omega)
      simp only [List.append_assoc] at this ⊢
      convert this using 2; simp; ring
    have r2 := step_at (A := A) h2 hz1
    rw [show Function.update T _ true = T by rw [← h2]; exact Function.update_eq_self _ _,
      moveHead_false] at r2
    have r3 := reach_runL ha1 b T ((Z.length + (encL (B0 ++ [b])).length - 1 : ℤ) - 1 - 1)
      (fun i hi => by
        rw [hTl, hp]
        have := tapeL_rep (Z ++ encL B0) (false :: (encL B'' ++ (List.replicate c true ++ R)))
          (b + 1) true (i := b - 1 - i) (by omega)
        simp only [List.append_assoc] at this ⊢
        convert this using 2; simp; omega)
    exact ⟨_, ((r1.trans r2).trans r3).trans' hk rfl (by simp [encL_append, blk]; ring)⟩

/-! ## Return to the end mark -/

/-- Walk left from the last cell of `encL B ++ 1^c` to the end mark (at least two zeros of
gap), erase it and enter `X` on the cell before it. -/
theorem reach_ret {E : Type} {A : Frag Q E} {a az ag X : Q}
    (ha1 : A.δ a true = (true, false, .inl a)) (ha0 : A.δ a false = (false, false, .inl az))
    (hz1 : A.δ az true = (true, false, .inl a)) (hz0 : A.δ az false = (false, false, .inl ag))
    (hg0 : A.δ ag false = (false, false, .inl ag)) (hg1 : A.δ ag true = (false, false, .inl X))
    (I : List Bool) (g : ℕ) (hg : 2 ≤ g) (B : List ℕ) (c : ℕ) (R : List Bool) :
    ∃ k, Reach A a
      (tapeL (I ++ true :: (List.replicate g false ++ (encL B ++ (List.replicate c true ++ R)))))
      (I.length + 1 + g + (encL B).length + c - 1) k X
      (tapeL (I ++ false :: (List.replicate g false ++ (encL B ++ (List.replicate c true ++ R)))))
      (I.length - 1) := by
  set Z := I ++ true :: List.replicate g false with hZ
  set T := tapeL (I ++ true :: (List.replicate g false ++ (encL B ++
    (List.replicate c true ++ R))))
  have eT : T = tapeL (Z ++ (encL B ++ (List.replicate c true ++ R))) := by simp [T, hZ]
  obtain ⟨k1, r1⟩ := reach_walkL ha1 ha0 hz1 Z R c B
  rw [← eT] at r1
  have hgap : ∀ i < g, T ((I.length : ℤ) + 1 + i) = false := by
    intro i hi
    have := tapeL_rep (I ++ [true]) (encL B ++ (List.replicate c true ++ R)) g false hi
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    convert this using 2; simp
  have h2 : T ((Z.length : ℤ) - 1) = false := by
    have := hgap (g - 1) (by omega); convert this using 2; simp [hZ]; omega
  have r2 := step_at (A := A) h2 ha0
  rw [show Function.update T _ false = T by rw [← h2]; exact Function.update_eq_self _ _,
    moveHead_false] at r2
  have h3 : T ((Z.length : ℤ) - 1 - 1) = false := by
    have := hgap (g - 2) (by omega); convert this using 2; simp [hZ]; omega
  have r3 := step_at (A := A) h3 hz0
  rw [show Function.update T _ false = T by rw [← h3]; exact Function.update_eq_self _ _,
    moveHead_false] at r3
  have r4 := reach_runL hg0 (g - 2) T ((Z.length : ℤ) - 1 - 1 - 1) (fun i hi => by
    have := hgap (g - 3 - i) (by omega); convert this using 2; simp [hZ]; omega)
  have h5 : T ((Z.length : ℤ) - 1 - 1 - 1 - ((g - 2 : ℕ) : ℤ)) = true := by
    simp only [T]
    convert tapeL_at I (List.replicate g false ++ (encL B ++ (List.replicate c true ++ R))) true
      using 2
    simp [hZ]; omega
  have r5 := step_at (A := A) h5 hg1
  rw [moveHead_false] at r5
  have e5 : Function.update T ((Z.length : ℤ) - 1 - 1 - 1 - ((g - 2 : ℕ) : ℤ)) false =
      tapeL (I ++ false :: (List.replicate g false ++ (encL B ++
        (List.replicate c true ++ R)))) := by
    rw [show (Z.length : ℤ) - 1 - 1 - 1 - ((g - 2 : ℕ) : ℤ) = I.length by simp [hZ]; omega]
    exact tapeL_update_mid _ _ _ _
  rw [e5] at r5
  rw [show (I.length : ℤ) + 1 + g + (encL B).length + c - 1 =
    Z.length + (encL B).length + c - 1 by simp [hZ]; ring]
  refine ⟨_, Reach.cast_end ((((r1.trans' r2 rfl
    (by first | (simp [hZ]; done) | (simp [hZ]; ring))).trans r3).trans r4).trans r5) ?_⟩
  simp [hZ]; omega

theorem reach_ret1 (I : List Bool) (g : ℕ) (hg : 2 ≤ g) (B : List ℕ) (c : ℕ) (R : List Bool) :
    ∃ k, Reach (mach P) .R1
      (tapeL (I ++ true :: (List.replicate g false ++ (encL B ++ (List.replicate c true ++ R)))))
      (I.length + 1 + g + (encL B).length + c - 1) k (.BRK 0)
      (tapeL (I ++ false :: (List.replicate g false ++ (encL B ++ (List.replicate c true ++ R)))))
      (I.length - 1) :=
  reach_ret rfl rfl rfl rfl rfl rfl I g hg B c R

theorem reach_ret2 (I : List Bool) (g : ℕ) (hg : 2 ≤ g) (B : List ℕ) (c : ℕ) (R : List Bool) :
    ∃ k, Reach (mach P) .R2
      (tapeL (I ++ true :: (List.replicate g false ++ (encL B ++ (List.replicate c true ++ R)))))
      (I.length + 1 + g + (encL B).length + c - 1) k (.BRK 1)
      (tapeL (I ++ false :: (List.replicate g false ++ (encL B ++ (List.replicate c true ++ R)))))
      (I.length - 1) :=
  reach_ret rfl rfl rfl rfl rfl rfl I g hg B c R

/-! ## `DNZ` -/

/-- A full pass whose first step is taken by another state `s0` (same action as `pd`). -/
theorem reach_pass' {E : Type} {A : Frag Q E} {s0 pd pc : Q}
    (hs : A.δ s0 true = (false, true, .inl pc))
    (hd1 : A.δ pd true = (false, true, .inl pc)) (hc1 : A.δ pc true = (true, true, .inl pc))
    (hc0 : A.δ pc false = (true, true, .inl pd)) (w : ℕ) (B : List ℕ) (X R : List Bool) :
    ∃ k, Reach A s0 (tapeL (X ++ (encL (w :: B) ++ false :: R))) X.length k pd
      (tapeL (X ++ (false :: (encL (w :: B) ++ R)))) (X.length + (encL (w :: B)).length) := by
  have eL : X ++ (encL (w :: B) ++ false :: R) =
      X ++ true :: (List.replicate w true ++ false :: (encL B ++ false :: R)) := by
    simp [blk, List.replicate_succ]
  rw [eL]
  have r1 := step_at (A := A)
    (tapeL_at X (List.replicate w true ++ false :: (encL B ++ false :: R)) true) hs
  rw [tapeL_update_mid, moveHead_true] at r1
  have r2 := reach_runR hc1 w
    (tapeL ((X ++ [false]) ++ (List.replicate w true ++ false :: (encL B ++ false :: R))))
    ((X.length : ℤ) + 1) (fun i hi => by
      have := tapeL_rep (X ++ [false]) (false :: (encL B ++ false :: R)) w true hi
      simpa using this)
  rw [show (X ++ [false]) ++ (List.replicate w true ++ false :: (encL B ++ false :: R)) =
    X ++ false :: (List.replicate w true ++ false :: (encL B ++ false :: R)) by simp] at r2
  have hz : tapeL (X ++ false :: (List.replicate w true ++ false :: (encL B ++ false :: R)))
      ((X.length : ℤ) + 1 + w) = false := by
    have := tapeL_at (X ++ [false] ++ List.replicate w true) (encL B ++ false :: R) false
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    convert this using 2; simp; ring
  have r3 := step_at (A := A) hz hc0
  have eu : Function.update (tapeL (X ++ false :: (List.replicate w true ++ false ::
      (encL B ++ false :: R)))) ((X.length : ℤ) + 1 + w) true =
      tapeL ((X ++ false :: List.replicate (w + 1) true) ++ (encL B ++ false :: R)) := by
    have := tapeL_update_mid (X ++ false :: List.replicate w true) (encL B ++ false :: R)
      false true
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    rw [show ((X ++ false :: List.replicate w true).length : ℤ) = (X.length : ℤ) + 1 + w by
      simp; ring] at this
    rw [this, List.replicate_succ']; simp
  rw [eu, moveHead_true] at r3
  obtain ⟨k, r4⟩ := reach_pass hd1 hc1 hc0 B (X ++ false :: List.replicate (w + 1) true) R
  refine ⟨_, Reach.cast (((r1.trans r2).trans r3).trans' r4 ?_ ?_) ?_ ?_⟩
  · simp
  · simp; ring
  · simp [blk, List.replicate_succ]
  · simp [blk]; ring

/-- The last nonempty run of ones of a block list. -/
theorem encL_last (w : ℕ) (A : List ℕ) :
    ∃ B c, encL (w :: A) = encL B ++ (List.replicate (c + 1) true ++ [false]) := by
  induction A using List.reverseRecOn generalizing w with
  | nil => exact ⟨[], w, by simp [blk]⟩
  | append_singleton A b _ => exact ⟨w :: A, b, by rw [← List.cons_append, encL_append]; simp [blk]⟩

/-- Value at the end of a shifted block list: the last cell of `encL (w :: A)` is `0`. -/
theorem tapeL_encL_last (X : List Bool) (w : ℕ) (A : List ℕ) (R : List Bool) :
    tapeL (X ++ (false :: (encL (w :: A) ++ R))) ((X.length : ℤ) + (encL (w :: A)).length) =
      false := by
  obtain ⟨B, c, hB⟩ := encL_last w A
  rw [hB]
  have := tapeL_at (X ++ false :: (encL B ++ List.replicate (c + 1) true)) R false
  simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
  convert this using 2; simp; ring

/-- `dnz` on a register with value `0`: the hole disappears (the gap grows by one), and the
machine returns with `break 1`. -/
theorem reach_dnz0 (I : List Bool) (g : ℕ) (hg : 1 ≤ g) (w : ℕ) (A : List ℕ) (R : List Bool) :
    ∃ k, Reach (mach P) .DNZg
      (tapeL (I ++ true :: (List.replicate g false ++ (encL (w :: A) ++ false :: (blk 0 ++ R)))))
      (I.length + 1) k (.BRK 1)
      (tapeL (I ++ false :: (List.replicate (g + 1) false ++ (encL (w :: A) ++ (blk 0 ++ R)))))
      (I.length - 1) := by
  set M := mach P
  set X0 := I ++ true :: List.replicate g false with hX0
  have e0 : I ++ true :: (List.replicate g false ++ (encL (w :: A) ++ false :: (blk 0 ++ R))) =
      X0 ++ (encL (w :: A) ++ false :: (blk 0 ++ R)) := by simp [hX0]
  rw [e0]
  have r1 := reach_runR (A := M) (q := .DNZg) (b := false) rfl g
    (tapeL (X0 ++ (encL (w :: A) ++ false :: (blk 0 ++ R)))) ((I.length : ℤ) + 1)
    (fun i hi => by
      have := tapeL_rep (I ++ [true]) (encL (w :: A) ++ false :: (blk 0 ++ R)) g false hi
      simp only [List.append_assoc, List.cons_append, List.nil_append] at this
      convert this using 2 <;> simp [hX0])
  obtain ⟨k2, r2⟩ := reach_pass' (A := M) (s0 := .DNZg) (pd := .Pd1) (pc := .Pc1) rfl rfl rfl rfl
    w A X0 (blk 0 ++ R)
  have r3 := step_at (A := M) (tapeL_encL_last X0 w A (blk 0 ++ R))
    (rfl : M.δ .Pd1 false = (false, true, .inl .C1))
  rw [upd_same (tapeL_encL_last X0 w A (blk 0 ++ R)), moveHead_true] at r3
  set T1 := tapeL (X0 ++ (false :: (encL (w :: A) ++ (blk 0 ++ R))))
  have hY1 : T1 ((X0.length : ℤ) + (encL (w :: A)).length + 1) = true := by
    have := tapeL_at (X0 ++ false :: encL (w :: A)) (false :: R) true
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    simp only [T1, blk, List.replicate, List.cons_append, List.nil_append]
    convert this using 2; simp; ring
  have r4 := step_at (A := M) hY1 (rfl : M.δ .C1 true = (true, true, .inl .C2))
  rw [show Function.update T1 _ true = T1 by rw [← hY1]; exact Function.update_eq_self _ _,
    moveHead_true] at r4
  have hY2 : T1 ((X0.length : ℤ) + (encL (w :: A)).length + 1 + 1) = false := by
    have := tapeL_at (X0 ++ false :: encL (w :: A) ++ [true]) R false
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    simp only [T1, blk, List.replicate, List.cons_append, List.nil_append]
    convert this using 2; simp; ring
  have r5 := step_at (A := M) hY2 (rfl : M.δ .C2 false = (false, false, .inl .R2))
  rw [show Function.update T1 _ false = T1 by rw [← hY2]; exact Function.update_eq_self _ _,
    moveHead_false] at r5
  obtain ⟨k6, r6⟩ := reach_ret2 (P := P) I (g + 1) (by omega) (w :: A) 1 (false :: R)
  have e6 : I ++ true :: (List.replicate (g + 1) false ++ (encL (w :: A) ++
      (List.replicate 1 true ++ false :: R))) = X0 ++ (false :: (encL (w :: A) ++ (blk 0 ++ R))) := by
    simp [hX0, blk, List.replicate_succ']
  rw [e6] at r6
  refine ⟨_, Reach.cast ((((r1.trans' r2 rfl (by simp [hX0]; ring)).trans r3).trans r4).trans'
    (r5.trans' r6 rfl (by simp [hX0]; ring)) rfl (by ring)) ?_ rfl⟩
  simp [hX0, blk, List.replicate_succ']

theorem blk_succ2 (u : ℕ) : blk (u + 1) = true :: true :: (List.replicate u true ++ [false]) := by
  simp [blk, List.replicate_succ]

/-- `dnz` on a register with value `u + 1`: two passes remove the hole and one unit (the gap
grows by two), and the machine returns with `break 0` (advance). -/
theorem reach_dnzS (I : List Bool) (g : ℕ) (hg : 1 ≤ g) (w : ℕ) (A : List ℕ) (u : ℕ)
    (R : List Bool) :
    ∃ k, Reach (mach P) .DNZg
      (tapeL (I ++ true :: (List.replicate g false ++ (encL (w :: A) ++ false ::
        (blk (u + 1) ++ R)))))
      (I.length + 1) k (.BRK 0)
      (tapeL (I ++ false :: (List.replicate (g + 2) false ++ (encL (w :: A) ++ (blk u ++ R)))))
      (I.length - 1) := by
  set M := mach P
  set X0 := I ++ true :: List.replicate g false with hX0
  have e0 : I ++ true :: (List.replicate g false ++ (encL (w :: A) ++ false ::
      (blk (u + 1) ++ R))) = X0 ++ (encL (w :: A) ++ false :: (blk (u + 1) ++ R)) := by
    simp [hX0]
  rw [e0]
  have r1 := reach_runR (A := M) (q := .DNZg) (b := false) rfl g
    (tapeL (X0 ++ (encL (w :: A) ++ false :: (blk (u + 1) ++ R)))) ((I.length : ℤ) + 1)
    (fun i hi => by
      have := tapeL_rep (I ++ [true]) (encL (w :: A) ++ false :: (blk (u + 1) ++ R)) g false hi
      simp only [List.append_assoc, List.cons_append] at this
      convert this using 2 <;> simp [hX0])
  obtain ⟨k2, r2⟩ := reach_pass' (A := M) (s0 := .DNZg) (pd := .Pd1) (pc := .Pc1) rfl rfl rfl rfl
    w A X0 (blk (u + 1) ++ R)
  have r3 := step_at (A := M) (tapeL_encL_last X0 w A (blk (u + 1) ++ R))
    (rfl : M.δ .Pd1 false = (false, true, .inl .C1))
  rw [upd_same (tapeL_encL_last X0 w A (blk (u + 1) ++ R)), moveHead_true] at r3
  set T1 := tapeL (X0 ++ (false :: (encL (w :: A) ++ (blk (u + 1) ++ R))))
  have eT1 : T1 = tapeL ((X0 ++ false :: encL (w :: A)) ++ true :: true ::
      (List.replicate u true ++ false :: R)) := by
    simp only [T1, blk_succ2]; simp
  have hY1 : T1 ((X0.length : ℤ) + (encL (w :: A)).length + 1) = true := by
    rw [eT1]; exact tapeL_at' _ _ _ (by simp; ring)
  have r4 := step_at (A := M) hY1 (rfl : M.δ .C1 true = (true, true, .inl .C2))
  rw [upd_same hY1, moveHead_true] at r4
  have hY2 : T1 ((X0.length : ℤ) + (encL (w :: A)).length + 1 + 1) = true := by
    rw [eT1]
    have := tapeL_at ((X0 ++ false :: encL (w :: A)) ++ [true])
      (List.replicate u true ++ false :: R) true
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
    convert this using 2; simp; ring
  have r5 := step_at (A := M) hY2 (rfl : M.δ .C2 true = (true, false, .inl .C3))
  rw [upd_same hY2, moveHead_false,
    show (X0.length : ℤ) + (encL (w :: A)).length + 1 + 1 - 1 =
      (X0.length : ℤ) + (encL (w :: A)).length + 1 by ring] at r5
  -- remove the first one of the block: a new hole
  have r6 := step_at (A := M) hY1 (rfl : M.δ .C3 true = (false, false, .inl .WL))
  set T2 := tapeL ((X0 ++ [false]) ++ (encL (w :: A) ++ false :: (blk u ++ R))) with hT2
  have eT2 : Function.update T1 ((X0.length : ℤ) + (encL (w :: A)).length + 1) false = T2 := by
    have := tapeL_update_mid (X0 ++ false :: encL (w :: A)) (blk u ++ R) true false
    rw [show ((X0 ++ false :: encL (w :: A)).length : ℤ) =
      (X0.length : ℤ) + (encL (w :: A)).length + 1 by simp; ring] at this
    rw [eT1]
    convert this using 2
    · simp [blk, List.replicate_succ]
    · simp [hT2]
  rw [eT2, moveHead_false] at r6
  -- walk back to the gap
  obtain ⟨k7, r7⟩ := reach_walkL (A := M) (a := .WL) (az := .WLz) rfl rfl rfl (X0 ++ [false])
    (false :: (blk u ++ R)) 0 (w :: A)
  rw [show (X0 ++ [false]) ++ (encL (w :: A) ++ (List.replicate 0 true ++ false :: (blk u ++ R))) =
    (X0 ++ [false]) ++ (encL (w :: A) ++ false :: (blk u ++ R)) by simp] at r7
  have hz1 : T2 (((X0 ++ [false]).length : ℤ) - 1) = false := by
    have := tapeL_at X0 (encL (w :: A) ++ false :: (blk u ++ R)) false
    simp only [hT2, List.append_assoc, List.cons_append, List.nil_append] at this ⊢
    convert this using 2; simp
  have r8 := step_at (A := M) hz1 (rfl : M.δ .WL false = (false, false, .inl .WLz))
  rw [upd_same hz1, moveHead_false] at r8
  obtain ⟨I0, hI0⟩ : ∃ I0, X0 = I0 ++ [false] := ⟨I ++ true :: List.replicate (g - 1) false, by
    rw [hX0, show g = (g - 1) + 1 by omega, List.replicate_succ']; simp⟩
  have hz2 : T2 (((X0 ++ [false]).length : ℤ) - 1 - 1) = false := by
    have := tapeL_at I0 (false :: (encL (w :: A) ++ false :: (blk u ++ R))) false
    simp only [hT2, hI0, List.append_assoc, List.cons_append, List.nil_append] at this ⊢
    convert this using 2; simp; ring
  have r9 := step_at (A := M) hz2 (rfl : M.δ .WLz false = (false, true, .inl .SK))
  rw [upd_same hz2, moveHead_true] at r9
  have r10 := step_at (A := M) hz1 (rfl : M.δ .SK false = (false, true, .inl .SK))
  rw [upd_same hz1, moveHead_true] at r10
  -- second pass
  obtain ⟨k11, r11⟩ := reach_pass' (A := M) (s0 := .SK) (pd := .Pd2) (pc := .Pc2) rfl rfl rfl rfl
    w A (X0 ++ [false]) (blk u ++ R)
  have h12 := tapeL_encL_last (X0 ++ [false]) w A (blk u ++ R)
  have r12 := step_at (A := M) h12 (rfl : M.δ .Pd2 false = (false, false, .inl .R1))
  rw [upd_same h12, moveHead_false] at r12
  -- return
  obtain ⟨B, c, hB⟩ := encL_last w A
  obtain ⟨k13, r13⟩ := reach_ret1 (P := P) I (g + 2) (by omega) B (c + 1) (false :: (blk u ++ R))
  have e13 : I ++ true :: (List.replicate (g + 2) false ++ (encL B ++
      (List.replicate (c + 1) true ++ false :: (blk u ++ R)))) =
      (X0 ++ [false]) ++ (false :: (encL (w :: A) ++ (blk u ++ R))) := by
    rw [hB]; simp [hX0, List.replicate_succ']
  rw [e13] at r13
  have hlen : (encL (w :: A)).length = (encL B).length + c + 2 := by rw [hB]; simp; ring
  have c1 := r1.trans' r2 rfl (by simp [hX0]; ring)
  have c2 := (((c1.trans r3).trans r4).trans r5).trans r6
  have c3 := c2.trans' r7 rfl (by simp; ring)
  have c4 := ((c3.trans r8).trans' r9 rfl (by simp)).trans' r10 rfl (by simp)
  have c5 := (c4.trans' r11 rfl (by simp)).trans r12
  refine ⟨_, Reach.cast (c5.trans' r13 rfl ?_) ?_ rfl⟩
  · rw [hlen]; simp [hX0]; ring
  · rw [hB]; simp [List.replicate_succ']

/-! ## The instruction pointer: break and continue -/

/-- `BRK k` on the path `p` (head on its last bit, marker at cell `0`) realises `IPT.brk`:
it ends in `W 0` one cell left of the last bit of the new path, cleared bits become `0`. -/
theorem reach_brk (Rest : List Bool) :
    ∀ (p : List Bool) (k : ℕ) (p' : List Bool), IPT.brk k p = some p' →
      ∃ n, Reach (mach P) (.BRK k) (tapeL (true :: (p ++ Rest))) p.length n (.W 0)
        (tapeL (true :: (p' ++ (List.replicate (p.length - p'.length) false ++ Rest))))
        (p'.length - 1) := by
  intro p
  induction p using List.reverseRecOn generalizing Rest with
  | nil => intro k p' h; simp [IPT.brk, IPT.brkR] at h
  | append_singleton p0 b ih =>
    intro k p' h
    have hb : tapeL (true :: (p0 ++ [b] ++ Rest)) ((p0 ++ [b]).length : ℤ) = b := by
      have := tapeL_at (true :: p0) Rest b
      simp only [List.cons_append, List.append_assoc, List.singleton_append] at this ⊢
      convert this using 2 <;> simp
    cases b with
    | true =>
      rw [IPT.brk_true] at h
      have r1 := step_at (A := mach P) (q := .BRK k) (q' := .BRK k) (w := false) (d := false) hb (by simp [mach, δ, brkT])
      rw [moveHead_false] at r1
      have eu : Function.update (tapeL (true :: (p0 ++ [true] ++ Rest)))
          ((p0 ++ [true]).length : ℤ) false = tapeL (true :: (p0 ++ (false :: Rest))) := by
        have := tapeL_update_mid (true :: p0) Rest true false
        simp only [List.cons_append, List.append_assoc, List.singleton_append] at this ⊢
        convert this using 2 <;> simp
      rw [eu] at r1
      obtain ⟨n, hn⟩ := ih (false :: Rest) k p' h
      have hl : p'.length ≤ p0.length := by
        obtain ⟨j, hj⟩ := IPT.brk_length k p0 p' h; omega
      refine ⟨_, Reach.cast (r1.trans' hn rfl (by simp)) ?_ rfl⟩
      congr 1; simp only [List.cons_append, List.append_assoc, List.length_append,
        List.length_singleton]
      rw [show p0.length + 1 - p'.length = (p0.length - p'.length) + 1 by omega,
        List.replicate_succ']; simp
    | false =>
      cases k with
      | zero =>
        rw [IPT.brk_false0, Option.some.injEq] at h
        subst h
        have r1 := step_at (A := mach P) (q := .BRK 0) (q' := .W 0) (w := true) (d := false) hb (by simp [mach, δ, brkT])
        rw [moveHead_false] at r1
        have eu : Function.update (tapeL (true :: (p0 ++ [false] ++ Rest)))
            ((p0 ++ [false]).length : ℤ) true = tapeL (true :: (p0 ++ [true] ++ Rest)) := by
          have := tapeL_update_mid (true :: p0) Rest false true
          simp only [List.cons_append, List.append_assoc, List.singleton_append] at this ⊢
          convert this using 2 <;> simp
        rw [eu] at r1
        exact ⟨1, Reach.cast r1 (by simp) (by simp)⟩
      | succ k =>
        rw [IPT.brk_false] at h
        have r1 := step_at (A := mach P) (q := .BRK (k + 1)) (q' := .BRK k) (w := false) (d := false) hb (by simp [mach, δ, brkT])
        rw [moveHead_false] at r1
        have eu : Function.update (tapeL (true :: (p0 ++ [false] ++ Rest)))
            ((p0 ++ [false]).length : ℤ) false = tapeL (true :: (p0 ++ (false :: Rest))) := by
          rw [upd_same hb]; simp
        rw [eu] at r1
        obtain ⟨n, hn⟩ := ih (false :: Rest) k p' h
        have hl : p'.length ≤ p0.length := by
          obtain ⟨j, hj⟩ := IPT.brk_length k p0 p' h; omega
        refine ⟨_, Reach.cast (r1.trans' hn rfl (by simp)) ?_ rfl⟩
        congr 1; simp only [List.cons_append, List.append_assoc, List.length_append,
          List.length_singleton]
        rw [show p0.length + 1 - p'.length = (p0.length - p'.length) + 1 by omega,
          List.replicate_succ']; simp

/-- `CONT k` (`k ≥ 1`, at least `k` ones on the path) realises `IPT.contR`: it ends in `W 0`
on the last bit of the remaining path. -/
theorem reach_cont (Rest : List Bool) :
    ∀ (p : List Bool) (k : ℕ), 1 ≤ k → k ≤ p.count true →
      (P.trap = true → (p.reverse.take k).all id = true) →
      ∃ n, Reach (mach P) (.CONT k) (tapeL (true :: (p ++ Rest))) p.length n (.W 0)
        (tapeL (true :: ((IPT.contR k p.reverse).reverse ++
          (List.replicate (p.length - (IPT.contR k p.reverse).length) false ++ Rest))))
        (IPT.contR k p.reverse).length := by
  intro p
  induction p using List.reverseRecOn generalizing Rest with
  | nil => intro k hk hc _; simp at hc; omega
  | append_singleton p0 b ih =>
    intro k hk hc htr
    have hb : tapeL (true :: (p0 ++ [b] ++ Rest)) ((p0 ++ [b]).length : ℤ) = b := by
      have := tapeL_at (true :: p0) Rest b
      simp only [List.cons_append, List.append_assoc] at this ⊢
      convert this using 2 <;> simp
    have hlen : ∀ (k : ℕ) (s : List Bool), (IPT.contR k s).length ≤ s.length := by
      intro k s
      induction s generalizing k with
      | nil => cases k <;> simp [IPT.contR]
      | cons c s ihs =>
        rcases k with _ | _ | k
        · simp [IPT.contR]
        · have := ihs 1; cases c <;> simp [IPT.contR] <;> omega
        · have := ihs (k + 1); have := ihs (k + 1 + 1); cases c <;> simp [IPT.contR] <;> omega
    have eclr : Function.update (tapeL (true :: (p0 ++ [b] ++ Rest)))
        ((p0 ++ [b]).length : ℤ) false = tapeL (true :: (p0 ++ (false :: Rest))) := by
      have := tapeL_update_mid (true :: p0) Rest b false
      simp only [List.cons_append, List.append_assoc] at this ⊢
      convert this using 2 <;> simp
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    cases b with
    | false =>
      have htf : P.trap = false := by
        cases h : P.trap
        · rfl
        · have := htr h; simp at this
      have r1 := step_at (A := mach P) (q := .CONT (j + 1)) (q' := .CONT (j + 1)) (w := false)
        (d := false) hb (by simp [mach, δ, contT, htf])
      rw [eclr, moveHead_false] at r1
      obtain ⟨n, hn⟩ := ih (false :: Rest) (j + 1) hk (by simpa using hc)
        (fun h => absurd h (by simp [htf]))
      have hl := hlen (j + 1) p0.reverse
      simp only [List.length_reverse] at hl
      refine ⟨_, Reach.cast (r1.trans' hn rfl (by simp)) ?_ ?_⟩
      · congr 1
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
          IPT.contR, List.length_append, List.length_singleton, List.cons_append,
          List.append_assoc, List.nil_append]
        rw [show p0.length + 1 - (IPT.contR (j + 1) p0.reverse).length =
          (p0.length - (IPT.contR (j + 1) p0.reverse).length) + 1 by omega,
          List.replicate_succ']; simp
      · simp [IPT.contR]
    | true =>
      cases j with
      | zero =>
        have r1 := step_at (A := mach P) (q := .CONT 1) (q' := .W 0) (w := false) (d := false)
          hb (by simp [mach, δ, contT])
        rw [eclr, moveHead_false] at r1
        refine ⟨1, Reach.cast r1 ?_ ?_⟩
        · simp [IPT.contR]
        · simp [IPT.contR]
      | succ j =>
        have r1 := step_at (A := mach P) (q := .CONT (j + 2)) (q' := .CONT (j + 1)) (w := false)
          (d := false) hb (by simp [mach, δ, contT])
        rw [eclr, moveHead_false] at r1
        obtain ⟨n, hn⟩ := ih (false :: Rest) (j + 1) (by omega) (by simp at hc; omega)
          (fun h => by
            have := htr h
            simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.take_succ_cons, List.all_cons] at this
            simp only [Bool.and_eq_true] at this
            exact this.2)
        have hl := hlen (j + 1) p0.reverse
        simp only [List.length_reverse] at hl
        refine ⟨_, Reach.cast (r1.trans' hn rfl (by simp)) ?_ ?_⟩
        · congr 1
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
            IPT.contR, List.length_append, List.length_singleton, List.cons_append,
            List.append_assoc, List.nil_append]
          rw [show p0.length + 1 - (IPT.contR (j + 1) p0.reverse).length =
            (p0.length - (IPT.contR (j + 1) p0.reverse).length) + 1 by omega,
            List.replicate_succ']; simp
        · simp [IPT.contR]

/-! ## Back to the root -/

/-- Number of trailing zeros. -/
def trail (p : List Bool) : ℕ := (p.reverse.takeWhile (· = false)).length

/-- No run of more than `Z` zeros. -/
def RunLe (Z : ℕ) (p : List Bool) : Prop := ∀ n ≤ p.length, trail (p.take n) ≤ Z

theorem RunLe.take {Z : ℕ} {p : List Bool} (h : RunLe Z p) (m : ℕ) : RunLe Z (p.take m) := by
  intro n hn
  rw [List.take_take]
  simp only [List.length_take] at hn
  exact h _ (by omega)

/-- Left of the marker: `Z + 1` zeros, then `SEEK` returns to the marker and enters the root. -/
theorem reach_seek (T : ℤ → Bool) (hneg : ∀ x : ℤ, x < 0 → T x = false) (h0 : T 0 = true) :
    ∃ n, Reach (mach P) (.W 0) T (-1) n (.node P.root) T 1 := by
  have key : ∀ m, m ≤ P.Z → ∃ n, Reach (mach P) (.W (P.Z - m)) T (-((P.Z - m : ℕ) : ℤ) - 1) n
      .SEEK T (-(P.Z : ℤ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hz := hneg (-((P.Z - 0 : ℕ) : ℤ) - 1) (by omega)
      have r := step_at (A := mach P) (q := .W (P.Z - 0)) (q' := .SEEK) (w := false) (d := true)
        hz (by simp [mach, δ])
      rw [upd_same hz, moveHead_true] at r
      exact ⟨1, Reach.cast_end r (by simp)⟩
    | succ m ih =>
      intro hm
      have hz := hneg (-((P.Z - (m + 1) : ℕ) : ℤ) - 1) (by omega)
      have r := step_at (A := mach P) (q := .W (P.Z - (m + 1))) (q' := .W (P.Z - m)) (w := false)
        (d := false) hz (by
          simp only [mach, δ]
          rw [ite_eq_right (by omega), show P.Z - (m + 1) + 1 = P.Z - m by omega])
      rw [upd_same hz, moveHead_false] at r
      obtain ⟨n, hn⟩ := ih (by omega)
      exact ⟨_, r.trans' hn rfl (by push_cast; omega)⟩
  obtain ⟨n1, r1⟩ := key P.Z le_rfl
  simp only [Nat.sub_self, Nat.cast_zero, neg_zero, zero_sub] at r1
  have r2 := reach_runR (A := mach P) (q := .SEEK) (b := false) (by simp [mach, δ]) P.Z T
    (-(P.Z : ℤ)) (fun i hi => hneg _ (by omega))
  have r3 := step_at (A := mach P) (q := .SEEK) (q' := .node P.root) (w := true) (d := true)
    (x := -(P.Z : ℤ) + P.Z) (by simpa using h0) (by simp [mach, δ])
  rw [upd_same (by simpa using h0), moveHead_true] at r3
  exact ⟨_, Reach.cast_end ((r1.trans r2).trans r3) (by ring)⟩

theorem trail_true (p : List Bool) : trail (p ++ [true]) = 0 := by simp [trail]
theorem trail_false (p : List Bool) : trail (p ++ [false]) = trail p + 1 := by simp [trail]

theorem RunLe.init {Z : ℕ} {p : List Bool} {b : Bool} (h : RunLe Z (p ++ [b])) : RunLe Z p := by
  have := h.take p.length; simpa using this

theorem RunLe.trail_le {Z : ℕ} {p : List Bool} (h : RunLe Z p) : trail p ≤ Z := by
  have := h p.length le_rfl; simpa using this

/-- `W i` walks left over the path (no run longer than `Z`) and the marker, then `SEEK`
enters the root with the head on the first path cell. -/
theorem reach_walk (Rest : List Bool) :
    ∀ (p : List Bool) (i : ℕ), RunLe P.Z p → i + trail p ≤ P.Z →
      ∃ n, Reach (mach P) (.W i) (tapeL (true :: (p ++ Rest))) p.length n (.node P.root)
        (tapeL (true :: (p ++ Rest))) 1 := by
  intro p
  induction p using List.reverseRecOn generalizing Rest with
  | nil =>
    intro i _ _
    have h0 : tapeL (true :: ([] ++ Rest)) 0 = true := by simp [tapeL]
    have r1 := step_at (A := mach P) (q := .W i) (q' := .W 0) (w := true) (d := false) h0
      (by simp [mach, δ])
    rw [upd_same h0, moveHead_false] at r1
    obtain ⟨n, hn⟩ := reach_seek (P := P) (tapeL (true :: ([] ++ Rest)))
      (fun x hx => tapeL_blank _ (.inl hx)) h0
    exact ⟨_, r1.trans' hn rfl (by simp)⟩
  | append_singleton p0 b ih =>
    intro i hR hi
    have hb : tapeL (true :: (p0 ++ [b] ++ Rest)) ((p0 ++ [b]).length : ℤ) = b := by
      have := tapeL_at (true :: p0) Rest b
      simp only [List.cons_append, List.append_assoc] at this ⊢
      convert this using 2 <;> simp
    have e : true :: (p0 ++ [b] ++ Rest) = true :: (p0 ++ (b :: Rest)) := by simp
    rw [e] at hb ⊢
    cases b with
    | true =>
      have r1 := step_at (A := mach P) (q := .W i) (q' := .W 0) (w := true) (d := false) hb
        (by simp [mach, δ])
      rw [upd_same hb, moveHead_false] at r1
      obtain ⟨n, hn⟩ := ih (true :: Rest) 0 hR.init (by simpa using hR.init.trail_le)
      exact ⟨_, r1.trans' hn rfl (by simp)⟩
    | false =>
      rw [trail_false] at hi
      have r1 := step_at (A := mach P) (q := .W i) (q' := .W (i + 1)) (w := false) (d := false)
        hb (by simp only [mach, δ]; rw [ite_eq_right (by omega)])
      rw [upd_same hb, moveHead_false] at r1
      obtain ⟨n, hn⟩ := ih (false :: Rest) (i + 1) hR.init (by omega)
      exact ⟨_, r1.trans' hn rfl (by simp)⟩

/-! ## Dispatch: descending the DAG -/

/-- `Den P g u`: the table entry `g` denotes the tree `u`. -/
inductive Den (P : Prog) : Tg → IPT.T → Prop
  | leaf (l : IPT.Lf) : Den P (.leaf l) (.leaf l)
  | nil : Den P (.leaf .halt) .nil
  | node {i : ℕ} {a b : IPT.T} {ta tb : Tg} :
      P.tbl.getD i (.leaf .halt, .leaf .halt) = (ta, tb) → Den P ta a → Den P tb b →
      Den P (.node i) (.cons a b)

/-- Descending from `node i` along the cells that spell the descent path `q` of `u`
reaches the last node, about to read the last bit; its chosen child is the leaf. -/
theorem reach_descend (T : ℤ → Bool) :
    ∀ (u : IPT.T) (i : ℕ) (p : List Bool) (x : ℤ), Den P (.node i) u →
      (∀ j < (IPT.descend u p).2.length, T (x + j) = (IPT.descend u p).2.getD j false) →
      ∃ n i' b, Reach (mach P) (.node i) T x n (.node i') T
        (x + (IPT.descend u p).2.length - 1) ∧ T (x + (IPT.descend u p).2.length - 1) = b ∧
        (mach P).δ (.node i') b = into P b (.leaf (IPT.descend u p).1)
  | .nil, _, _, _, h, _ => by cases h
  | .leaf _, _, _, _, h, _ => by cases h
  | .cons a c, i, p, x, h, hT => by
    cases h with
    | node htb ha hc =>
      rename_i ta tc
      -- the bit read here
      set bit := p.headD false with hbit
      have hdes : IPT.descend (.cons a c) p =
          ((IPT.descend (if bit then c else a) p.tail).1,
            bit :: (IPT.descend (if bit then c else a) p.tail).2) := by
        cases p <;> simp [IPT.descend, hbit]
      rw [hdes] at hT ⊢
      have hx : T x = bit := by simpa using hT 0 (by simp)
      have hδ : (mach P).δ (.node i) bit = into P bit (if bit then tc else ta) := by
        simp only [mach, δ, htb]
      -- case on the child
      have hchild : Den P (if bit then tc else ta) (if bit then c else a) := by
        cases bit <;> simpa
      generalize (if bit then tc else ta) = tg at hδ hchild
      generalize hv : (if bit then c else a) = v at hchild hT ⊢
      cases hchild with
      | leaf l =>
        refine ⟨0, i, bit, ?_, ?_, ?_⟩
        · simpa [IPT.descend] using Reach.refl (mach P) (.node i) T x
        · simpa [IPT.descend] using hx
        · simpa [IPT.descend] using hδ
      | nil =>
        refine ⟨0, i, bit, ?_, ?_, ?_⟩
        · simpa [IPT.descend] using Reach.refl (mach P) (.node i) T x
        · simpa [IPT.descend] using hx
        · simpa [IPT.descend] using hδ
      | node hj hva hvb =>
        rename_i j va vb tva tvb
        have r1 := step_at (A := mach P) (q' := .node j) hx (by rw [hδ]; rfl)
        rw [upd_same hx, moveHead_true] at r1
        obtain ⟨n, i', b, hr, hb, hd⟩ := reach_descend T (.cons va vb) j p.tail (x + 1)
          (.node hj hva hvb) (fun k hk => by
            have := hT (k + 1) (by simp; omega)
            simpa [add_assoc, add_comm (1 : ℤ)] using this)
        refine ⟨_, i', b, Reach.cast_end (r1.trans hr) (by simp; ring), ?_, hd⟩
        convert hb using 2; simp; ring
termination_by u => sizeOf u
decreasing_by
  all_goals
    split_ifs at hv <;> subst hv <;> simp_wf <;> omega

/-! ## The selection chain and first-step substitution -/

/-- `D op k` reads `c < k` counter ones. -/
theorem reach_chain (op : Bool) (T : ℤ → Bool) (y : ℤ) :
    ∀ (c k : ℕ), c < k → (∀ j < c, T (y + j) = true) →
      Reach (mach P) (.D op k) T y c (.D op (k - c)) T (y + c)
  | 0, k, _, _ => by simpa using Reach.refl (mach P) (.D op k) T y
  | c + 1, k, hc, h => by
    have h0 : T y = true := by simpa using h 0 (by omega)
    have r1 := step_at (A := mach P) (q := .D op k) (q' := .D op (k - 1)) (w := true) (d := true)
      h0 (by simp only [mach, δ]; rw [ite_eq_right (by omega)])
    rw [upd_same h0, moveHead_true] at r1
    have r2 := reach_chain op T (y + 1) c (k - 1) (by omega) (fun j hj => by
      have := h (j + 1) (by omega); simpa [add_assoc, add_comm (1 : ℤ)] using this)
    have := r1.trans r2
    rw [show k - 1 - c = k - (c + 1) by omega, show y + 1 + (c : ℤ) = y + ((c + 1 : ℕ) : ℤ) by
      push_cast; ring, show 1 + c = c + 1 by omega] at this
    exact this

/-- A run whose first step is taken by another state with the same action on the current
cell. -/
theorem Reach.swap_first {E : Type} {A : Frag Q E} {q q0 q' : Q} {T T' : ℤ → Bool} {x x' : ℤ} {n : ℕ}
    (h : A.δ q (T x) = A.δ q0 (T x)) (r : Reach A q0 T x (n + 1) q' T' x') :
    Reach A q T x (n + 1) q' T' x' := by
  have hs : A.step ⟨.inl q, T, x⟩ = A.step ⟨.inl q0, T, x⟩ := by
    simp only [Frag.step, h]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [Function.iterate_succ_apply, hs, ← Function.iterate_succ_apply]; exact r.1
  · rcases j with _ | j
    · rfl
    · rw [Function.iterate_succ_apply, hs, ← Function.iterate_succ_apply]; exact r.2 _ hj

/-- A `Reach` between different states takes at least one step. -/
theorem Reach.pos {E : Type} {A : Frag Q E} {q q' : Q} {T T' : ℤ → Bool} {x x' : ℤ} {n : ℕ}
    (r : Reach A q T x n q' T' x') (hne : q ≠ q') : ∃ m, n = m + 1 := by
  rcases n with _ | m
  · have := r.1; simp at this; exact absurd this.1 hne
  · exact ⟨m, rfl⟩

/-! ## Configurations -/

/-- Register file with the hole before block `j` (`j = vs.length`: no hole). -/
def fileH (vs : List ℕ) (j : ℕ) : List Bool := encL (0 :: vs.take j) ++ false :: encL (vs.drop j)

/-- Tape: marker, descent path `q`, counter `1^c`, `g` zeros, register file with hole `j`. -/
def tpc (q : List Bool) (c g : ℕ) (vs : List ℕ) (j : ℕ) : ℤ → Bool :=
  tapeL (true :: (q ++ (List.replicate c true ++ (List.replicate g false ++ fileH vs j))))

theorem fileH_succ {vs : List ℕ} {j : ℕ} (hj : j < vs.length) :
    fileH vs (j + 1) = encL (0 :: (vs.take j ++ [vs[j]])) ++ false :: encL (vs.drop (j + 1)) := by
  simp only [fileH]
  rw [List.take_succ, List.getElem?_eq_getElem hj]
  rfl

theorem fileH_at {vs : List ℕ} {j : ℕ} (hj : j < vs.length) :
    fileH vs j = encL (0 :: vs.take j) ++ false :: (blk vs[j] ++ encL (vs.drop (j + 1))) := by
  simp only [fileH]
  rw [List.drop_eq_getElem_cons hj]
  simp only [encL_cons]

theorem RunLe.append_ones {Z : ℕ} {q : List Bool} (h : RunLe Z q) (c : ℕ) :
    RunLe Z (q ++ List.replicate c true) := by
  induction c with
  | zero => simpa using h
  | succ c ih =>
    intro n hn
    rw [List.replicate_succ', ← List.append_assoc] at hn ⊢
    rcases Nat.lt_or_ge n (q ++ List.replicate c true ++ [true]).length with h1 | h1
    · rw [List.take_append_of_le_length (by simp at h1 ⊢; omega)]
      exact ih n (by simp at h1 ⊢; omega)
    · have : n = (q ++ List.replicate c true ++ [true]).length := by simp at h1 hn ⊢; omega
      subst this
      rw [List.take_length, trail_true]; exact Nat.zero_le _

theorem trail_ones (q : List Bool) (c : ℕ) (hc : 0 < c) : trail (q ++ List.replicate c true) = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  rw [List.replicate_succ', ← List.append_assoc, trail_true]

/-! ## One selection pass -/

theorem tpc_cell (q : List Bool) (c g : ℕ) (vs : List ℕ) (j i : ℕ) (hi : i < q.length) :
    tpc q c g vs j (1 + i) = q.getD i false := by
  simp only [tpc]
  have := tapeL_get (true :: (q ++ (List.replicate c true ++ (List.replicate g false ++
    fileH vs j)))) (i + 1) (by simp; omega)
  rw [show ((i + 1 : ℕ) : ℤ) = 1 + i by push_cast; ring] at this
  rw [this]; simp [List.getElem_append_left hi, List.getD_eq_getElem?_getD, hi]

/-- A leaf for a register operation whose selection is not finished (`c < k`): one more
`SEL` pass moves the hole one block left and increments the counter. -/
theorem pass_sel {t : IPT.T} (hden : Den P (.node P.root) t) {q : List Bool}
    (hq : (IPT.descend t q).2 = q) {op : Bool} {k : ℕ}
    (hinto : ∀ b, into P b (.leaf (IPT.descend t q).1) = (b, true, .inl (.D op k)))
    {c : ℕ} (hc : c < k) {g : ℕ} (hg : 4 ≤ g) (hR : RunLe P.Z q) {vs : List ℕ} {j : ℕ}
    (hj : j < vs.length) :
    ∃ n, Reach (mach P) (.node P.root) (tpc q c g vs (j + 1)) 1 n (.node P.root)
      (tpc q (c + 1) (g - 1) vs j) 1 := by
  obtain ⟨g2, rfl⟩ : ∃ g2, g = g2 + 2 := ⟨g - 2, by omega⟩
  rw [show g2 + 2 - 1 = g2 + 1 by omega]
  set M := mach P
  set F1 := fileH vs (j + 1)
  set Q0 := true :: (q ++ List.replicate c true) with hQ0
  have eT0 : tpc q c (g2 + 2) vs (j + 1) =
      tapeL (Q0 ++ false :: false :: (List.replicate g2 false ++ F1)) := by
    simp [tpc, hQ0, List.replicate_succ, F1]
  have hQ0l : (Q0.length : ℤ) = 1 + q.length + c := by simp [hQ0]; ring
  obtain ⟨n1, i', b, r1, hb, hδ⟩ := reach_descend (P := P) (tpc q c (g2 + 2) vs (j + 1)) t P.root q 1 hden (by
    intro i hi; rw [hq] at hi ⊢; exact tpc_cell q c (g2 + 2) vs (j + 1) i hi)
  rw [hq] at r1 hb
  have r2 := step_at (A := M) (q := .node i') (q' := .D op k) (w := b) (d := true) hb
    (hδ.trans (hinto b))
  rw [upd_same hb, moveHead_true] at r2
  have hcnt : ∀ i < c, (tpc q c (g2 + 2) vs (j + 1)) ((1 + (q.length : ℤ) - 1 + 1) + i) = true := by
    intro i hi
    have := tapeL_rep (true :: q) (List.replicate (g2 + 2) false ++ F1) c true hi
    simp only [List.cons_append, List.length_cons] at this
    simp only [tpc]
    convert this using 2; push_cast; ring
  have r3 := reach_chain (P := P) op (tpc q c (g2 + 2) vs (j + 1)) _ c k hc hcnt
  have hz : (tpc q c (g2 + 2) vs (j + 1)) (Q0.length : ℤ) = false := by
    rw [eT0]; exact tapeL_at _ _ _
  have r4 := step_at (A := M) (q := .D op (k - c)) (q' := .SELm) (w := false) (d := true) hz
    (by simp [M, mach, δ])
  rw [upd_same hz, moveHead_true] at r4
  -- the end mark
  have hz2 : (tpc q c (g2 + 2) vs (j + 1)) ((Q0.length : ℤ) + 1) = false := by
    rw [eT0]
    have := tapeL_at (Q0 ++ [false]) (List.replicate g2 false ++ F1) false
    simp only [List.append_assoc, List.singleton_append] at this
    convert this using 2; simp
  have r5 := step_at (A := M) (q := .SELm) (q' := .SELg) (w := true) (d := true) hz2
    (by simp [M, mach, δ])
  rw [moveHead_true] at r5
  set I := Q0 ++ [false, true] with hI
  have eT1 : Function.update (tpc q c (g2 + 2) vs (j + 1)) ((Q0.length : ℤ) + 1) true =
      tapeL (I ++ (List.replicate g2 false ++ F1)) := by
    rw [eT0]
    have := tapeL_update_mid (Q0 ++ [false]) (List.replicate g2 false ++ F1) false true
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton] at this
    rw [show ((Q0.length : ℤ) + 1) = ((Q0.length + 1 : ℕ) : ℤ) by push_cast; ring, this, hI]
    simp
  rw [eT1] at r5
  -- the selection
  obtain ⟨k6, r6⟩ := reach_sel (P := P) I g2 0 (vs.take j) vs[j] (encL (vs.drop (j + 1)))
  rw [show I ++ (List.replicate g2 false ++ (encL (0 :: vs.take j ++ [vs[j]]) ++ false ::
    encL (vs.drop (j + 1)))) = I ++ (List.replicate g2 false ++ F1) by
    simp only [F1]; rw [fileH_succ hj]; rfl] at r6
  -- return
  set I' := Q0 ++ [false] with hI'
  obtain ⟨k7, r7⟩ := reach_ret1 (P := P) I' g2 (by omega) (0 :: vs.take j) 0
    (false :: (blk vs[j] ++ encL (vs.drop (j + 1))))
  set R7 := List.replicate g2 false ++ (encL (0 :: vs.take j) ++
      (List.replicate 0 true ++ false :: (blk vs[j] ++ encL (vs.drop (j + 1))))) with hR7
  have e7 : I' ++ true :: R7 = I ++ (List.replicate g2 false ++ (encL (0 :: vs.take j) ++
      false :: (blk vs[j] ++ encL (vs.drop (j + 1))))) := by simp [hI, hI', hR7]
  rw [e7] at r7
  -- count the pass: the counter end becomes a one
  have h8 : tapeL (I' ++ false :: R7) ((I'.length : ℤ) - 1) = false := by
    have := tapeL_at Q0 (false :: R7) false
    simp only [hI', List.append_assoc, List.singleton_append] at this ⊢
    convert this using 2; simp
  have r8 := step_at (A := M) (q := .BRK 0) (q' := .W 0) (w := true) (d := false) h8
    (by simp [M, mach, δ, brkT])
  rw [moveHead_false] at r8
  set Rest := true :: (List.replicate (g2 + 1) false ++ fileH vs j) with hRest
  have e8 : Function.update (tapeL (I' ++ false :: R7)) ((I'.length : ℤ) - 1) true =
      tapeL (true :: ((q ++ List.replicate c true) ++ Rest)) := by
    have := tapeL_update_mid Q0 (false :: R7) false true
    simp only [hI', List.append_assoc, List.singleton_append] at this ⊢
    rw [show ((Q0 ++ [false]).length : ℤ) - 1 = (Q0.length : ℤ) by simp, this, hQ0, hRest,
      fileH_at hj, hR7, List.replicate_succ]
    simp
  rw [e8] at r8
  obtain ⟨k9, r9⟩ := reach_walk (P := P) Rest (q ++ List.replicate c true) 0 (hR.append_ones c)
    (by simpa using (hR.append_ones c).trail_le)
  have hfin : tapeL (true :: ((q ++ List.replicate c true) ++ Rest)) =
      tpc q (c + 1) (g2 + 1) vs j := by
    simp only [tpc, hRest, List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [hfin] at r9
  refine ⟨_, Reach.cast_end ((((((((r1.trans r2).trans' r3 rfl rfl).trans' r4 rfl ?_).trans r5
    ).trans' r6 rfl ?_).trans' r7 rfl ?_).trans' r8 rfl rfl).trans' r9 ?_ ?_) rfl⟩
  · rw [hQ0l]; ring
  · simp [hI]; ring
  · simp [hI, hI']; ring
  · rw [hfin]
  · simp [hI', hQ0]; ring

/-! ## Finishing an instruction: path update and back to the root -/

/-- From `BRK k'` on the last counter one (or the last path bit if `c = 0`): clear the
counter, update the path as `IPT.brk`, walk to the root. -/
theorem finish_brk (Rest : List Bool) {q : List Bool} (hR : RunLe P.Z q) (c k' : ℕ)
    {q' : List Bool} (h : IPT.brk k' q = some q') :
    ∃ n, Reach (mach P) (.BRK k') (tapeL (true :: (q ++ (List.replicate c true ++ Rest))))
      (q.length + c) n (.node P.root)
      (tapeL (true :: (q' ++ (List.replicate (q.length + c - q'.length) false ++ Rest)))) 1 := by
  have h' : IPT.brk k' (q ++ List.replicate c true) = some q' := by rw [IPT.brk_ones]; exact h
  obtain ⟨n1, r1⟩ := reach_brk (P := P) Rest (q ++ List.replicate c true) k' q' h'
  obtain ⟨m, hm⟩ := IPT.brk_shape k' q q' h
  set q'' := q.take m with hq''
  have hRest : true :: (q' ++ (List.replicate ((q ++ List.replicate c true).length - q'.length)
      false ++ Rest)) = true :: (q'' ++ (true :: (List.replicate (q.length + c - q'.length)
        false ++ Rest))) := by
    rw [hm]; simp
  rw [hRest] at r1
  rw [show true :: (q ++ (List.replicate c true ++ Rest)) =
    true :: (q ++ List.replicate c true ++ Rest) by simp]
  obtain ⟨n2, r2⟩ := reach_walk (P := P) (true :: (List.replicate (q.length + c - q'.length)
    false ++ Rest)) q'' 0 (hR.take m) (by simpa using (hR.take m).trail_le)
  rw [show (q.length : ℤ) + c = ((q ++ List.replicate c true).length : ℤ) by simp]
  refine ⟨_, Reach.cast (r1.trans' r2 rfl ?_) ?_ rfl⟩
  · rw [hm]; simp
  · rw [hm]; simp

/-! ## Executing a register operation (selection finished) -/

/-- Dispatch, read the full counter `1^k`, write the end mark: the operation's first state
at the first gap cell. -/
theorem op_prefix {t : IPT.T} (hden : Den P (.node P.root) t) {q : List Bool}
    (hq : (IPT.descend t q).2 = q) {op : Bool} {k : ℕ}
    (hinto : ∀ b, into P b (.leaf (IPT.descend t q).1) = (b, true, .inl (.D op k)))
    (hk : 1 ≤ k) {g : ℕ} (hg : 1 ≤ g) {vs : List ℕ} {j : ℕ} :
    ∃ n, Reach (mach P) (.node P.root) (tpc q k g vs j) 1 n (if op then .DNZg else .INCg)
      (tapeL (true :: (q ++ List.replicate k true ++ [true]) ++
        (List.replicate (g - 1) false ++ fileH vs j)))
      ((true :: (q ++ List.replicate k true ++ [true])).length) := by
  obtain ⟨g1, rfl⟩ : ∃ g1, g = g1 + 1 := ⟨g - 1, by omega⟩
  rw [show g1 + 1 - 1 = g1 by omega]
  set M := mach P
  set Q0 := true :: (q ++ List.replicate k true) with hQ0
  have eT0 : tpc q k (g1 + 1) vs j = tapeL (Q0 ++ false :: (List.replicate g1 false ++ fileH vs j)) := by
    simp [tpc, hQ0, List.replicate_succ]
  obtain ⟨n1, i', b, r1, hb, hδ⟩ := reach_descend (P := P) (tpc q k (g1 + 1) vs j) t P.root q 1
    hden (by intro i hi; rw [hq] at hi ⊢; exact tpc_cell q k (g1 + 1) vs j i hi)
  rw [hq] at r1 hb
  have r2 := step_at (A := M) (q := .node i') (q' := .D op k) (w := b) (d := true) hb
    (hδ.trans (hinto b))
  rw [upd_same hb, moveHead_true] at r2
  have hcnt : ∀ i < k - 1, (tpc q k (g1 + 1) vs j) ((1 + (q.length : ℤ) - 1 + 1) + i) = true := by
    intro i hi
    have := tapeL_rep (true :: q) (List.replicate (g1 + 1) false ++ fileH vs j) k true
      (i := i) (by omega)
    simp only [List.cons_append, List.length_cons] at this
    simp only [tpc]
    convert this using 2; push_cast; ring
  have r3 := reach_chain (P := P) op (tpc q k (g1 + 1) vs j) _ (k - 1) k (by omega) hcnt
  rw [show k - (k - 1) = 1 by omega] at r3
  have hlast : (tpc q k (g1 + 1) vs j) ((1 + (q.length : ℤ) - 1 + 1) + ((k - 1 : ℕ) : ℤ)) = true := by
    have := tapeL_rep (true :: q) (List.replicate (g1 + 1) false ++ fileH vs j) k true
      (i := k - 1) (by omega)
    simp only [List.cons_append, List.length_cons] at this
    simp only [tpc]
    convert this using 2; push_cast; ring
  have r4 := step_at (A := M) (q := .D op 1) (q' := opStart op) (w := true) (d := true) hlast
    (by simp [M, mach, δ])
  rw [upd_same hlast, moveHead_true] at r4
  have hz : (tpc q k (g1 + 1) vs j) (Q0.length : ℤ) = false := by
    rw [eT0]; exact tapeL_at _ _ _
  have r5 := step_at (A := M) (q := opStart op) (q' := if op then .DNZg else .INCg) (w := true)
    (d := true) hz (by cases op <;> simp [M, mach, δ, opStart])
  rw [moveHead_true] at r5
  refine ⟨_, Reach.cast (((r1.trans r2).trans' r3 rfl rfl).trans' (r4.trans' r5 rfl ?_) rfl rfl) ?_ ?_⟩
  · simp [hQ0]; push_cast; omega
  · rw [eT0, tapeL_update_mid]; simp [hQ0]
  · simp [hQ0]; ring

theorem rep_merge (b : Bool) (m n : ℕ) (L : List Bool) :
    List.replicate m b ++ (List.replicate n b ++ L) = List.replicate (m + n) b ++ L := by
  rw [← List.append_assoc, List.replicate_append_replicate]

theorem rep_cons_merge (b : Bool) (m : ℕ) (L : List Bool) :
    List.replicate m b ++ b :: L = List.replicate (m + 1) b ++ L := by
  rw [List.replicate_succ', List.append_assoc]; rfl

theorem encL_set {vs : List ℕ} {j : ℕ} (hj : j < vs.length) (w : ℕ) :
    encL (0 :: vs.set j w) = encL (0 :: vs.take j) ++ (blk w ++ encL (vs.drop (j + 1))) := by
  rw [List.set_eq_take_append_cons_drop, if_pos hj]
  simp [encL_append]

theorem tapeL_fileH_end (L : List Bool) (vs : List ℕ) :
    tapeL (L ++ fileH vs vs.length) = tapeL (L ++ encL (0 :: vs)) := by
  simp only [fileH, List.take_length, List.drop_length, encL_nil]
  rw [← List.append_assoc, tapeL_snoc_false]

theorem tpc_end (q : List Bool) (g : ℕ) (vs : List ℕ) :
    tpc q 0 g vs vs.length = tapeL (true :: (q ++ (List.replicate g false ++ encL (0 :: vs)))) := by
  have := tapeL_fileH_end (true :: (q ++ List.replicate g false)) vs
  simp only [tpc, List.replicate_zero, List.nil_append, List.cons_append, List.append_assoc]
    at this ⊢
  exact this

/-- `inc`: the selected register grows by one, the path advances (`brk 0`). -/
theorem op_inc {t : IPT.T} (hden : Den P (.node P.root) t) {q : List Bool}
    (hq : (IPT.descend t q).2 = q) {x : ℕ} (hl : (IPT.descend t q).1 = .inc x) {k : ℕ}
    (hk : P.kOf x = k) (hk1 : 1 ≤ k) {g : ℕ} (hg : 3 ≤ g) (hR : RunLe P.Z q) {vs : List ℕ}
    {j : ℕ} (hj : j < vs.length) {q' : List Bool} (hbrk : IPT.brk 0 q = some q') :
    ∃ n, Reach (mach P) (.node P.root) (tpc q k g vs j) 1 n (.node P.root)
      (tpc q' 0 (q.length + k - q'.length + g) (vs.set j (vs[j] + 1))
        (vs.set j (vs[j] + 1)).length) 1 := by
  obtain ⟨n1, r1⟩ := op_prefix (P := P) (op := false) (k := k) hden hq
    (fun b => by rw [hl]; simp [into, hk]) hk1 (g := g) (by omega) (vs := vs) (j := j)
  simp only [Bool.false_eq_true, ite_false] at r1
  set I := true :: (q ++ List.replicate k true ++ [true]) with hI
  rw [fileH_at hj] at r1
  obtain ⟨n2, r2⟩ := reach_inc (P := P) I (g - 1) 0 (vs.take j) vs[j] (encL (vs.drop (j + 1)))
  set I' := true :: (q ++ List.replicate k true) with hI'
  set Rb := blk (vs[j] + 1) ++ encL (vs.drop (j + 1)) with hRb
  obtain ⟨n3, r3⟩ := reach_ret1 (P := P) I' (g - 1) (by omega) (0 :: vs.take j) 0 Rb
  rw [show I' ++ true :: (List.replicate (g - 1) false ++ (encL (0 :: vs.take j) ++
    (List.replicate 0 true ++ Rb))) = I ++ (List.replicate (g - 1) false ++
      (encL (0 :: vs.take j) ++ Rb)) by simp [hI, hI']] at r3
  set Rest := false :: (List.replicate (g - 1) false ++ (encL (0 :: vs.take j) ++ Rb)) with hRest
  obtain ⟨n4, r4⟩ := finish_brk (P := P) Rest hR k 0 hbrk
  rw [show true :: (q ++ (List.replicate k true ++ Rest)) = I' ++ false :: (List.replicate (g - 1)
    false ++ (encL (0 :: vs.take j) ++ (List.replicate 0 true ++ Rb))) by simp [hI', hRest]] at r4
  refine ⟨_, Reach.cast ((((r1.trans' r2 rfl rfl).trans' r3 rfl ?_).trans' r4 rfl ?_)) ?_ rfl⟩
  · simp [hI, hI']; ring
  · simp [hI']
  · rw [tpc_end]
    congr 1
    simp only [hRest, hRb, encL_set hj, List.cons_append, List.append_assoc]
    rw [show q.length + k - q'.length + g = (q.length + k - q'.length) + 1 + (g - 1) by omega,
      List.replicate_add, List.replicate_add]
    simp

/-- `dnz` on a zero register: registers unchanged, the path breaks (`brk 1`). -/
theorem op_dnz0 {t : IPT.T} (hden : Den P (.node P.root) t) {q : List Bool}
    (hq : (IPT.descend t q).2 = q) {x : ℕ} (hl : (IPT.descend t q).1 = .dnz x) {k : ℕ}
    (hk : P.kOf x = k) (hk1 : 1 ≤ k) {g : ℕ} (hg : 2 ≤ g) (hR : RunLe P.Z q) {vs : List ℕ}
    {j : ℕ} (hj : j < vs.length) (hv : vs[j] = 0) {q' : List Bool}
    (hbrk : IPT.brk 1 q = some q') :
    ∃ n, Reach (mach P) (.node P.root) (tpc q k g vs j) 1 n (.node P.root)
      (tpc q' 0 (q.length + k - q'.length + g + 1) vs vs.length) 1 := by
  obtain ⟨n1, r1⟩ := op_prefix (P := P) (op := true) (k := k) hden hq
    (fun b => by rw [hl]; simp [into, hk]) hk1 (g := g) (by omega) (vs := vs) (j := j)
  simp only [ite_true] at r1
  set I' := true :: (q ++ List.replicate k true) with hI'
  rw [fileH_at hj, hv] at r1
  obtain ⟨n2, r2⟩ := reach_dnz0 (P := P) I' (g - 1) (by omega) 0 (vs.take j)
    (encL (vs.drop (j + 1)))
  rw [show I' ++ true :: (List.replicate (g - 1) false ++ (encL (0 :: vs.take j) ++ false ::
    (blk 0 ++ encL (vs.drop (j + 1))))) = true :: (q ++ List.replicate k true ++ [true]) ++
      (List.replicate (g - 1) false ++ (encL (0 :: vs.take j) ++ false ::
        (blk 0 ++ encL (vs.drop (j + 1))))) by simp [hI']] at r2
  set Rest := false :: (List.replicate (g - 1 + 1) false ++ (encL (0 :: vs.take j) ++
    (blk 0 ++ encL (vs.drop (j + 1))))) with hRest
  obtain ⟨n4, r4⟩ := finish_brk (P := P) Rest hR k 1 hbrk
  rw [show true :: (q ++ (List.replicate k true ++ Rest)) = I' ++ Rest by simp [hI', hRest]] at r4
  refine ⟨_, Reach.cast ((r1.trans' r2 rfl ?_).trans' r4 rfl ?_) ?_ rfl⟩
  · simp [hI']; ring
  · simp [hI']
  · rw [tpc_end]
    congr 1
    have hset : encL (0 :: vs) = encL (0 :: vs.take j) ++ (blk 0 ++ encL (vs.drop (j + 1))) := by
      rw [← encL_set hj 0, ← hv, List.set_getElem_self]
    simp only [hRest, hset, List.cons_append, List.append_assoc]
    simp only [rep_cons_merge, rep_merge]
    rw [show q.length + k - q'.length + 1 + (g - 1 + 1) = q.length + k - q'.length + g + 1 by
      omega]

/-- `dnz` on a nonzero register: it decreases by one, the path advances (`brk 0`). -/
theorem op_dnzS {t : IPT.T} (hden : Den P (.node P.root) t) {q : List Bool}
    (hq : (IPT.descend t q).2 = q) {x : ℕ} (hl : (IPT.descend t q).1 = .dnz x) {k : ℕ}
    (hk : P.kOf x = k) (hk1 : 1 ≤ k) {g : ℕ} (hg : 2 ≤ g) (hR : RunLe P.Z q) {vs : List ℕ}
    {j : ℕ} (hj : j < vs.length) {u : ℕ} (hv : vs[j] = u + 1) {q' : List Bool}
    (hbrk : IPT.brk 0 q = some q') :
    ∃ n, Reach (mach P) (.node P.root) (tpc q k g vs j) 1 n (.node P.root)
      (tpc q' 0 (q.length + k - q'.length + g + 2) (vs.set j u) (vs.set j u).length) 1 := by
  obtain ⟨n1, r1⟩ := op_prefix (P := P) (op := true) (k := k) hden hq
    (fun b => by rw [hl]; simp [into, hk]) hk1 (g := g) (by omega) (vs := vs) (j := j)
  simp only [ite_true] at r1
  set I' := true :: (q ++ List.replicate k true) with hI'
  rw [fileH_at hj, hv] at r1
  obtain ⟨n2, r2⟩ := reach_dnzS (P := P) I' (g - 1) (by omega) 0 (vs.take j) u
    (encL (vs.drop (j + 1)))
  rw [show I' ++ true :: (List.replicate (g - 1) false ++ (encL (0 :: vs.take j) ++ false ::
    (blk (u + 1) ++ encL (vs.drop (j + 1))))) = true :: (q ++ List.replicate k true ++ [true]) ++
      (List.replicate (g - 1) false ++ (encL (0 :: vs.take j) ++ false ::
        (blk (u + 1) ++ encL (vs.drop (j + 1))))) by simp [hI']] at r2
  set Rest := false :: (List.replicate (g - 1 + 2) false ++ (encL (0 :: vs.take j) ++
    (blk u ++ encL (vs.drop (j + 1))))) with hRest
  obtain ⟨n4, r4⟩ := finish_brk (P := P) Rest hR k 0 hbrk
  rw [show true :: (q ++ (List.replicate k true ++ Rest)) = I' ++ Rest by simp [hI', hRest]] at r4
  refine ⟨_, Reach.cast ((r1.trans' r2 rfl ?_).trans' r4 rfl ?_) ?_ rfl⟩
  · simp [hI']; ring
  · simp [hI']
  · rw [tpc_end]
    congr 1
    simp only [hRest, encL_set hj, List.cons_append, List.append_assoc]
    simp only [rep_cons_merge, rep_merge]
    rw [show q.length + k - q'.length + 1 + (g - 1 + 2) = q.length + k - q'.length + g + 2 by
      omega]

/-! ## Control leaves -/

/-- A `brk k` leaf. -/
theorem leaf_brk {t : IPT.T} (hden : Den P (.node P.root) t) {q : List Bool}
    (hq : (IPT.descend t q).2 = q) {k : ℕ} (hl : (IPT.descend t q).1 = .brk k) {g : ℕ}
    {vs : List ℕ} (hR : RunLe P.Z q) {q' : List Bool} (hbrk : IPT.brk k q = some q') :
    ∃ n, Reach (mach P) (.node P.root) (tpc q 0 g vs vs.length) 1 n (.node P.root)
      (tpc q' 0 (q.length - q'.length + g) vs vs.length) 1 := by
  obtain ⟨n1, i', b, r1, hb, hδ⟩ := reach_descend (P := P) (tpc q 0 g vs vs.length) t P.root q 1
    hden (by intro i hi; rw [hq] at hi ⊢; exact tpc_cell q 0 g vs vs.length i hi)
  rw [hq] at r1 hb; rw [hl] at hδ
  set Rest := List.replicate g false ++ fileH vs vs.length with hRest
  obtain ⟨n2, r2⟩ := finish_brk (P := P) Rest hR 0 k hbrk
  have eT : tapeL (true :: (q ++ (List.replicate 0 true ++ Rest))) = tpc q 0 g vs vs.length := by
    simp [tpc, hRest]
  rw [eT] at r2
  obtain ⟨m, rfl⟩ := Reach.pos r2 (by simp)
  have hb' : tpc q 0 g vs vs.length ((q.length : ℤ) + (0 : ℕ)) = b := by
    convert hb using 2; simp
  have r2' := Reach.swap_first (q := .node i') (by rw [hb', hδ]; rfl) r2
  refine ⟨_, Reach.cast (r1.trans' r2' rfl (by simp)) ?_ rfl⟩
  simp only [tpc, hRest, List.replicate_zero, List.nil_append]
  rw [rep_merge, Nat.add_zero]

/-- A `cont k` leaf (`1 ≤ k`, at least `k` ones on the path). -/
theorem leaf_cont {t : IPT.T} (hden : Den P (.node P.root) t) {q : List Bool}
    (hq : (IPT.descend t q).2 = q) {k : ℕ} (hl : (IPT.descend t q).1 = .cont k) (hk : 1 ≤ k)
    (hc : k ≤ q.count true)
    (htr : P.trap = true → (q.reverse.take k).all id = true) {g : ℕ} {vs : List ℕ} (hR : RunLe P.Z q) :
    ∃ n G, Reach (mach P) (.node P.root) (tpc q 0 g vs vs.length) 1 n (.node P.root)
      (tpc (IPT.cont k q) 0 G vs vs.length) 1 ∧ g ≤ G ∧
      q.length + g = (IPT.cont k q).length + G := by
  obtain ⟨n1, i', b, r1, hb, hδ⟩ := reach_descend (P := P) (tpc q 0 g vs vs.length) t P.root q 1
    hden (by intro i hi; rw [hq] at hi ⊢; exact tpc_cell q 0 g vs vs.length i hi)
  rw [hq] at r1 hb; rw [hl] at hδ
  set Rest := List.replicate g false ++ fileH vs vs.length with hRest
  obtain ⟨n2, r2⟩ := reach_cont (P := P) Rest q k hk hc htr
  have eT : tapeL (true :: (q ++ Rest)) = tpc q 0 g vs vs.length := by simp [tpc, hRest]
  rw [eT] at r2
  obtain ⟨m, rfl⟩ := Reach.pos r2 (by simp)
  have hb' : tpc q 0 g vs vs.length (q.length : ℤ) = b := by convert hb using 2; simp
  have hcont : (mach P).δ (.CONT k) b = contT k b := by
    simp only [mach, δ]
    cases htp : P.trap
    · simp
    · have h1 := htr htp
      obtain ⟨q', c, rfl⟩ : ∃ q' c, q = q' ++ [c] := by
        rcases List.eq_nil_or_concat q with h | ⟨q', c, h⟩
        · subst h; simp at hc; omega
        · exact ⟨q', c, by simpa using h⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.take_succ_cons, List.all_cons, Bool.and_eq_true, id] at h1
      have hbc : b = c := by
        rw [← hb']
        simp only [tpc]
        have := tapeL_at (true :: q') (List.replicate 0 true ++ (List.replicate g false ++
          fileH vs vs.length)) c
        convert this using 2 <;> simp
      subst hbc; simp [h1.1]
  have r2' := Reach.swap_first (q := .node i') (by rw [hb', hδ, hcont]; rfl)
    (Reach.cast_end r2 rfl)
  set p0 := (IPT.contR k q.reverse).reverse with hp0
  obtain ⟨d, hd⟩ := IPT.contR_drop k q.reverse
  have hp0q : p0 = q.take (q.length - d) := by
    rw [hp0, hd, List.reverse_drop]; simp
  have hlen : (IPT.contR k q.reverse).length = p0.length := by simp [hp0]
  obtain ⟨n3, r3⟩ := reach_walk (P := P) (List.replicate (q.length - p0.length) false ++ Rest) p0 0
    (by rw [hp0q]; exact hR.take _) (by rw [hp0q]; simpa using (hR.take _).trail_le)
  rw [hlen] at r2'
  obtain ⟨z, hz⟩ := IPT.norm_eq_append p0
  have hcont : IPT.cont k q = IPT.norm p0 := by simp [IPT.cont, hp0]
  have hpl : p0.length ≤ q.length := by rw [hp0q]; simp
  refine ⟨_, z + (q.length - p0.length) + g, Reach.cast (r1.trans' (r2'.trans' r3 rfl rfl) rfl
    (by simp)) ?_ rfl, by omega, ?_⟩
  · rw [hcont]
    simp only [tpc, hRest, List.replicate_zero, List.nil_append]
    conv_lhs => rw [hz]
    simp only [List.append_assoc, rep_merge]
    rw [show (IPT.norm p0 ++ List.replicate z false).length = p0.length by rw [← hz],
      Nat.add_assoc z]
  · rw [hcont]
    have := congrArg List.length hz
    simp at this; omega

/-! ## A whole register instruction -/

/-- `c` selection passes from "no hole". -/
theorem passes {t : IPT.T} (hden : Den P (.node P.root) t) {q : List Bool}
    (hq : (IPT.descend t q).2 = q) {op : Bool} {k : ℕ}
    (hinto : ∀ b, into P b (.leaf (IPT.descend t q).1) = (b, true, .inl (.D op k)))
    (hR : RunLe P.Z q) {vs : List ℕ} (hkR : k ≤ vs.length) {g : ℕ} (hg : k + 3 ≤ g) :
    ∀ c ≤ k, ∃ n, Reach (mach P) (.node P.root) (tpc q 0 g vs vs.length) 1 n (.node P.root)
      (tpc q c (g - c) vs (vs.length - c)) 1
  | 0, _ => ⟨0, by simpa using Reach.refl (mach P) (.node P.root) _ 1⟩
  | c + 1, hc => by
    obtain ⟨n1, r1⟩ := passes hden hq hinto hR hkR hg c (by omega)
    obtain ⟨n2, r2⟩ := pass_sel (P := P) hden hq hinto (c := c) (by omega) (g := g - c) (by omega)
      hR (vs := vs) (j := vs.length - c - 1) (by omega)
    rw [show vs.length - c - 1 + 1 = vs.length - c by omega,
      show g - c - 1 = g - (c + 1) by omega,
      show vs.length - c - 1 = vs.length - (c + 1) by omega] at r2
    exact ⟨_, r1.trans r2⟩

theorem tpc_pad (p : List Bool) (m g : ℕ) (vs : List ℕ) (j : ℕ) :
    tpc (p ++ List.replicate m false) 0 g vs j = tpc p 0 (m + g) vs j := by
  simp [tpc, rep_merge]

theorem map_set_idxOf {lay : List ℕ} (hnd : lay.Nodup) {x : ℕ} (hx : x ∈ lay) (r : ℕ → ℕ)
    (w : ℕ) : (lay.map r).set (lay.idxOf x) w = lay.map (Function.update r x w) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_set, List.getElem_map, Function.update_apply]
  have hi : lay.idxOf x < lay.length := List.idxOf_lt_length_of_mem hx
  by_cases h : lay.idxOf x = i
  · subst h; simp [List.getElem_idxOf hi]
  · rw [if_neg h, if_neg]
    intro hxi
    apply h
    rw [← hxi]
    exact List.Nodup.idxOf_getElem hnd i (by simpa using h1)

theorem getElem_map_idxOf {lay : List ℕ} {x : ℕ} (hx : x ∈ lay) (r : ℕ → ℕ)
    (h : lay.idxOf x < (lay.map r).length) : (lay.map r)[lay.idxOf x] = r x := by
  simp [List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)]

/-- Simulation of an abstract `inc x` step (selection passes, then the increment). -/
theorem sim_inc {t : IPT.T} (hden : Den P (.node P.root) t) {lay : List ℕ} (hnd : lay.Nodup)
    {p : List Bool} {r : ℕ → ℕ} {x m : ℕ} (hdes : IPT.descend t p = (.inc x, p ++ List.replicate m false))
    (hx : x ∈ lay) (hk : P.kOf x = lay.length - lay.idxOf x)
    (hR : RunLe P.Z (p ++ List.replicate m false)) {q' : List Bool}
    (hbrk : IPT.brk 0 (p ++ List.replicate m false) = some q') {g : ℕ}
    (hF : (p ++ List.replicate m false).length + P.kOf x + 3 ≤ p.length + g) :
    ∃ n g', Reach (mach P) (.node P.root) (tpc p 0 g (lay.map r) lay.length) 1 n (.node P.root)
      (tpc q' 0 g' (lay.map (Function.update r x (r x + 1))) lay.length) 1 ∧
      q'.length + g' = p.length + g := by
  set qd := p ++ List.replicate m false with hqd
  have hid := IPT.descend_idem t p
  rw [hdes] at hid
  have hqd' : (IPT.descend t qd).2 = qd := by rw [hid]
  have hl : (IPT.descend t qd).1 = .inc x := by rw [hid]
  have hqdl : qd.length = p.length + m := by simp [hqd]
  set R := lay.length
  set K := P.kOf x with hK
  have hidx : lay.idxOf x < R := List.idxOf_lt_length_of_mem hx
  have hK1 : 1 ≤ K := by omega
  have hKR : K ≤ (lay.map r).length := by simp; omega
  have hinto : ∀ b, into P b (.leaf (IPT.descend t qd).1) = (b, true, .inl (.D false K)) := by
    intro b; rw [hl]; rfl
  have hT : tpc p 0 g (lay.map r) lay.length = tpc qd 0 (g - m) (lay.map r) (lay.map r).length := by
    rw [hqd, tpc_pad, List.length_map]; congr 1; omega
  obtain ⟨n1, r1⟩ := passes (P := P) hden hqd' hinto hR hKR (g := g - m) (by omega)
    K le_rfl
  have hj : (lay.map r).length - K = lay.idxOf x := by simp; omega
  rw [hj] at r1
  obtain ⟨n2, r2⟩ := op_inc (P := P) hden hqd' hl hK.symm hK1 (g := g - m - K) (by omega)
    hR (vs := lay.map r) (j := lay.idxOf x) (by simpa using hidx) hbrk
  rw [getElem_map_idxOf hx, map_set_idxOf hnd hx, List.length_map] at r2
  refine ⟨_, _, Reach.cast_start (r1.trans r2) hT.symm, ?_⟩
  obtain ⟨d, hd⟩ := IPT.brk_length 0 qd q' hbrk
  omega

/-- Simulation of an abstract `dnz x` step. -/
theorem sim_dnz0 {t : IPT.T} (hden : Den P (.node P.root) t) {lay : List ℕ} (hnd : lay.Nodup)
    {p : List Bool} {r : ℕ → ℕ} {x m : ℕ} (hdes : IPT.descend t p = (.dnz x, p ++ List.replicate m false))
    (hx : x ∈ lay) (h0 : r x = 0) (hk : P.kOf x = lay.length - lay.idxOf x)
    (hR : RunLe P.Z (p ++ List.replicate m false)) {q' : List Bool}
    (hbrk : IPT.brk 1 (p ++ List.replicate m false) = some q') {g : ℕ}
    (hF : (p ++ List.replicate m false).length + P.kOf x + 3 ≤ p.length + g) :
    ∃ n g', Reach (mach P) (.node P.root) (tpc p 0 g (lay.map r) lay.length) 1 n (.node P.root)
      (tpc q' 0 g' (lay.map r) lay.length) 1 ∧
      p.length + g ≤ q'.length + g' := by
  set qd := p ++ List.replicate m false with hqd
  have hid := IPT.descend_idem t p
  rw [hdes] at hid
  have hqd' : (IPT.descend t qd).2 = qd := by rw [hid]
  have hl : (IPT.descend t qd).1 = .dnz x := by rw [hid]
  have hqdl : qd.length = p.length + m := by simp [hqd]
  set R := lay.length
  set K := P.kOf x with hK
  have hidx : lay.idxOf x < R := List.idxOf_lt_length_of_mem hx
  have hK1 : 1 ≤ K := by omega
  have hKR : K ≤ (lay.map r).length := by simp; omega
  have hinto : ∀ b, into P b (.leaf (IPT.descend t qd).1) = (b, true, .inl (.D true K)) := by
    intro b; rw [hl]; rfl
  have hT : tpc p 0 g (lay.map r) lay.length = tpc qd 0 (g - m) (lay.map r) (lay.map r).length := by
    rw [hqd, tpc_pad, List.length_map]; congr 1; omega
  obtain ⟨n1, r1⟩ := passes (P := P) hden hqd' hinto hR hKR (g := g - m) (by omega)
    K le_rfl
  have hj : (lay.map r).length - K = lay.idxOf x := by simp; omega
  rw [hj] at r1
  have hv : (lay.map r)[lay.idxOf x]'(by simpa using hidx) = r x := getElem_map_idxOf hx r _
  obtain ⟨n2, r2⟩ := op_dnz0 (P := P) hden hqd' hl hK.symm hK1 (g := g - m - K) (by omega)
    hR (vs := lay.map r) (j := lay.idxOf x) (by simpa using hidx) (by rw [hv, h0]) hbrk
  rw [List.length_map] at r2
  refine ⟨_, _, Reach.cast_start (r1.trans r2) hT.symm, ?_⟩
  obtain ⟨d, hd⟩ := IPT.brk_length 1 qd q' hbrk
  omega

/-- Simulation of an abstract `dnz x` step. -/
theorem sim_dnzS {t : IPT.T} (hden : Den P (.node P.root) t) {lay : List ℕ} (hnd : lay.Nodup)
    {p : List Bool} {r : ℕ → ℕ} {x m : ℕ} (hdes : IPT.descend t p = (.dnz x, p ++ List.replicate m false))
    (hx : x ∈ lay) (h0 : r x ≠ 0) (hk : P.kOf x = lay.length - lay.idxOf x)
    (hR : RunLe P.Z (p ++ List.replicate m false)) {q' : List Bool}
    (hbrk : IPT.brk 0 (p ++ List.replicate m false) = some q') {g : ℕ}
    (hF : (p ++ List.replicate m false).length + P.kOf x + 3 ≤ p.length + g) :
    ∃ n g', Reach (mach P) (.node P.root) (tpc p 0 g (lay.map r) lay.length) 1 n (.node P.root)
      (tpc q' 0 g' (lay.map (Function.update r x (r x - 1))) lay.length) 1 ∧
      p.length + g + 2 ≤ q'.length + g' := by
  set qd := p ++ List.replicate m false with hqd
  have hid := IPT.descend_idem t p
  rw [hdes] at hid
  have hqd' : (IPT.descend t qd).2 = qd := by rw [hid]
  have hl : (IPT.descend t qd).1 = .dnz x := by rw [hid]
  have hqdl : qd.length = p.length + m := by simp [hqd]
  set R := lay.length
  set K := P.kOf x with hK
  have hidx : lay.idxOf x < R := List.idxOf_lt_length_of_mem hx
  have hK1 : 1 ≤ K := by omega
  have hKR : K ≤ (lay.map r).length := by simp; omega
  have hinto : ∀ b, into P b (.leaf (IPT.descend t qd).1) = (b, true, .inl (.D true K)) := by
    intro b; rw [hl]; rfl
  have hT : tpc p 0 g (lay.map r) lay.length = tpc qd 0 (g - m) (lay.map r) (lay.map r).length := by
    rw [hqd, tpc_pad, List.length_map]; congr 1; omega
  obtain ⟨n1, r1⟩ := passes (P := P) hden hqd' hinto hR hKR (g := g - m) (by omega)
    K le_rfl
  have hj : (lay.map r).length - K = lay.idxOf x := by simp; omega
  rw [hj] at r1
  have hv : (lay.map r)[lay.idxOf x]'(by simpa using hidx) = r x := getElem_map_idxOf hx r _
  obtain ⟨u, hu⟩ : ∃ u, r x = u + 1 := ⟨r x - 1, by omega⟩
  obtain ⟨n2, r2⟩ := op_dnzS (P := P) hden hqd' hl hK.symm hK1 (g := g - m - K) (by omega)
    hR (vs := lay.map r) (j := lay.idxOf x) (by simpa using hidx) (u := u) (by rw [hv, hu]) hbrk
  rw [map_set_idxOf hnd hx, List.length_map, show u = r x - 1 by omega] at r2
  refine ⟨_, _, Reach.cast_start (r1.trans r2) hT.symm, ?_⟩
  obtain ⟨d, hd⟩ := IPT.brk_length 0 qd q' hbrk
  omega

/-- Simulation of an abstract `brk k` leaf step. -/
theorem sim_brk {t : IPT.T} (hden : Den P (.node P.root) t) {p : List Bool} {k m : ℕ}
    (hdes : IPT.descend t p = (.brk k, p ++ List.replicate m false))
    (hR : RunLe P.Z (p ++ List.replicate m false)) {q' : List Bool}
    (hbrk : IPT.brk k (p ++ List.replicate m false) = some q') {g : ℕ} (hm : m ≤ g)
    (vs : List ℕ) :
    ∃ n g', Reach (mach P) (.node P.root) (tpc p 0 g vs vs.length) 1 n (.node P.root)
      (tpc q' 0 g' vs vs.length) 1 ∧ p.length + g ≤ q'.length + g' := by
  have hid := IPT.descend_idem t p
  rw [hdes] at hid
  obtain ⟨n, r⟩ := leaf_brk (P := P) hden (q := p ++ List.replicate m false) (by rw [hid])
    (by rw [hid]) (g := g - m) (vs := vs) hR hbrk
  have hT : tpc p 0 g vs vs.length = tpc (p ++ List.replicate m false) 0 (g - m) vs vs.length := by
    rw [tpc_pad]; congr 1; omega
  refine ⟨_, _, Reach.cast_start r hT.symm, ?_⟩
  obtain ⟨d, hd⟩ := IPT.brk_length k _ q' hbrk
  have : (p ++ List.replicate m false).length = p.length + m := by simp
  omega

/-- Simulation of an abstract `cont k` leaf step. -/
theorem sim_cont {t : IPT.T} (hden : Den P (.node P.root) t) {p : List Bool} {k m : ℕ}
    (hdes : IPT.descend t p = (.cont k, p ++ List.replicate m false))
    (hR : RunLe P.Z (p ++ List.replicate m false)) (hk : 1 ≤ k)
    (hc : k ≤ (p ++ List.replicate m false).count true)
    (htr : P.trap = true → ((p ++ List.replicate m false).reverse.take k).all id = true)
    {g : ℕ} (hm : m ≤ g) (vs : List ℕ) :
    ∃ n g', Reach (mach P) (.node P.root) (tpc p 0 g vs vs.length) 1 n (.node P.root)
      (tpc (IPT.cont k (p ++ List.replicate m false)) 0 g' vs vs.length) 1 ∧
      p.length + g ≤ (IPT.cont k (p ++ List.replicate m false)).length + g' := by
  have hid := IPT.descend_idem t p
  rw [hdes] at hid
  obtain ⟨n, G, r, -, hG⟩ := leaf_cont (P := P) hden (q := p ++ List.replicate m false)
    (by rw [hid]) (by rw [hid]) hk hc htr (g := g - m) (vs := vs) hR
  have hT : tpc p 0 g vs vs.length = tpc (p ++ List.replicate m false) 0 (g - m) vs vs.length := by
    rw [tpc_pad]; congr 1; omega
  refine ⟨_, _, Reach.cast_start r hT.symm, ?_⟩
  simp at hG; omega

/-! ## Simulation of abstract runs -/

/-- Conditions on the leaves of the program tree (checked on the concrete tree). -/
def LeafOK (P : Prog) (lay : List ℕ) (Fmin : ℕ) (q : List Bool) : IPT.Lf → Prop
  | .inc x => q.length + P.kOf x + 3 ≤ Fmin ∧ RunLe P.Z q ∧ x ∈ lay ∧
      P.kOf x = lay.length - lay.idxOf x
  | .dnz x => q.length + P.kOf x + 3 ≤ Fmin ∧ RunLe P.Z q ∧ x ∈ lay ∧
      P.kOf x = lay.length - lay.idxOf x
  | .brk _ => q.length ≤ Fmin ∧ RunLe P.Z q
  | .cont k => q.length ≤ Fmin ∧ RunLe P.Z q ∧ 1 ≤ k ∧ k ≤ q.count true ∧
      (P.trap = true → (q.reverse.take k).all id = true)
  | _ => True

def TreeOK (P : Prog) (lay : List ℕ) (Fmin : ℕ) (t : IPT.T) : Prop :=
  ∀ q l, IPT.sub t q = some (.leaf l) → LeafOK P lay Fmin q l

/-- One quiet abstract step is realised by the machine, between canonical tapes; the
distance from the marker to the register file does not shrink. -/
theorem sim_step {t : IPT.T} (hden : Den P (.node P.root) t) {lay : List ℕ} (hnd : lay.Nodup)
    {Fmin : ℕ} (hok : TreeOK P lay Fmin t) {c c' : IPT.Cfg} (hv : IPT.Valid t c.p)
    (hs : IPT.step t c = some (c', false)) {g : ℕ} (hF : Fmin ≤ c.p.length + g) :
    ∃ n g', Reach (mach P) (.node P.root) (tpc c.p 0 g (lay.map c.r) lay.length) 1 n (.node P.root)
      (tpc c'.p 0 g' (lay.map c'.r) lay.length) 1 ∧ c.p.length + g ≤ c'.p.length + g' := by
  obtain ⟨m, hm⟩ := IPT.descend_valid hv
  have hsub := IPT.sub_descend t c.p
  rw [hm] at hsub
  obtain ⟨p, r⟩ := c
  simp only at hm hsub hv hF ⊢
  have hlen : (p ++ List.replicate m false).length = p.length + m := by simp
  unfold IPT.step at hs
  simp only at hs
  rw [show IPT.descend t p = ((IPT.descend t p).1, p ++ List.replicate m false) by rw [← hm]] at hs
  generalize hl : (IPT.descend t p).1 = l at hs hsub
  have hdes : IPT.descend t p = (l, p ++ List.replicate m false) := by rw [← hl, ← hm]
  rcases hsub with hsub | ⟨-, hh⟩
  swap
  · subst hh; simp at hs
  have hlok := hok _ _ hsub
  cases l with
  | inc x =>
    obtain ⟨hD, hR, hx, hk⟩ := hlok
    dsimp only at hs
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨q', hq', he⟩ := hs
    cases he
    obtain ⟨n, g', r1, h1⟩ := sim_inc (r := r) hden hnd hdes hx hk hR hq' (g := g)
      (by simp only [List.length_append, List.length_replicate] at hD ⊢; omega)
    exact ⟨n, g', r1, h1.ge⟩
  | dnz x =>
    obtain ⟨hD, hR, hx, hk⟩ := hlok
    dsimp only at hs
    by_cases h0 : r x = 0
    · rw [ite_eq_left h0] at hs
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨q', hq', he⟩ := hs
      cases he
      exact sim_dnz0 hden hnd hdes hx h0 hk hR hq' (g := g) (by simp only [List.length_append, List.length_replicate] at hD ⊢; omega)
    · rw [ite_eq_right h0] at hs
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨q', hq', he⟩ := hs
      cases he
      obtain ⟨n, g', r1, h1⟩ := sim_dnzS (r := r) hden hnd hdes hx h0 hk hR hq' (g := g)
        (by simp only [List.length_append, List.length_replicate] at hD ⊢; omega)
      exact ⟨n, g', r1, (Nat.le_add_right _ 2).trans h1⟩
  | brk k =>
    obtain ⟨hD, hR⟩ := hlok
    dsimp only at hs
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨q', hq', he⟩ := hs
    cases he
    simpa using sim_brk hden hdes hR hq' (g := g) (by simp only [List.length_append, List.length_replicate] at hD; omega) (lay.map r)
  | cont k =>
    obtain ⟨hD, hR, hk, hc, htr⟩ := hlok
    dsimp only at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨he, -⟩ := hs
    cases he
    simpa using sim_cont hden hdes hR hk hc htr (g := g) (by simp only [List.length_append, List.length_replicate] at hD; omega) (lay.map r)
  | beep => dsimp only at hs; simp at hs
  | halt => dsimp only at hs; simp at hs
  | exit _ => dsimp only at hs; simp at hs

theorem sim_stepG {t : IPT.T} (hden : Den P (.node P.root) t) {lay : List ℕ} (hnd : lay.Nodup)
    {Fmin : ℕ} {Pq : List Bool → Prop}
    (hok : ∀ q l, IPT.sub t q = some (.leaf l) → Pq q → LeafOK P lay Fmin q l)
    {c c' : IPT.Cfg} (hpq : Pq (IPT.descend t c.p).2) (hv : IPT.Valid t c.p)
    (hs : IPT.step t c = some (c', false)) {g : ℕ} (hF : Fmin ≤ c.p.length + g) :
    ∃ n g', Reach (mach P) (.node P.root) (tpc c.p 0 g (lay.map c.r) lay.length) 1 n (.node P.root)
      (tpc c'.p 0 g' (lay.map c'.r) lay.length) 1 ∧
      c.p.length + g + 2 * IPT.gr t c ≤ c'.p.length + g' := by
  have hgr : IPT.gr t c = (match (IPT.descend t c.p).1 with
      | .dnz x => if c.r x = 0 then 0 else 1
      | _ => 0) := by
    unfold IPT.gr; rcases IPT.descend t c.p with ⟨l, q⟩; cases l <;> rfl
  rw [hgr]
  obtain ⟨m, hm⟩ := IPT.descend_valid hv
  have hsub := IPT.sub_descend t c.p
  rw [hm] at hsub
  obtain ⟨p, r⟩ := c
  simp only at hm hsub hv hF hpq ⊢
  have hlen : (p ++ List.replicate m false).length = p.length + m := by simp
  unfold IPT.step at hs
  simp only at hs
  rw [show IPT.descend t p = ((IPT.descend t p).1, p ++ List.replicate m false) by rw [← hm]] at hs
  generalize hl : (IPT.descend t p).1 = l at hs hsub ⊢
  have hdes : IPT.descend t p = (l, p ++ List.replicate m false) := by rw [← hl, ← hm]
  rcases hsub with hsub | ⟨-, hh⟩
  swap
  · subst hh; simp at hs
  have hlok := hok _ _ hsub (by rw [← hm]; exact hpq)
  cases l with
  | inc x =>
    obtain ⟨hD, hR, hx, hk⟩ := hlok
    dsimp only at hs
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨q', hq', he⟩ := hs
    cases he
    obtain ⟨n, g', r1, h1⟩ := sim_inc (r := r) hden hnd hdes hx hk hR hq' (g := g)
      (by simp only [List.length_append, List.length_replicate] at hD ⊢; omega)
    exact ⟨n, g', r1, by simpa using h1.ge⟩
  | dnz x =>
    obtain ⟨hD, hR, hx, hk⟩ := hlok
    dsimp only at hs
    by_cases h0 : r x = 0
    · rw [ite_eq_left h0] at hs
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨q', hq', he⟩ := hs
      cases he
      obtain ⟨n, g', r1, h1⟩ := sim_dnz0 (r := r) hden hnd hdes hx h0 hk hR hq' (g := g)
        (by simp only [List.length_append, List.length_replicate] at hD ⊢; omega)
      exact ⟨n, g', r1, by simpa [h0] using h1⟩
    · rw [ite_eq_right h0] at hs
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨q', hq', he⟩ := hs
      cases he
      obtain ⟨n, g', r1, h1⟩ := sim_dnzS (r := r) hden hnd hdes hx h0 hk hR hq' (g := g)
        (by simp only [List.length_append, List.length_replicate] at hD ⊢; omega)
      exact ⟨n, g', r1, by simpa [h0] using h1⟩
  | brk k =>
    obtain ⟨hD, hR⟩ := hlok
    dsimp only at hs
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨q', hq', he⟩ := hs
    cases he
    simpa using sim_brk hden hdes hR hq' (g := g) (by simp only [List.length_append, List.length_replicate] at hD; omega) (lay.map r)
  | cont k =>
    obtain ⟨hD, hR, hk, hc, htr⟩ := hlok
    dsimp only at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨he, -⟩ := hs
    cases he
    simpa using sim_cont hden hdes hR hk hc htr (g := g) (by simp only [List.length_append, List.length_replicate] at hD; omega) (lay.map r)
  | beep => dsimp only at hs; simp at hs
  | halt => dsimp only at hs; simp at hs
  | exit _ => dsimp only at hs; simp at hs

/-- Quiet abstract runs are realised by the machine. -/
theorem sim_reach {t : IPT.T} (hden : Den P (.node P.root) t) {lay : List ℕ} (hnd : lay.Nodup)
    {Fmin : ℕ} (hok : TreeOK P lay Fmin t) {c c' : IPT.Cfg} (h : IPT.Reach t c c')
    (hv : IPT.Valid t c.p) {g : ℕ} (hF : Fmin ≤ c.p.length + g) :
    ∃ n g', Reach (mach P) (.node P.root) (tpc c.p 0 g (lay.map c.r) lay.length) 1 n (.node P.root)
      (tpc c'.p 0 g' (lay.map c'.r) lay.length) 1 ∧ c.p.length + g ≤ c'.p.length + g' := by
  induction h generalizing g with
  | refl c => exact ⟨0, g, by simpa using Reach.refl (mach P) _ _ 1, le_rfl⟩
  | tail hs _ ih =>
    obtain ⟨n1, g1, r1, h1⟩ := sim_step hden hnd hok hv hs hF
    obtain ⟨n2, g2, r2, h2⟩ := ih (IPT.step_valid hs) (g := g1) (by omega)
    exact ⟨_, _, r1.trans r2, by omega⟩

/-- Counted runs below `q0` are realised by the machine; every nonzero `dnz` step moves the
register file two cells further away. -/
theorem sim_reachC {t : IPT.T} (hden : Den P (.node P.root) t) {lay : List ℕ} (hnd : lay.Nodup)
    {Fmin : ℕ} {q0 : List Bool}
    (hok : ∀ q l, IPT.sub t q = some (.leaf l) → q0 <+: q → LeafOK P lay Fmin q l)
    {c c' : IPT.Cfg} {N : ℕ} (h : IPT.CR t q0 c c' N) (hv : IPT.Valid t c.p) {g : ℕ}
    (hF : Fmin ≤ c.p.length + g) :
    ∃ n g', Reach (mach P) (.node P.root) (tpc c.p 0 g (lay.map c.r) lay.length) 1 n (.node P.root)
      (tpc c'.p 0 g' (lay.map c'.r) lay.length) 1 ∧ c.p.length + g + 2 * N ≤ c'.p.length + g' := by
  induction h generalizing g with
  | refl c => exact ⟨0, g, by simpa using Reach.refl (mach P) _ _ 1, by simp⟩
  | tail hs hp _ ih =>
    obtain ⟨n1, g1, r1, h1⟩ := sim_stepG hden hnd (Pq := fun q => q0 <+: q) hok hp hv hs hF
    obtain ⟨n2, g2, r2, h2⟩ := ih (IPT.step_valid hs) (g := g1) (by omega)
    exact ⟨_, _, r1.trans r2, by omega⟩

/-! ## Translation invariance -/

def shiftT (d : ℤ) (t : ℤ → Bool) : ℤ → Bool := fun x => t (x - d)

def shiftC {E : Type} (d : ℤ) (c : FCfg Q E) : FCfg Q E := ⟨c.state, shiftT d c.tape, c.head + d⟩

theorem step_shift {E : Type} (A : Frag Q E) (d : ℤ) (c : FCfg Q E) :
    A.step (shiftC d c) = shiftC d (A.step c) := by
  rcases c with ⟨_ | e, t, h⟩
  · simp only [shiftC, Frag.step, shiftT, add_sub_cancel_right]
    congr 1
    · funext x
      simp only [Function.update_apply, shiftT]
      by_cases hx : x = h + d
      · subst hx; simp
      · rw [if_neg hx, if_neg (by omega)]
    · cases (A.δ _ (t h)).2.1 <;> simp [moveHead] <;> ring
  · rfl

theorem iterate_shift {E : Type} (A : Frag Q E) (d : ℤ) :
    ∀ (k : ℕ) (c : FCfg Q E), A.step^[k] (shiftC d c) = shiftC d (A.step^[k] c)
  | 0, _ => rfl
  | k + 1, c => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_shift, iterate_shift A d k]

theorem Reach.shift {E : Type} {A : Frag Q E} {q q' : Q} {t t' : ℤ → Bool} {x x' : ℤ} {n : ℕ}
    (r : Reach A q t x n q' t' x') (d : ℤ) :
    Reach A q (shiftT d t) (x + d) n q' (shiftT d t') (x' + d) := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := iterate_shift A d n ⟨.inl q, t, x⟩
    simp only [shiftC] at this
    rw [this, r.1]
  · have := iterate_shift A d j ⟨.inl q, t, x⟩
    simp only [shiftC] at this
    rw [this]; exact r.2 j hj

theorem Runs.shift {E : Type} {A : Frag Q E} {q : Q} {t t' : ℤ → Bool} {x x' : ℤ} {n : ℕ} {e : E}
    (r : A.Runs q t x n e t' x') (d : ℤ) :
    A.Runs q (shiftT d t) (x + d) n e (shiftT d t') (x' + d) := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := iterate_shift A d n ⟨.inl q, t, x⟩
    simp only [shiftC] at this
    rw [this, r.1]
  · have := iterate_shift A d j ⟨.inl q, t, x⟩
    simp only [shiftC] at this
    rw [this]; exact r.2 j hj

/-! ## Round boundaries -/

/-- Restart: `CONT 1` on the last cell of `pc` (at least one `1` in `pc`) clears back over one
`1` and walks to the root; the new path is what `IPT.cont 1` leaves. -/
theorem restart (Rest : List Bool) {pc : List Bool} (hR : RunLe P.Z pc)
    (hc : 1 ≤ pc.count true) (htr : P.trap = true → (pc.reverse.take 1).all id = true) :
    ∃ n z, Reach (mach P) (.CONT 1) (tapeL (true :: (pc ++ Rest))) pc.length n (.node P.root)
      (tapeL (true :: (IPT.cont 1 pc ++ (List.replicate z false ++ Rest)))) 1 ∧
      (IPT.cont 1 pc).length + z = pc.length := by
  obtain ⟨n1, r1⟩ := reach_cont (P := P) Rest pc 1 le_rfl hc htr
  set p0 := (IPT.contR 1 pc.reverse).reverse with hp0
  obtain ⟨d, hd⟩ := IPT.contR_drop 1 pc.reverse
  have hp0q : p0 = pc.take (pc.length - d) := by rw [hp0, hd, List.reverse_drop]; simp
  have hlen : (IPT.contR 1 pc.reverse).length = p0.length := by simp [hp0]
  rw [hlen] at r1
  obtain ⟨n2, r2⟩ := reach_walk (P := P) (List.replicate (pc.length - p0.length) false ++ Rest) p0 0
    (by rw [hp0q]; exact hR.take _) (by rw [hp0q]; simpa using (hR.take _).trail_le)
  obtain ⟨z, hz⟩ := IPT.norm_eq_append p0
  have hcont : IPT.cont 1 pc = IPT.norm p0 := by simp [IPT.cont, hp0]
  have hpl : p0.length ≤ pc.length := by rw [hp0q]; simp
  refine ⟨_, z + (pc.length - p0.length), Reach.cast (r1.trans' r2 rfl rfl) ?_ rfl, ?_⟩
  · rw [hcont]
    conv_lhs => rw [hz]
    simp only [List.append_assoc, rep_merge]
    rw [show (IPT.norm p0 ++ List.replicate z false).length = p0.length by rw [← hz]]
  · rw [hcont]
    have := congrArg List.length hz
    simp at this; omega

/-- Exit: at the root with the path of an `exit e` leaf, the machine leaves the body with
`e`, the last path bit cleared and the head one cell to its left. -/
theorem exit_run {t : IPT.T} (hden : Den P (.node P.root) t) {q : List Bool} {e : Bool}
    (hdes : IPT.descend t q = (.exit e, q)) (Rest : List Bool) :
    ∃ n, (mach P).Runs (.node P.root) (tapeL (true :: (q ++ Rest))) 1 n e
      (Function.update (tapeL (true :: (q ++ Rest))) (q.length : ℤ) false) ((q.length : ℤ) - 1) := by
  have hq : (IPT.descend t q).2 = q := by rw [hdes]
  obtain ⟨n1, i', b, r1, hb, hδ⟩ := reach_descend (P := P) (tapeL (true :: (q ++ Rest))) t P.root q
    1 hden (by
      intro i hi; rw [hq] at hi ⊢
      have := tapeL_get (true :: (q ++ Rest)) (i + 1) (by simp; omega)
      rw [show ((i + 1 : ℕ) : ℤ) = 1 + i by push_cast; ring] at this
      rw [this]; simp [List.getElem_append_left hi, List.getD_eq_getElem?_getD, hi])
  rw [hq] at r1 hb
  rw [hdes] at hδ
  have hrun := runs_one (A := mach P) (q := .node i') (e := e) (w := false) (d := false)
    (t := tapeL (true :: (q ++ Rest))) (h := 1 + (q.length : ℤ) - 1) (by rw [hb, hδ]; rfl)
  have h := Reach.runs' r1 hrun rfl rfl
  rw [moveHead_false, show (1 : ℤ) + q.length - 1 = q.length by ring] at h
  exact ⟨_, h⟩

/-! ## The writer -/

/-- Writes `M` (from its first cell, the marker, to its last) right to left, starting on the
cell of `M`'s last element, and stops one cell right of the first element. -/
def writeR (M : List Bool) (hM : 0 < M.length) : Frag (Fin M.length) Unit where
  δ i _ :=
    if h : i.val + 1 < M.length then (M[M.length - 1 - i.val], false, .inl ⟨i.val + 1, h⟩)
    else (M[M.length - 1 - i.val], true, .inr ())
  start := ⟨0, hM⟩

theorem writeR_runs (M : List Bool) (hM : 0 < M.length) :
    (writeR M hM).Runs (writeR M hM).start (fun _ => false) 0 M.length ()
      (shiftT (-((M.length : ℤ) - 1)) (tapeL M)) (-((M.length : ℤ) - 1) + 1) := by
  -- the tape after `i` writes: the last `i` cells of `M`, ending at cell `0`
  let Ti : ℕ → ℤ → Bool := fun i x =>
    if -(i : ℤ) < x ∧ x ≤ 0 then M.getD (M.length - 1 - (-x).toNat) false else false
  have hstep : ∀ i (hi : i < M.length), (writeR M hM).step^[i]
      ⟨.inl (writeR M hM).start, fun _ => false, 0⟩ = ⟨.inl ⟨i, hi⟩, Ti i, -(i : ℤ)⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      simp only [Function.iterate_zero, id, FCfg.mk.injEq]
      refine ⟨rfl, ?_, by simp⟩
      funext x; simp only [Ti]; rw [if_neg (by omega)]
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hδ : (writeR M hM).δ ⟨i, by omega⟩ (Ti i (-(i : ℤ))) =
          (M[M.length - 1 - i], false, .inl ⟨i + 1, hi⟩) := by
        simp only [writeR, dite_eq_left_iff]; rw [dif_pos hi]
      simp only [Frag.step, hδ, FCfg.mk.injEq]
      refine ⟨trivial, ?_, by simp [moveHead]; ring⟩
      funext x
      simp only [Function.update_apply, Ti]
      by_cases hx : x = -(i : ℤ)
      · subst hx
        rw [if_pos rfl, if_pos (by omega)]
        simp [List.getD_eq_getElem?_getD, show M.length - 1 - i < M.length by omega]
      · rw [if_neg hx]
        by_cases h1 : -(i : ℤ) < x ∧ x ≤ 0
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m, M.length = m + 1 := ⟨M.length - 1, by omega⟩
    have hδ : (writeR M hM).δ ⟨m, by omega⟩ (Ti m (-(m : ℤ))) = (M[M.length - 1 - m], true, .inr ()) := by
      simp only [writeR]; rw [dif_neg (by omega)]
    have e := congrArg (fun n => (writeR M hM).step^[n]
      ⟨.inl (writeR M hM).start, fun _ => false, 0⟩) hm
    rw [e, Function.iterate_succ_apply', hstep m (by omega)]
    simp only [Frag.step, hδ, FCfg.mk.injEq]
    refine ⟨trivial, ?_, by simp [moveHead]; omega⟩
    funext x
    simp only [Function.update_apply, shiftT, tapeL, Ti]
    by_cases hx : x = -(m : ℤ)
    · subst hx
      rw [if_pos rfl, if_pos (by omega)]
      simp only [List.getD_eq_getElem?_getD]
      rw [show (-(m : ℤ) - -((M.length : ℤ) - 1)).toNat = M.length - 1 - m by omega]
      simp [show M.length - 1 - m < M.length by omega]
    · rw [if_neg hx]
      by_cases h1 : -(m : ℤ) < x ∧ x ≤ 0
      · rw [if_pos h1, if_pos (by omega)]
        congr 1; omega
      · rw [if_neg h1]
        split_ifs with h2
        · simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by omega)]; rfl
        · rfl
  · rw [hstep j hj]; rfl

/-! ## Restriction to a finite set of states -/

/-- A set of states closed under the transitions. -/
def Closed {E : Type} (A : Frag Q E) (S : Finset Q) : Prop :=
  ∀ q ∈ S, ∀ b q', (A.δ q b).2.2 = .inl q' → q' ∈ S

def restrict {E : Type} (A : Frag Q E) (S : Finset Q) (hS : Closed A S) (s0 : Q) (h0 : s0 ∈ S) :
    Frag {q // q ∈ S} E where
  δ q b :=
    ((A.δ q.1 b).1, (A.δ q.1 b).2.1,
      match h : (A.δ q.1 b).2.2 with
      | .inl q' => .inl ⟨q', hS q.1 q.2 b q' h⟩
      | .inr e => .inr e)
  start := ⟨s0, h0⟩

def liftC {E : Type} {S : Finset Q} (c : FCfg {q // q ∈ S} E) : FCfg Q E :=
  ⟨c.state.elim (fun q => .inl q.1) .inr, c.tape, c.head⟩

theorem step_liftC {E : Type} (A : Frag Q E) (S : Finset Q) (hS : Closed A S) (s0 : Q)
    (h0 : s0 ∈ S) (c : FCfg {q // q ∈ S} E) :
    A.step (liftC c) = liftC ((restrict A S hS s0 h0).step c) := by
  rcases c with ⟨_ | e, t, h⟩
  · rename_i q
    simp only [liftC, Frag.step, Sum.elim_inl, restrict]
    congr 1
    split <;> simp_all
  · rfl

theorem Runs.restrict {E : Type} {A : Frag Q E} {S : Finset Q} (hS : Closed A S) {s0 : Q}
    (h0 : s0 ∈ S) {q : Q} (hq : q ∈ S) {t t' : ℤ → Bool} {x x' : ℤ} {n : ℕ} {e : E}
    (r : A.Runs q t x n e t' x') :
    (IPTM.restrict A S hS s0 h0).Runs ⟨q, hq⟩ t x n e t' x' := by
  have key := iterate_comm A.step (IPTM.restrict A S hS s0 h0).step liftC (fun _ => True)
    (fun c _ => step_liftC A S hS s0 h0 c) n ⟨.inl ⟨q, hq⟩, t, x⟩ (fun _ _ => trivial)
  have key' : ∀ j, A.step^[j] ⟨.inl q, t, x⟩ =
      liftC ((IPTM.restrict A S hS s0 h0).step^[j] ⟨.inl ⟨q, hq⟩, t, x⟩) := fun j =>
    iterate_comm A.step (IPTM.restrict A S hS s0 h0).step liftC (fun _ => True)
      (fun c _ => step_liftC A S hS s0 h0 c) j ⟨.inl ⟨q, hq⟩, t, x⟩ (fun _ _ => trivial)
  refine ⟨?_, fun j hj => ?_⟩
  · have h1 := r.1
    rw [key' n] at h1
    generalize (IPTM.restrict A S hS s0 h0).step^[n] ⟨.inl ⟨q, hq⟩, t, x⟩ = c at h1
    rcases c with ⟨_ | e', t2, x2⟩ <;> simp_all [liftC]
  · have h1 := r.2 j hj
    rw [key' j] at h1
    generalize (IPTM.restrict A S hS s0 h0).step^[j] ⟨.inl ⟨q, hq⟩, t, x⟩ = c at h1
    rcases c with ⟨_ | e', t2, x2⟩ <;> simp_all [liftC]

end IPTM
end BBB
