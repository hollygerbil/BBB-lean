import BBB.IPTM

/-!
# A looping writer

The writer of `IPSmall` writes the initial tape cell by cell, one state per cell. Most of
that tape is fixed structure: `2M` empty register blocks `1 0` and the gap. This writer
writes, right to left,

* straight (one state per cell): the blocks `Sfx` of the INIT registers, a spacing `0`, and
  a unary counter `1^M`;
* then a loop (12 states): write two empty blocks at the left end of the file, walk right to
  the counter, erase its first `1`; if `1`s remain, walk back left; otherwise walk back and
  finish: the gap of `8` zeros, the path bit and the marker (8 states).

The counter is consumed completely, so the final tape is exactly the old writer's tape.
The states are `Q.Wr i` (straight part) and `Q.D false k`, `k < 20` (loop), as a separate
`Frag Q Unit` restricted to these `C.length + 20` states.
-/

namespace BBB
namespace IPW

open Function BL Frag IPTM

/-- Loop states: `0` f, `1` g, `2` X0, `3` X1, `4` a, `5` b, `6` c, `7` d, `8` e, `9` e',
`10` f', `11` g', `12..17` H0..H5, `18` M1, `19` M2. -/
def loopδ : ℕ → Bool → Bool × Bool × (Q ⊕ Unit)
  | 0, true => (true, false, .inl (.D false 0))
  | 0, false => (false, false, .inl (.D false 1))
  | 1, true => (true, false, .inl (.D false 0))
  | 1, false => (true, false, .inl (.D false 2))
  | 2, _ => (false, false, .inl (.D false 3))
  | 3, _ => (true, true, .inl (.D false 4))
  | 4, true => (true, true, .inl (.D false 4))
  | 4, false => (false, true, .inl (.D false 5))
  | 5, true => (true, true, .inl (.D false 4))
  | 5, false => (false, true, .inl (.D false 6))
  | 6, false => (false, true, .inl (.D false 6))
  | 6, true => (false, true, .inl (.D false 7))
  | 7, true => (true, false, .inl (.D false 8))
  | 7, false => (false, false, .inl (.D false 9))
  | 8, false => (false, false, .inl (.D false 8))
  | 8, true => (true, false, .inl (.D false 0))
  | 9, false => (false, false, .inl (.D false 9))
  | 9, true => (true, false, .inl (.D false 10))
  | 10, true => (true, false, .inl (.D false 10))
  | 10, false => (false, false, .inl (.D false 11))
  | 11, true => (true, false, .inl (.D false 10))
  | 11, false => (false, false, .inl (.D false 12))
  | 12, _ => (false, false, .inl (.D false 13))
  | 13, _ => (false, false, .inl (.D false 14))
  | 14, _ => (false, false, .inl (.D false 15))
  | 15, _ => (false, false, .inl (.D false 16))
  | 16, _ => (false, false, .inl (.D false 17))
  | 17, _ => (false, false, .inl (.D false 18))
  | 18, _ => (true, false, .inl (.D false 19))
  | 19, _ => (true, true, .inr ())
  | _, s => (s, false, .inr ())

def δW (C : List Bool) : Q → Bool → Bool × Bool × (Q ⊕ Unit)
  | .Wr i, _ => (C.getD (C.length - 1 - i) false, false,
      .inl (if i + 1 < C.length then .Wr (i + 1) else .D false 0))
  | .D false k, s => loopδ k s
  | _, s => (s, false, .inr ())

def wrt (C : List Bool) : Frag Q Unit := ⟨δW C, .Wr 0⟩

local notation:max "Zs" k:max => List.replicate k false

/-- One step on a list tape. -/
theorem stepL {E : Type} {A : Frag Q E} {q q' : Q} (F W : List Bool) {s w d : Bool}
    (hδ : A.δ q s = (w, d, .inl q')) :
    Reach A q (tapeL (F ++ s :: W)) F.length 1 q' (tapeL (F ++ w :: W)) (moveHead d F.length) := by
  have := step_at (A := A) (tapeL_at F W s) hδ
  rwa [tapeL_update_mid] at this

/-- One step on a list tape, at a position given up to equality. -/
theorem stepX {E : Type} {A : Frag Q E} {q q' : Q} (F W : List Bool) {s w d : Bool}
    (hδ : A.δ q s = (w, d, .inl q')) {x : ℤ} (hx : x = F.length) :
    Reach A q (tapeL (F ++ s :: W)) x 1 q' (tapeL (F ++ w :: W)) (moveHead d x) := by
  subst hx; exact stepL F W hδ

theorem tapeL_zeros (k : ℕ) : tapeL (Zs k) = fun _ => false := by
  funext p; simp only [tapeL]; split_ifs <;> simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

theorem tapeL_app_zeros (L : List Bool) : ∀ k, tapeL (L ++ Zs k) = tapeL L
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ', ← List.append_assoc, tapeL_snoc_false, tapeL_app_zeros L k]

/-! ## The straight part -/

theorem straight (C : List Bool) (hC : 0 < C.length) (K : ℕ) (hK : C.length ≤ K) :
    ∀ i ≤ C.length, Reach (wrt C) (.Wr 0) (tapeL (Zs K)) ((K : ℤ) - 1) i
      (if i < C.length then .Wr i else .D false 0)
      (tapeL (Zs (K - i) ++ C.drop (C.length - i))) ((K : ℤ) - 1 - i)
  | 0, _ => by simpa [hC] using Reach.refl (wrt C) (.Wr 0) (tapeL (Zs K)) ((K : ℤ) - 1)
  | i + 1, hi => by
    have ih := straight C hC K hK i (by omega)
    rw [if_pos (show i < C.length by omega)] at ih
    have hF : Zs (K - i) ++ C.drop (C.length - i) =
        Zs (K - (i + 1)) ++ false :: C.drop (C.length - i) := by
      rw [show K - i = K - (i + 1) + 1 by omega, List.replicate_succ']; simp
    rw [hF] at ih
    have hδ : (wrt C).δ (.Wr i) false = (C.getD (C.length - 1 - i) false, false,
        .inl (if i + 1 < C.length then .Wr (i + 1) else .D false 0)) := rfl
    have r1 := stepX (A := wrt C) (Zs (K - (i + 1))) (C.drop (C.length - i)) hδ
      (x := (K : ℤ) - 1 - i) (by simp; omega)
    have r := ih.trans r1
    have hD : C.getD (C.length - 1 - i) false :: C.drop (C.length - i) =
        C.drop (C.length - (i + 1)) := by
      rw [show C.length - (i + 1) = C.length - 1 - i by omega,
        List.drop_eq_getElem_cons (show C.length - 1 - i < C.length by omega),
        show C.length - 1 - i + 1 = C.length - i by omega]
      simp [List.getD_eq_getElem?_getD, show C.length - 1 - i < C.length by omega]
    rw [hD] at r
    exact IPTM.Reach.cast_end r (by simp; ring)

/-! ## One round of the loop -/

theorem zs_cons (j : ℕ) (X : List Bool) : Zs j ++ false :: X = false :: (Zs j ++ X) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, ih]

/-- The part of the tape from the left end of the file, after `j` rounds. -/
def Lr (S0 : List ℕ) (v M j : ℕ) : List Bool :=
  encL (List.replicate (2 * j) 0) ++ (encL S0 ++ (List.replicate (v + 1) true ++
    (false :: false :: (Zs j ++ List.replicate (M - j) true))))

theorem encL_rep0 (j : ℕ) : encL (List.replicate (2 * (j + 1)) 0) =
    true :: false :: true :: false :: encL (List.replicate (2 * j) 0) := by
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, List.replicate_succ, List.replicate_succ]
  simp [blk]

theorem loop_iter (C : List Bool) (S0 : List ℕ) (v M j : ℕ) (hj : j < M) (q : ℕ) :
    ∃ k, Reach (wrt C) (.D false 0) (tapeL (Zs (q + 4) ++ Lr S0 v M j)) ((q : ℤ) + 3) k
      (if j + 1 < M then .D false 0 else .D false 10)
      (tapeL (Zs q ++ Lr S0 v M (j + 1))) ((q : ℤ) - 1) := by
  set E1 := encL (List.replicate (2 * j) 0) with hE1
  set E2 := encL S0 with hE2
  obtain ⟨m, hm⟩ : ∃ m, M - j = m + 1 := ⟨M - j - 1, by omega⟩
  set Rt : List Bool := Zs j ++ true :: List.replicate m true with hRt
  set L := Lr S0 v M j with hL
  have hLr : L = E1 ++ (E2 ++ (List.replicate (v + 1) true ++ (false :: false :: Rt))) := by
    simp [hL, Lr, hm, List.replicate_succ, E1, E2, Rt]
  -- the four writes, then two steps right
  have r1 := stepX (A := wrt C) (q := .D false 0) (Zs q ++ [false, false, false]) L
    (s := false) (w := false) (d := false) (q' := .D false 1) rfl (x := (q : ℤ) + 3) (by simp)
  have r2 := stepX (A := wrt C) (q := .D false 1) (Zs q ++ [false, false]) (false :: L)
    (s := false) (w := true) (d := false) (q' := .D false 2) rfl (x := (q : ℤ) + 2) (by simp)
  have r3 := stepX (A := wrt C) (q := .D false 2) (Zs q ++ [false]) (true :: false :: L)
    (s := false) (w := false) (d := false) (q' := .D false 3) rfl (x := (q : ℤ) + 1) (by simp)
  have r4 := stepX (A := wrt C) (q := .D false 3) (Zs q) (false :: true :: false :: L)
    (s := false) (w := true) (d := true) (q' := .D false 4) rfl (x := (q : ℤ)) (by simp)
  have r5 := stepX (A := wrt C) (q := .D false 4) (Zs q ++ [true]) (true :: false :: L)
    (s := false) (w := false) (d := true) (q' := .D false 5) rfl (x := (q : ℤ) + 1) (by simp)
  have r6 := stepX (A := wrt C) (q := .D false 5) (Zs q ++ [true, false]) (false :: L)
    (s := true) (w := true) (d := true) (q' := .D false 4) rfl (x := (q : ℤ) + 2) (by simp)
  -- scan right to the end of the file
  obtain ⟨k7, r7⟩ := reach_scan (A := wrt C) (f := .D false 4) (f0 := .D false 5) rfl rfl rfl
    (List.replicate (2 * j) 0 ++ S0 ++ [v]) 0 (Zs q ++ [true, false, true]) (false :: Rt)
  have hscan : encL (List.replicate (2 * j) 0 ++ S0 ++ [v]) =
      E1 ++ (E2 ++ (List.replicate (v + 1) true ++ [false])) := by
    simp [encL_append, blk, E1, E2]
  rw [hscan] at r7
  -- spacing, skip the erased cells, erase one counter cell
  set Pp : List Bool := Zs q ++ true :: false :: true :: false :: E1 ++
    (E2 ++ List.replicate (v + 1) true) with hPp
  have r8 := stepX (A := wrt C) (q := .D false 5) (Pp ++ [false]) Rt (s := false) (w := false)
    (d := true) (q' := .D false 6) rfl (x := ((Pp ++ [false]).length : ℤ)) rfl
  have r9 := reach_runR (A := wrt C) (q := .D false 6) (b := false) rfl j
    (tapeL (Pp ++ [false] ++ false :: Rt)) ((Pp.length : ℤ) + 2) (fun i hi => by
      have := tapeL_rep (Pp ++ [false, false]) (true :: List.replicate m true) j false hi
      convert this using 2 <;> simp [Rt] <;> ring)
  have r10 := stepX (A := wrt C) (q := .D false 6) (Pp ++ false :: false :: Zs j)
    (List.replicate m true) (s := true) (w := false) (d := true) (q' := .D false 7) rfl
    (x := (Pp.length : ℤ) + 2 + j) (by simp; ring)
  -- the tape after erasing, as one list
  set W : List Bool := Pp ++ (List.replicate (j + 3) false ++ List.replicate m true) with hW
  have hW' : tapeL (Pp ++ false :: false :: Zs j ++ false :: List.replicate m true) = tapeL W := by
    congr 1; simp [hW, List.replicate_succ, zs_cons]
  -- walk back
  have hback : ∀ (qe qa qz : Q),
      (wrt C).δ qe false = (false, false, .inl qe) →
      (wrt C).δ qe true = (true, false, .inl qa) →
      (wrt C).δ qa true = (true, false, .inl qa) →
      (wrt C).δ qa false = (false, false, .inl qz) →
      (wrt C).δ qz true = (true, false, .inl qa) →
      ∃ k, Reach (wrt C) qe (tapeL W) ((Pp.length : ℤ) + 2 + j) k qa (tapeL W) ((q : ℤ) - 1) := by
    intro qe qa qz he0 he1 ha1 ha0 hz1
    have ra := reach_runL (A := wrt C) (q := qe) (b := false) he0 (j + 3) (tapeL W)
      ((Pp.length : ℤ) + 2 + j) (fun i hi => by
        have := tapeL_rep Pp (List.replicate m true) (j + 3) false (i := j + 2 - i) (by omega)
        convert this using 2; push_cast; omega)
    have hlast : tapeL W ((Pp.length : ℤ) - 1) = true := by
      have := tapeL_at (Zs q ++ true :: false :: true :: false :: E1 ++
        (E2 ++ List.replicate v true)) (List.replicate (j + 3) false ++ List.replicate m true) true
      rw [show W = Zs q ++ true :: false :: true :: false :: E1 ++ (E2 ++ List.replicate v true) ++
        true :: (List.replicate (j + 3) false ++ List.replicate m true) by
          simp [hW, hPp, List.replicate_succ']] at *
      convert this using 2; simp [hPp]; ring
    have rb := step_at (A := wrt C) hlast he1
    rw [upd_same hlast, moveHead_false] at rb
    obtain ⟨kc, rc⟩ := reach_walkL (A := wrt C) ha1 ha0 hz1 (Zs q)
      (true :: (List.replicate (j + 3) false ++ List.replicate m true)) v
      ([0, 0] ++ List.replicate (2 * j) 0 ++ S0)
    have hW2 : Zs q ++ (encL ([0, 0] ++ List.replicate (2 * j) 0 ++ S0) ++ (List.replicate v true ++
        true :: (List.replicate (j + 3) false ++ List.replicate m true))) = W := by
      simp [hW, hPp, encL_append, blk, E1, E2, List.replicate_succ']
    rw [hW2] at rc
    refine ⟨_, IPTM.Reach.cast_end ((ra.trans' rb rfl (by push_cast; ring)).trans' rc rfl ?_) ?_⟩
    · simp [hPp, encL_append, blk, E1, E2]; ring
    · simp
  -- chain the first part
  have c1 := r1.trans' r2 (by congr 1; simp) (by simp; ring)
  have c2 := c1.trans' r3 (by congr 1; simp) (by simp; ring)
  have c3 := c2.trans' r4 (by congr 1; simp) (by simp)
  have c4 := c3.trans' r5 (by congr 1; simp) (by simp)
  have c5 := c4.trans' r6 (by congr 1; simp) (by simp; ring)
  have c6 := c5.trans' r7 (by congr 1; rw [hLr]; simp) (by simp; ring)
  have c7 := c6.trans' r8 (by congr 1; simp [hPp]) (by simp [hPp]; ring)
  have c8 := c7.trans' r9 (by congr 1) (by simp; ring)
  have c9 := c8.trans' r10 (by congr 1; simp [hRt]) (by simp)
  rw [moveHead_true, hW'] at c9
  have e0 : tapeL (Zs (q + 4) ++ L) = tapeL (Zs q ++ [false, false, false] ++ false :: L) := by
    congr 1; simp [List.replicate_add]
  have hfin : tapeL W = tapeL (Zs q ++ Lr S0 v M (j + 1)) := by
    congr 1
    simp only [hW, hPp, Lr, encL_rep0, show M - (j + 1) = m by omega, E1, E2]
    simp [List.replicate_succ]
  rcases m with _ | m'
  · -- last round: the counter is empty
    have r11 := stepX (A := wrt C) (q := .D false 7) (Pp ++ List.replicate (j + 3) false) []
      (s := false) (w := false) (d := false) (q' := .D false 9) rfl
      (x := (Pp.length : ℤ) + 2 + j + 1) (by simp; ring)
    have hW0 : tapeL (Pp ++ List.replicate (j + 3) false ++ [false]) = tapeL W := by
      rw [tapeL_snoc_false]; simp [hW]
    rw [hW0, moveHead_false] at r11
    obtain ⟨kb, rb⟩ := hback (.D false 9) (.D false 10) (.D false 11) rfl rfl rfl rfl rfl
    have := (c9.trans' r11 rfl rfl).trans' rb rfl (by ring)
    rw [hfin] at this
    rw [if_neg (by omega), ← e0] at *
    exact ⟨_, this⟩
  · have r11 := stepX (A := wrt C) (q := .D false 7) (Pp ++ List.replicate (j + 3) false)
      (List.replicate m' true) (s := true) (w := true) (d := false) (q' := .D false 8) rfl
      (x := (Pp.length : ℤ) + 2 + j + 1) (by simp; ring)
    have hW1 : tapeL (Pp ++ List.replicate (j + 3) false ++ true :: List.replicate m' true) =
        tapeL W := by
      congr 1; simp [hW, List.replicate_succ]
    rw [hW1, moveHead_false] at r11
    obtain ⟨kb, rb⟩ := hback (.D false 8) (.D false 0) (.D false 1) rfl rfl rfl rfl rfl
    have := (c9.trans' r11 rfl rfl).trans' rb rfl (by ring)
    rw [hfin] at this
    rw [if_pos (by omega), ← e0] at *
    exact ⟨_, this⟩

/-! ## All rounds, the finish, and the whole writer -/

theorem loop_all (C : List Bool) (S0 : List ℕ) (v M : ℕ) (hM : 0 < M) :
    ∀ j ≤ M, ∃ k, Reach (wrt C) (.D false 0) (tapeL (Zs (10 + 4 * M) ++ Lr S0 v M 0))
      ((10 + 4 * M : ℕ) - 1 : ℤ) k (if j < M then .D false 0 else .D false 10)
      (tapeL (Zs (10 + 4 * (M - j)) ++ Lr S0 v M j)) ((10 + 4 * (M - j) : ℕ) - 1 : ℤ)
  | 0, _ => ⟨0, by simpa [hM] using Reach.refl (wrt C) (.D false 0) _ _⟩
  | j + 1, hj => by
    obtain ⟨k, r⟩ := loop_all C S0 v M hM j (by omega)
    rw [if_pos (by omega)] at r
    obtain ⟨k2, r2⟩ := loop_iter C S0 v M j (by omega) (10 + 4 * (M - (j + 1)))
    rw [show 10 + 4 * (M - (j + 1)) + 4 = 10 + 4 * (M - j) by omega] at r2
    refine ⟨_, r.trans' r2 rfl ?_⟩
    push_cast; omega

theorem zstep {E : Type} {A : Frag Q E} {q q' : Q} (X : List Bool) (i : ℕ) (hi : i < 10)
    (hδ : A.δ q false = (false, false, .inl q')) :
    Reach A q (tapeL (Zs 10 ++ X)) (i : ℤ) 1 q' (tapeL (Zs 10 ++ X)) ((i : ℤ) - 1) := by
  have h := tapeL_rep [] X 10 false hi
  simp only [List.nil_append, List.length_nil, Nat.cast_zero, zero_add] at h
  have r := step_at (A := A) h hδ
  rwa [upd_same h, moveHead_false] at r

theorem finish (C X : List Bool) :
    ∃ k, (wrt C).Runs (.D false 10) (tapeL (Zs 10 ++ X)) 9 k ()
      (tapeL (true :: true :: (Zs 8 ++ X))) 1 := by
  have r := (zstep (A := wrt C) (q := .D false 10) (q' := .D false 11) X 9 (by omega) rfl).trans'
    (zstep (A := wrt C) (q := .D false 11) (q' := .D false 12) X 8 (by omega) rfl) rfl (by norm_num)
  have r := r.trans' (zstep (A := wrt C) (q := .D false 12) (q' := .D false 13) X 7 (by omega) rfl)
    rfl (by norm_num)
  have r := r.trans' (zstep (A := wrt C) (q := .D false 13) (q' := .D false 14) X 6 (by omega) rfl)
    rfl (by norm_num)
  have r := r.trans' (zstep (A := wrt C) (q := .D false 14) (q' := .D false 15) X 5 (by omega) rfl)
    rfl (by norm_num)
  have r := r.trans' (zstep (A := wrt C) (q := .D false 15) (q' := .D false 16) X 4 (by omega) rfl)
    rfl (by norm_num)
  have r := r.trans' (zstep (A := wrt C) (q := .D false 16) (q' := .D false 17) X 3 (by omega) rfl)
    rfl (by norm_num)
  have r := r.trans' (zstep (A := wrt C) (q := .D false 17) (q' := .D false 18) X 2 (by omega) rfl)
    rfl (by norm_num)
  have r18 := stepX (A := wrt C) (q := .D false 18) [false] (Zs 8 ++ X) (s := false) (w := true)
    (d := false) (q' := .D false 19) rfl (x := 1) (by simp)
  have r := r.trans' r18 (by congr 1) (by norm_num)
  have h0 : tapeL (false :: true :: (Zs 8 ++ X)) 0 = false := by simp [tapeL]
  have r19 := runs_one (A := wrt C) (q := .D false 19) (t := tapeL (false :: true :: (Zs 8 ++ X)))
    (h := 0) (w := true) (d := true) (e := ()) (by rw [h0]; rfl)
  have hu : Function.update (tapeL (false :: true :: (Zs 8 ++ X))) 0 true =
      tapeL (true :: true :: (Zs 8 ++ X)) := by
    have := tapeL_update_mid [] (true :: (Zs 8 ++ X)) false true
    simpa using this
  rw [hu, moveHead_true, zero_add] at r19
  exact ⟨_, Reach.runs' r r19 (by congr 1) (by simp)⟩

theorem lr_len_pos (S0 : List ℕ) (v M : ℕ) : 0 < (Lr S0 v M 0).length := by
  simp [Lr]

/-- The whole writer, from the blank tape at head `0`. -/
theorem writer_runs (S0 : List ℕ) (v M : ℕ) (hM : 0 < M) :
    ∃ k, (wrt (Lr S0 v M 0)).Runs (.Wr 0) (fun _ => false) 0 k ()
      (shiftT (-(((Lr S0 v M 0).length + 10 + 4 * M : ℕ) - 1 : ℤ))
        (tapeL (true :: true :: (Zs 8 ++ Lr S0 v M M))))
      (1 + -(((Lr S0 v M 0).length + 10 + 4 * M : ℕ) - 1 : ℤ)) := by
  set C := Lr S0 v M 0
  set K := C.length + 10 + 4 * M
  have st := straight C (lr_len_pos S0 v M) K (by omega) C.length le_rfl
  rw [if_neg (lt_irrefl _), Nat.sub_self, List.drop_zero,
    show K - C.length = 10 + 4 * M by omega] at st
  obtain ⟨k1, la⟩ := loop_all C S0 v M hM M le_rfl
  rw [if_neg (lt_irrefl _), Nat.sub_self] at la
  obtain ⟨k2, fi⟩ := finish C (Lr S0 v M M)
  have r := Reach.runs' (st.trans' la rfl (by push_cast; omega)) fi (by simp) (by norm_num)
  have r' := IPTM.Runs.shift r (-((K : ℤ) - 1))
  rw [tapeL_zeros] at r'
  have hb : shiftT (-((K : ℤ) - 1)) (fun _ : ℤ => false) = fun _ => false := rfl
  rw [hb, show ((K : ℤ) - 1) + -((K : ℤ) - 1) = 0 by ring] at r'
  exact ⟨_, by simpa [add_comm] using r'⟩

/-! ## Finitely many states -/

def SW (len : ℕ) : Finset Q :=
  (Finset.range len).image Q.Wr ∪ (Finset.range 20).image (Q.D false)

theorem closed_SW (C : List Bool) : Closed (wrt C) (SW C.length) := by
  intro q hq b q' h
  simp only [SW, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hq
  rcases hq with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
  · simp only [wrt, δW, Sum.inl.injEq] at h
    subst h
    split_ifs with h1
    · simp [SW, h1]
    · simp [SW]
  · interval_cases k <;> cases b <;> simp [wrt, δW, loopδ] at h <;> subst h <;> simp [SW]

theorem card_SW (len : ℕ) : (SW len).card = len + 20 := by
  rw [SW, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b h => by
      cases h; rfl), Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
  · simp
  · rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    cases h

theorem wr0_SW (len : ℕ) (h : 0 < len) : Q.Wr 0 ∈ SW len := by
  simp [SW, h]

end IPW


end BBB
