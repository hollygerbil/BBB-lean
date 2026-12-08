import BBB.IPWrite

/-!
# V2: the 25-state looping writer

Designed by Claude (Anthropic) under Alon Yuval's direction.
Left to right from the blank tape at cell 0: the marker `1`, two zeros and a unary counter `1^14`
(one state per cell, `Wr 0 … Wr 16`), then an 8-state loop (`D false 0 … 7` = A B C D E1 E2 T F):
A/B walk right over the counter and the file to the first double zero and write a block's `1`;
C/D walk left to the double zero left of the counter; E1/E2 erase the counter's leftmost `1`;
T loops while the counter is not exhausted, else F walks left to the marker and leaves, with the
head on cell 1. Result: marker, 17 zeros, 14 empty blocks `1 0`.
-/

namespace BBB
namespace V2W

open Function BL Frag IPTM

local notation:max "Zs" k:max => List.replicate k false

/-- The straight cells: marker, two zeros, the counter. -/
def CW : List Bool := [true, false, false] ++ List.replicate 14 true

def δV : Q → Bool → Bool × Bool × (Q ⊕ Unit)
  | .Wr i, _ => (CW.getD i false, true, .inl (if i + 1 < 17 then .Wr (i + 1) else .D false 0))
  | .D false 0, true => (true, true, .inl (.D false 0))
  | .D false 0, false => (false, true, .inl (.D false 1))
  | .D false 1, true => (true, true, .inl (.D false 0))
  | .D false 1, false => (true, false, .inl (.D false 2))
  | .D false 2, true => (true, false, .inl (.D false 2))
  | .D false 2, false => (false, false, .inl (.D false 3))
  | .D false 3, true => (true, false, .inl (.D false 2))
  | .D false 3, false => (false, true, .inl (.D false 4))
  | .D false 4, b => (b, true, .inl (.D false 5))
  | .D false 5, _ => (false, true, .inl (.D false 6))
  | .D false 6, true => (true, true, .inl (.D false 0))
  | .D false 6, false => (false, false, .inl (.D false 7))
  | .D false 7, false => (false, false, .inl (.D false 7))
  | .D false 7, true => (true, true, .inr ())
  | _, s => (s, false, .inr ())

def wrtV : Frag Q Unit := ⟨δV, .Wr 0⟩

/-! ## The straight part -/

theorem straight : ∀ i ≤ 17, Reach wrtV (.Wr 0) (tapeL []) 0 i
    (if i < 17 then .Wr i else .D false 0) (tapeL (CW.take i)) i
  | 0, _ => by simpa using Reach.refl wrtV (.Wr 0) (tapeL []) 0
  | i + 1, hi => by
    have ih := straight i (by omega)
    rw [if_pos (show i < 17 by omega)] at ih
    have hδ : wrtV.δ (.Wr i) false = (CW.getD i false, true,
        .inl (if i + 1 < 17 then .Wr (i + 1) else .D false 0)) := rfl
    have r1 := IPW.stepX (A := wrtV) (CW.take i) [] hδ (x := (i : ℤ))
      (by simp [CW]; omega)
    rw [tapeL_snoc_false] at r1
    have r := ih.trans r1
    have hT : CW.take i ++ [CW.getD i false] = CW.take (i + 1) := by
      rw [List.take_succ, List.getD_eq_getElem?_getD]
      have : i < CW.length := by simp [CW]; omega
      simp [List.getElem?_eq_getElem this]
    rw [hT] at r
    exact Reach.cast_end r (by simp)

/-! ## One round of the loop -/

/-- The tape after `i` rounds: marker, `2 + i` zeros, `14 - i` counter ones, a zero, `i` blocks. -/
def Li (i : ℕ) : List Bool :=
  [true, false, false] ++ (Zs i ++ (List.replicate (14 - i) true ++ false :: encL (List.replicate i 0)))

theorem encL_rep0_len (i : ℕ) : (encL (List.replicate i 0)).length = 2 * i := by
  induction i with
  | zero => simp
  | succ i ih => rw [List.replicate_succ, encL_cons, List.length_append, ih]; simp [blk]; ring

theorem encL_rep0_snoc (i : ℕ) :
    encL (List.replicate (i + 1) 0) = encL (List.replicate i 0) ++ [true, false] := by
  rw [List.replicate_succ', encL_append]; simp [blk]

theorem Li_length (i : ℕ) (hi : i ≤ 14) : (Li i).length = 18 + 2 * i := by
  simp [Li, encL_rep0_len]; omega

theorem iter (i : ℕ) (hi : i < 14) : ∃ k, Reach wrtV (.D false 0) (tapeL (Li i)) 17 k
    (if i + 1 < 14 then .D false 0 else .D false 7) (tapeL (Li (i + 1)))
    (if i + 1 < 14 then 17 else 16) := by
  -- (1) scan right over the counter and the blocks
  set X : List Bool := [true, false, false] ++ (Zs i ++ List.replicate (14 - i) true) with hXd
  have hX : X.length = 17 := by simp [X]; omega
  have hLi : Li i = X ++ (List.replicate 0 true ++ false :: (encL (List.replicate i 0) ++ [])) := by
    simp [Li, X]
  obtain ⟨k1, r1⟩ := reach_scan (A := wrtV) (f := .D false 0) (f0 := .D false 1) rfl rfl rfl
    (List.replicate i 0) 0 X []
  rw [← hLi, hX, encL_rep0_len] at r1
  -- (2) write the new block's `1`
  have r2 := IPW.stepX (A := wrtV) (q := .D false 1) (Li i) [] (s := false) (w := true) (d := false)
    (q' := .D false 2) rfl (x := ((17 : ℕ) : ℤ) + (0 : ℕ) + 1 + ((2 * i : ℕ) : ℤ))
    (by rw [Li_length i (by omega)]; push_cast; ring)
  rw [tapeL_snoc_false] at r2
  -- (3) walk left over the blocks and the counter
  set Z : List Bool := true :: Zs (i + 2) with hZ
  set B' : List ℕ := (13 - i) :: List.replicate i 0 with hB'
  obtain ⟨k3, r3⟩ := reach_walkL (A := wrtV) (a := .D false 2) (az := .D false 3) rfl rfl rfl Z [true]
    0 B'
  have hT1 : Z ++ (encL B' ++ (List.replicate 0 true ++ [true])) = Li i ++ [true] := by
    simp only [hZ, hB', Li, encL_cons, blk, show 13 - i + 1 = 14 - i by omega]
    simp [List.replicate_succ, List.append_assoc]
  rw [hT1] at r3
  have hBl : (encL B').length = 15 + i := by
    simp [hB', encL_cons, blk, encL_rep0_len]; omega
  have hZl : Z.length = i + 3 := by simp [hZ]
  -- (4)-(6) C, D, E1 on the zeros left of the counter
  set T1 := tapeL (Li i ++ [true]) with hT1d
  have hzero : ∀ j < i + 2, T1 (1 + j) = false := by
    intro j hj
    have := tapeL_rep [true] (List.replicate (14 - i) true ++ false :: encL (List.replicate i 0) ++
      [true]) (i + 2) false hj
    rw [hT1d]
    convert this using 2
    simp [Li, List.replicate_succ, List.append_assoc]
  have r4 := step_at (A := wrtV) (q := .D false 2) (q' := .D false 3) (w := false) (d := false)
    (hzero (i + 1) (by omega)) rfl
  rw [upd_same (hzero (i + 1) (by omega)), moveHead_false] at r4
  have h5 : T1 (1 + (i + 1 : ℕ) - 1) = false := by
    have e5 : (1 : ℤ) + (i + 1 : ℕ) - 1 = 1 + (i : ℕ) := by omega
    rw [e5]; exact hzero i (by omega)
  have r5 := step_at (A := wrtV) (q := .D false 3) (q' := .D false 4) (w := false) (d := true) h5 rfl
  rw [upd_same h5, moveHead_true] at r5
  have h6 : T1 (1 + (i + 1 : ℕ) - 1 + 1) = false := by
    have e6 : (1 : ℤ) + (i + 1 : ℕ) - 1 + 1 = 1 + (i + 1 : ℕ) := by omega
    rw [e6]; exact hzero (i + 1) (by omega)
  have r6 := step_at (A := wrtV) (q := .D false 4) (q' := .D false 5) (w := false) (d := true) h6 rfl
  rw [upd_same h6, moveHead_true] at r6
  -- (7) E2 erases the leftmost counter cell
  set W : List Bool := List.replicate (13 - i) true ++ false :: encL (List.replicate i 0) ++ [true]
    with hW
  have hT1' : Li i ++ [true] = Z ++ true :: W := by
    simp only [hZ, hW, Li, show 14 - i = 13 - i + 1 by omega, List.replicate_succ]
    simp [List.replicate_succ, List.append_assoc]
  have r7 := IPW.stepX (A := wrtV) (q := .D false 5) Z W (s := true) (w := false) (d := true)
    (q' := .D false 6) rfl (x := 1 + (i + 1 : ℕ) - 1 + 1 + 1) (by simp [hZ]; ring)
  rw [← hT1'] at r7
  have c1 := r1.trans' r2 rfl rfl
  have c2 := c1.trans' r3 rfl (by rw [moveHead_false, hBl, hZl]; push_cast; ring)
  have c3 := c2.trans' r4 rfl (by simp [hZ]; ring)
  have c4 := c3.trans' r5 rfl rfl
  have c5 := c4.trans' r6 rfl rfl
  have c6 := c5.trans' r7 rfl rfl
  rw [moveHead_true] at c6
  -- (8) T: continue or stop
  by_cases hlast : i + 1 < 14
  · obtain ⟨m, hm⟩ : ∃ m, 13 - i = m + 1 := ⟨12 - i, by omega⟩
    have hW2 : Z ++ false :: W = (true :: Zs (i + 3)) ++ true ::
        (List.replicate m true ++ false :: encL (List.replicate i 0) ++ [true]) := by
      simp [hZ, hW, hm, List.replicate_succ, List.append_assoc, IPW.zs_cons]
    rw [hW2] at c6
    have r8 := IPW.stepX (A := wrtV) (q := .D false 6) (true :: Zs (i + 3))
      (List.replicate m true ++ false :: encL (List.replicate i 0) ++ [true]) (s := true) (w := true)
      (d := true) (q' := .D false 0) rfl (x := 1 + (i + 1 : ℕ) - 1 + 1 + 1 + 1) (by simp; ring)
    rw [moveHead_true] at r8
    set T3 := tapeL ((true :: Zs (i + 3)) ++ true :: (List.replicate m true ++ false ::
      encL (List.replicate i 0) ++ [true])) with hT3
    have r9 := reach_runR (A := wrtV) (q := .D false 0) (b := true) rfl m T3
      (1 + (i + 1 : ℕ) - 1 + 1 + 1 + 1 + 1) (fun j hj => by
        have := tapeL_rep ((true :: Zs (i + 3)) ++ [true]) (false :: encL (List.replicate i 0) ++
          [true]) m true hj
        rw [hT3]
        convert this using 2
        · simp [List.append_assoc]
        · simp; ring)
    have c7 := c6.trans' r8 rfl rfl
    have c8 := c7.trans' r9 rfl rfl
    rw [if_pos hlast, if_pos hlast]
    refine ⟨_, IPTM.Reach.cast (IPTM.Reach.cast_end c8 (by push_cast; omega)) ?_ rfl⟩
    · rw [hT3]
      have e : Li (i + 1) = ((true :: Zs (i + 3)) ++ true :: (List.replicate m true ++ false ::
          encL (List.replicate i 0) ++ [true])) ++ [false] := by
        simp only [Li, encL_rep0_snoc, show 14 - (i + 1) = m + 1 by omega]
        simp [List.replicate_succ, List.append_assoc]
      rw [e, tapeL_snoc_false]
  · obtain rfl : i = 13 := by omega
    have hW2 : Z ++ false :: W = (true :: Zs 16) ++ false :: (encL (List.replicate 13 0) ++ [true]) := by
      simp [hZ, hW, List.replicate_succ, List.append_assoc]
    rw [hW2] at c6
    have r8 := IPW.stepX (A := wrtV) (q := .D false 6) (true :: Zs 16)
      (encL (List.replicate 13 0) ++ [true]) (s := false) (w := false) (d := false)
      (q' := .D false 7) rfl (x := 1 + (13 + 1 : ℕ) - 1 + 1 + 1 + 1) (by norm_num)
    have c7 := c6.trans' r8 rfl rfl
    rw [if_neg hlast, if_neg hlast]
    refine ⟨_, IPTM.Reach.cast (IPTM.Reach.cast_end c7 (by simp)) ?_ rfl⟩
    have e : Li 14 = ((true :: Zs 16) ++ false :: (encL (List.replicate 13 0) ++ [true])) ++
        [false] := by
      simp only [Li, encL_rep0_snoc]
      simp [List.replicate_succ, List.append_assoc]
    rw [e, tapeL_snoc_false]

/-! ## All rounds, the finish, the whole writer -/

theorem loop_all : ∀ j ≤ 14, ∃ k, Reach wrtV (.D false 0) (tapeL (Li 0)) 17 k
    (if j < 14 then .D false 0 else .D false 7) (tapeL (Li j)) (if j < 14 then 17 else 16)
  | 0, _ => ⟨0, by simpa using Reach.refl wrtV (.D false 0) (tapeL (Li 0)) 17⟩
  | j + 1, hj => by
    obtain ⟨k, r⟩ := loop_all j (by omega)
    rw [if_pos (by omega), if_pos (by omega)] at r
    obtain ⟨k2, r2⟩ := iter j (by omega)
    exact ⟨_, r.trans r2⟩

theorem Li14 : Li 14 = true :: (Zs 17 ++ encL (List.replicate 14 0)) := by decide

theorem finishW : ∃ k, wrtV.Runs (.D false 7) (tapeL (Li 14)) 16 k () (tapeL (Li 14)) 1 := by
  have hz : ∀ j : ℕ, j < 16 → tapeL (Li 14) (16 - (j : ℤ)) = false := by
    intro j hj
    have := tapeL_rep [true] (encL (List.replicate 14 0)) 17 false (i := 15 - j) (by omega)
    rw [Li14]
    convert this using 2
    · rfl
    · rw [List.length_singleton, Nat.cast_sub (by omega : j ≤ 15)]; push_cast; ring
  have r := reach_runL (A := wrtV) (q := .D false 7) (b := false) rfl 16 (tapeL (Li 14)) 16
    (fun j hj => hz j hj)
  have h0 : tapeL (Li 14) 0 = true := by rw [Li14]; rfl
  have r2 := runs_one (A := wrtV) (q := .D false 7) (t := tapeL (Li 14)) (h := 0) (w := true)
    (d := true) (e := ()) (by rw [h0]; rfl)
  rw [upd_same h0, moveHead_true, zero_add] at r2
  exact ⟨_, Reach.runs' r r2 rfl (by norm_num)⟩

/-- **The whole writer**, from the blank tape at head `0`. -/
theorem writer_runs : ∃ k, wrtV.Runs (.Wr 0) (fun _ => false) 0 k () (tapeL (Li 14)) 1 := by
  have st := straight 17 le_rfl
  rw [if_neg (lt_irrefl _)] at st
  have hC : tapeL (CW.take 17) = tapeL (Li 0) := by
    rw [show CW.take 17 = CW by decide, show Li 0 = CW ++ [false] by decide, tapeL_snoc_false]
  rw [hC] at st
  obtain ⟨k1, la⟩ := loop_all 14 le_rfl
  rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)] at la
  obtain ⟨k2, fi⟩ := finishW
  have r := Reach.runs' (st.trans' la rfl (by norm_num)) fi rfl (by norm_num)
  have h0 : tapeL [] = fun _ => false := IPW.tapeL_zeros 0
  rw [h0] at r
  exact ⟨_, r⟩

/-! ## Finitely many states -/

def SV : Finset Q := (Finset.range 17).image Q.Wr ∪ (Finset.range 8).image (Q.D false)

theorem closed_SV : Closed wrtV SV := by
  intro q hq b q' h
  simp only [SV, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hq
  rcases hq with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
  · simp only [wrtV, δV, Sum.inl.injEq] at h
    subst h
    split_ifs with h1
    · simp [SV, h1]
    · simp [SV]
  · interval_cases k <;> cases b <;> simp [wrtV, δV] at h <;> subst h <;> simp [SV]

theorem card_SV : SV.card = 25 := by decide

theorem wr0_SV : Q.Wr 0 ∈ SV := by decide

/-- The writer, restricted to its 25 states. -/
def Wtr : Frag {q // q ∈ SV} Unit := restrict wrtV SV closed_SV (.Wr 0) wr0_SV

end V2W
end BBB
