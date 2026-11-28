import BBB.Explicit

/-!
# The literature convention for BBB

bbchallenge / the Coq proofs of BBB(2..4): a machine has a designated beep state; the
score of a quasihalting machine is `s + 1`, where `s` is the (0-based) index of the last
configuration in the beep state (the initial configuration has index 0). Our `BBB`
scores `s`. Hence `BBBlit n = BBB n + 1` for `n ≥ 1`, and every lower bound on `BBB`
transfers to `BBBlit`.

Sanity check against the known champions: the BBB(2) champion `1RB1LB_1LB1LA`
(beep state A) has last beep index 5 (score 6), and the BBB(3) champion
`1RB0LB_1LA0RC_1LC1LA` (beep state B) has last beep index 54 (score 55).
-/

namespace BBB

/-- Beeping Busy Beaver, literature convention (one-based score). -/
noncomputable def BBBlit (n : ℕ) : ℕ :=
  sSup ((fun B : BeepTM n => B.lastBeep + 1) '' {B | B.QuasiHalts})

theorem BBBlit_eq (n : ℕ) (hq : ∃ B : BeepTM n, B.QuasiHalts) : BBBlit n = BBB n + 1 := by
  have hfin : ∀ f : BeepTM n → ℕ, BddAbove (f '' {B | B.QuasiHalts}) := fun f =>
    ((Set.finite_range _).subset (Set.image_subset_range _ _)).bddAbove
  obtain ⟨B0, hB0⟩ := hq
  apply le_antisymm
  · apply csSup_le ⟨_, Set.mem_image_of_mem _ hB0⟩
    rintro _ ⟨B, hB, rfl⟩
    exact Nat.succ_le_succ (lastBeep_le_BBB hB)
  · -- BBB n is attained (finite set)
    have hne : (BeepTM.lastBeep '' {B : BeepTM n | B.QuasiHalts}).Nonempty :=
      ⟨_, Set.mem_image_of_mem _ hB0⟩
    obtain ⟨B, hB, he⟩ := Nat.sSup_mem hne (hfin _)
    unfold BBB; rw [← he]
    exact le_csSup (hfin _) ⟨B, hB, rfl⟩

theorem BBB_le_BBBlit (n : ℕ) : BBB n ≤ BBBlit n := by
  by_cases hq : ∃ B : BeepTM n, B.QuasiHalts
  · rw [BBBlit_eq n hq]; omega
  · have : {B : BeepTM n | B.QuasiHalts} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun B hB => hq ⟨B, hB⟩
    simp [BBB, this]

/-- The explicit result in the literature convention. -/
theorem BBBlit_gt_iterBB_explicit : ∀ N ≥ 2 * cIt, BB^[BB N] N < BBBlit N := fun N hN =>
  lt_of_lt_of_le (BBB_gt_iterBB_explicit N hN) (BBB_le_BBBlit N)

/-! ## Sanity check: last beep indices of the known champions -/

/-- Last index `< T` at which `M` is in state `q` (simulated). -/
def lastIn {n : ℕ} (M : TM n) (q : Fin n) (T : ℕ) : Option ℕ :=
  (List.range T).foldl (fun acc t => if (M.cfgAt t).state = some q then some t else acc) none

/-- BBB(2) champion `1RB1LB_1LB1LA`, beep state A. -/
def bbb2 : TM 2 := fun q s =>
  match q.val, s with
  | 0, false => (true, true, some 1)
  | 0, true  => (true, false, some 1)
  | _, false => (true, false, some 1)
  | _, true  => (true, false, some 0)

/-- BBB(3) champion `1RB0LB_1LA0RC_1LC1LA`, beep state B. -/
def bbb3 : TM 3 := fun q s =>
  match q.val, s with
  | 0, false => (true, true, some 1)
  | 0, true  => (false, false, some 1)
  | 1, false => (true, false, some 0)
  | 1, true  => (false, true, some 2)
  | _, false => (true, false, some 2)
  | _, true  => (true, false, some 0)

#eval lastIn bbb2 0 200
#eval lastIn bbb3 1 300

end BBB
