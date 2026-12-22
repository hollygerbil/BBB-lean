import BBB.SubLay
import BBB.SubRound

/-!
# sub100: configurations of a round; writer, placement, normalisation, decrement

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 55-state construction by Codex (OpenAI).

`K (m+1) b`: the round start (state `Ff4` on the second cell of `00`, then `11`
and `m` fuel pairs `01`).
`CS s k fu b`: a code start (state `PlRv` on the `v` of the first fuel pair): the layout
`pre s k` = `W | C | LB1 | P ++ [Z] (the last k unread) | S | committed`, then `fu` fuel pairs.
-/

namespace BBB
namespace Sub

def marks (L : List Bool) (k : ℕ) : List Pr :=
  (L.take (L.length - k)).map rP ++ (L.drop (L.length - k)).map uP

def pre (s : St) (k : ℕ) : List Pr :=
  (false, s.flag) :: s.C.map uP ++ Sp :: marks (s.P ++ [false]) k ++ Sp :: s.com.map rP

def K (m : ℕ) (b : ℤ) : GCfg (Fin 55) :=
  zc .Ff4 b [] (blank :: Sp :: List.replicate (m - 1) fuelP) true

def CS (s : St) (k fu : ℕ) (b : ℤ) : GCfg (Fin 55) :=
  zc .PlRv b (pre s k).reverse (List.replicate fu fuelP) true

theorem pre_s0 : pre s0 0 =
    [blank, Sp, Sp, Sp, Sp, Sp, Sp, rP true, rP true, rP true, rP true, rP false, Sp] := rfl

/-! ## Writer -/

/-- The writer uses a marker, nine fuel pairs and two blank pairs on the left.
It initializes five unary counter pairs and a program counter of fifteen. -/
theorem writer (g : ℕ) (b : ℤ) : Rq (K (g + 10) b) (CS s0 0 g (b - 4)) := by
  unfold K CS
  rw [pre_s0, zc_rebase, zc_rebase2, show b - 4 = b - 2 - 2 by omega]
  rw [show g + 10 - 1 = 9 + g by omega, List.replicate_add]
  simp only [List.cons_append, List.replicate_succ, List.replicate_zero, List.nil_append]
  iterate 187 stp
  cases g <;> simp only [List.replicate_zero, List.replicate_succ, zc_blank] <;> stp
  all_goals exact Rq.fin (by simp [blank]) rfl

/-! ## Placement and normalisation -/

theorem marks_split {L : List Bool} {k : ℕ} (hk : k < L.length) :
    ∃ T t U, L = T ++ t :: U ∧ marks L k = T.map rP ++ rP t :: U.map uP ∧ U.length = k := by
  obtain ⟨T, t, hT⟩ : ∃ T t, L.take (L.length - k) = T ++ [t] := by
    rcases List.eq_nil_or_concat (L.take (L.length - k)) with h | ⟨T, t, h⟩
    · rcases List.take_eq_nil_iff.1 h with h | h
      · omega
      · subst h; simp at hk
    · exact ⟨T, t, by simpa using h⟩
  refine ⟨T, t, L.drop (L.length - k), ?_, ?_, by simp; omega⟩
  · conv_lhs => rw [← List.take_append_drop (L.length - k) L, hT]
    simp
  · unfold marks; rw [hT]; simp

/-- Write the seed flag without checking its value. On a short tape the
value stays zero and the next delete empties the queue. -/
theorem placeCore {s : St} {k : ℕ} {b : ℤ} (hk : k ≤ s.P.length) (x : Bool) (r : List Pr) :
    Rq (zc .PlRv b (pre s k).reverse (fuelP :: rP x :: r) true)
      (zc .Df b (Sp :: (s.C.map uP).reverse ++ [(false, s.flag)])
        ((s.P ++ [false]).map rP ++ Sp :: (normCom s).map rP ++ rP false :: uP x :: r) false) := by
  obtain ⟨T, t, U, hL, hm, -⟩ := marks_split (L := s.P ++ [false]) (k := k) (by simp; omega)
  unfold pre
  rw [hm]
  stp; stp; stp
  refine Rq.of_l (l' := (s.com.map rP).reverse ++ Sp ::
    ((U.map uP).reverse ++ rP t :: (T.map rP).reverse ++ Sp :: (s.C.map uP).reverse ++
      [(false, s.flag)])) ?_ (by simp)
  -- The leftward scan replaces every older record pair with 01.
  refine kL (Xv := .N1v) (X := fun _ => .N1f) (fun _ => rP true) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp
  refine Rq.of_l (l' := (U.map uP).reverse ++ rP t :: ((T.map rP).reverse ++ Sp ::
      (s.C.map uP).reverse ++ [(false, s.flag)])) ?_ (by simp)
  refine kL (Xv := .N2v) (X := fun _ => .N2f) (fun x => (false, x.2)) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp
  refine Rq.of_l (l' := (T.map rP).reverse ++ Sp :: ((s.C.map uP).reverse ++
      [(false, s.flag)])) ?_ (by simp)
  refine kL (Xv := .N3v) (X := fun x => if x.2 then .N3f else .N3v) id (by decide)
    (fun x => by split <;> decide) (by rfl)
    (by decide) (by fa) ?_
  -- Clear both cells of the boundary and restore them through the decrement states.
  stp; stp; stp; stp; stp
  refine Rq.fin rfl ?_
  rw [hL]; simp [normCom, Function.comp_def, List.map_const']

theorem place {s : St} {k fu : ℕ} {b : ℤ} (hk : k ≤ s.P.length) :
    Rq (CS s k (fu + 2) b)
      (zc .Df b (Sp :: (s.C.map uP).reverse ++ [(false, s.flag)])
        ((s.P ++ [false]).map rP ++ Sp :: (normCom s).map rP ++ rP false :: Sp ::
          List.replicate fu fuelP) false) := by
  unfold CS
  rw [List.replicate_succ, List.replicate_succ]
  exact placeCore hk true _

end Sub
end BBB
