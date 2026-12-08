import BBB.SubLay
import BBB.SubRound

/-!
# sub100: configurations of a round; writer, placement, normalisation, decrement

Designed by Claude (Anthropic) under Alon Yuval's direction.

`K m b`: the round start (state `Wv` on the `v` of `W = 01`, then `m` fuel pairs `01`).
`CS s k fu b`: a code start (state `PlRv` on the `v` of the first fuel pair): the layout
`pre s k` = `W | C | LB1 | P ++ [Z] (the last k unread) | S | committed`, then `fu` fuel pairs.
-/

namespace BBB
namespace Sub

def marks (L : List Bool) (k : ℕ) : List Pr :=
  (L.take (L.length - k)).map rP ++ (L.drop (L.length - k)).map uP

def pre (s : St) (k : ℕ) : List Pr :=
  (false, !s.flag) :: s.C.map uP ++ Sp :: marks (s.P ++ [false]) k ++ Sp :: s.com.map rP

def K (m : ℕ) (b : ℤ) : GCfg (Fin 84) := zc .Wv b [] (List.replicate (m + 1) fuelP) true

def CS (s : St) (k fu : ℕ) (b : ℤ) : GCfg (Fin 84) :=
  zc .PlRv b (pre s k).reverse (List.replicate fu fuelP) true

theorem pre_s0 : pre s0 0 = [fuelP, uP true, uP true, uP true, Sp, rP false, Sp] := rfl

/-! ## Writer -/

theorem writer (g : ℕ) (b : ℤ) : Rq (K (g + 6) b) (CS s0 0 g b) := by
  unfold K CS
  rw [pre_s0]
  simp only [show g + 6 + 1 = g + 7 by omega, List.replicate_succ]
  stp; stp; stp; stp; stp; stp; stp; stp; stp; stp; stp; stp; stp
  rcases g with _ | g
  · simp only [List.replicate_zero]
    rw [zc_blank]; stp; rw [zc_blank]
    exact Rq.fin (by simp) rfl
  · simp only [List.replicate_succ]
    stp
    exact Rq.fin (by simp) rfl

theorem writer0 (b : ℤ) : Rq (K 4 b) (CS s0 0 0 b) := by
  unfold K CS
  rw [pre_s0]
  simp only [List.replicate_succ, List.replicate_zero]
  stp; stp; stp; stp; stp; stp; stp; stp; stp
  rw [zc_blank]; stp; stp; rw [zc_blank]; stp; stp; rw [zc_blank]; stp; rw [zc_blank]
  exact Rq.fin (by simp) rfl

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

theorem place {s : St} {k fu : ℕ} {b : ℤ} (hk : k ≤ s.P.length) :
    Rq (CS s k (fu + 2) b)
      (zc .Df b (Sp :: (s.C.map uP).reverse ++ [(false, !s.flag)])
        ((s.P ++ [false]).map rP ++ Sp :: s.com.map rP ++ rP false :: Sp ::
          List.replicate fu fuelP) false) := by
  obtain ⟨T, t, U, hL, hm, -⟩ := marks_split (L := s.P ++ [false]) (k := k) (by simp; omega)
  unfold CS pre
  rw [hm]
  simp only [List.replicate_succ]
  stp; stp; stp
  refine Rq.of_l (l' := (rP false :: (s.com.map rP).reverse) ++ Sp ::
    ((U.map uP).reverse ++ rP t :: (T.map rP).reverse ++ Sp :: (s.C.map uP).reverse ++
      [(false, !s.flag)])) ?_ (by simp)
  refine kL (Xv := .N1v) (X := fun _ => .N1f) id (by decide) (fun _ => by decide) (by rfl)
    (by decide) (by fa) ?_
  stp
  refine Rq.of_l (l' := (U.map uP).reverse ++ rP t :: ((T.map rP).reverse ++ Sp ::
      (s.C.map uP).reverse ++ [(false, !s.flag)])) ?_ (by simp)
  refine kL (Xv := .N2v) (X := fun _ => .N2f) (fun x => (false, x.2)) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp
  refine Rq.of_l (l' := (T.map rP).reverse ++ Sp :: ((s.C.map uP).reverse ++
      [(false, !s.flag)])) ?_ (by simp)
  refine kL (Xv := .N3v) (X := fun _ => .N3f) id (by decide) (fun _ => by decide) (by rfl)
    (by decide) (by fa) ?_
  stp; stp; stp
  refine Rq.fin rfl ?_
  rw [hL]; simp

end Sub
end BBB
