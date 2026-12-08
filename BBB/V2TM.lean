import BBB.V2Embed3
import BBB.TM

/-!
# V2, embedding layer 3: a k-state TM as a 2-tag' system (construction, one TM step)

Designed by Claude (Anthropic) under Alon Yuval's direction.
See notes/proof-plan-v2.md §5 (layer 3) and tools/native/embed.py (`tm_to_tag`).
Family `q : Fin (k+1)`: `0` = halted, `q ≥ 1` = TM state `q - 1`.
Configuration word: units `[H H] [a a]^L [M M] [b b]^R` of family `(q, h)`.
-/

namespace BBB
namespace V2

inductive Kind | H | a | M | b
  deriving DecidableEq

inductive Sym (k : ℕ) where
  | z
  | conf (q : Fin (k + 1)) (h : Bool) (x : Kind)
  | r1 (q : Fin (k + 1)) (h : Bool) (x : Kind)
  | r2 (q : Fin (k + 1)) (h : Bool) (x : Kind) (pr : Bool)
  deriving DecidableEq

section construction
variable {k : ℕ} (M : TM k)

/-- The TM action of family `q ≥ 1` on head bit `h`: (write, move right, next family). -/
def act (q : Fin (k + 1)) (h : Bool) : Bool × Bool × Fin (k + 1) :=
  if hq : 0 < q.val then
    let a := M ⟨q.val - 1, by omega⟩ h
    (a.1, a.2.1, match a.2.2 with
      | none => 0
      | some s => ⟨s.val + 1, by omega⟩)
  else (false, true, 0)

/-- Productions. -/
def prod : Sym k → List (Sym k)
  | .z => []
  | .conf q h x =>
    if q.val = 0 then [] else
    let w := (act M q h).1
    if (act M q h).2.1 then
      match x with
      | .H => [.r1 q h .H, .r1 q h .H] ++ if w then [.r1 q h .a, .r1 q h .a] else []
      | .a => [.r1 q h .a, .r1 q h .a, .r1 q h .a, .r1 q h .a]
      | .M => [.r1 q h .M]
      | .b => [.r1 q h .b]
    else
      match x with
      | .H => [.r1 q h .H]
      | .a => [.r1 q h .a]
      | .M => [.r1 q h .M, .r1 q h .M] ++ if w then [.r1 q h .b, .r1 q h .b] else []
      | .b => [.r1 q h .b, .r1 q h .b, .r1 q h .b, .r1 q h .b]
  | .r1 q h x => [.r2 q h x false, .r2 q h x true]
  | .r2 q h x false => [.conf (act M q h).2.2 true x, .conf (act M q h).2.2 true x]
  | .r2 q h x true =>
    (if x = .H then [.z] else []) ++ [.conf (act M q h).2.2 false x, .conf (act M q h).2.2 false x]

/-- The configuration word. -/
def Wc (q : Fin (k + 1)) (h : Bool) (L R : ℕ) : List (Sym k) :=
  flatP ([(.conf q h .H, .conf q h .H)] ++ List.replicate L (.conf q h .a, .conf q h .a) ++
    [(.conf q h .M, .conf q h .M)] ++ List.replicate R (.conf q h .b, .conf q h .b))

end construction

theorem flatP_append {α : Type} (xs ys : List (α × α)) : flatP (xs ++ ys) = flatP xs ++ flatP ys := by
  simp [flatP]

theorem flatP_replicate {α : Type} (n : ℕ) (u v : α) :
    flatP (List.replicate n (u, v)) = (List.replicate n [u, v]).flatten := by
  simp [flatP, List.flatMap_replicate]

theorem flatten_rep {α : Type} (n : ℕ) (l : List α) (u : α) (hl : l = List.replicate l.length u) :
    (List.replicate n l).flatten = List.replicate (n * l.length) u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, add_comm, List.replicate_add]
    congr 1

theorem flatP_dup {α : Type} (n : ℕ) (u : α) : flatP (List.replicate n (u, u)) = List.replicate (2 * n) u := by
  rw [flatP_replicate, flatten_rep n [u, u] u rfl]; simp [mul_comm]

/-- Round-2 output (before the parity decides the offset). -/
def O2R {k : ℕ} (M : TM k) (q : Fin (k + 1)) (h : Bool) (n j : ℕ) : List (Sym k) :=
  flatP ([(.r2 q h .H false, .r2 q h .H true)] ++ List.replicate n (.r2 q h .a false, .r2 q h .a true)
    ++ [(.r2 q h .M false, .r2 q h .M true)] ++ List.replicate j (.r2 q h .b false, .r2 q h .b true))

theorem O2R_split {k : ℕ} (M : TM k) (q : Fin (k + 1)) (h : Bool) (n j : ℕ) :
    O2R M q h n j = flatP ((.r2 q h .H false, .r2 q h .H true) ::
      List.replicate n (.r2 q h .a false, .r2 q h .a true)) ++
      ([.r2 q h .M false, .r2 q h .M true] ++
        (List.replicate j [Sym.r2 q h .b false, .r2 q h .b true]).flatten) := by
  simp [O2R, flatP, List.flatMap_append, List.flatMap_replicate]

section round3
variable {k : ℕ} (M : TM k) (q : Fin (k + 1)) (h : Bool)

/-- Round 3, offset 0 (new head bit 1): the unprimed symbols are read. -/
theorem round3_odd (n j : ℕ) :
    TrunF (prod M) (O2R M q h n j) (1 + n + 1 + j) = some (Wc (act M q h).2.2 true n j) := by
  unfold O2R
  have := TrunF_pairs (prod M) ([(.r2 q h .H false, .r2 q h .H true)] ++
    List.replicate n (.r2 q h .a false, .r2 q h .a true) ++ [(.r2 q h .M false, .r2 q h .M true)] ++
    List.replicate j (.r2 q h .b false, .r2 q h .b true)) []
  simp only [List.append_nil, List.length_append, List.length_singleton, List.length_replicate]
    at this
  rw [this]
  simp [Wc, flatP, prod, List.map_replicate, List.flatMap_replicate, List.flatMap_append]

/-- Round 3, offset 1 (new head bit 0): the primed symbols are read; the dummy `z` is deleted. -/
theorem round3_even (n j : ℕ) :
    TrunF (prod M) (O2R M q h n j).tail (1 + n + 1 + j) = some (Wc (act M q h).2.2 false n j) := by
  unfold O2R
  have := TrunF_shift (prod M) ([(.r2 q h .H false, .r2 q h .H true)] ++
    List.replicate n (.r2 q h .a false, .r2 q h .a true) ++ [(.r2 q h .M false, .r2 q h .M true)] ++
    List.replicate j (.r2 q h .b false, .r2 q h .b true)) [] (by simp)
  simp only [List.append_nil, List.length_append, List.length_singleton, List.length_replicate,
    List.nil_append] at this
  rw [this]
  simp [Wc, flatP, prod, List.map_replicate, List.flatMap_replicate, List.flatMap_append]

end round3

section right
variable {k : ℕ} (M : TM k) {q : Fin (k + 1)} (hq : q.val ≠ 0) {h : Bool}
  (hr : (act M q h).2.1 = true)
include hq hr

theorem round1_R (L R : ℕ) :
    TrunF (prod M) (Wc q h L R) (1 + L + 1 + R) = some
      ([.r1 q h .H, .r1 q h .H] ++ (if (act M q h).1 then [.r1 q h .a, .r1 q h .a] else []) ++
        List.replicate (4 * L) (.r1 q h .a) ++ [.r1 q h .M] ++ List.replicate R (.r1 q h .b)) := by
  unfold Wc
  have := TrunF_pairs (prod M) ([(.conf q h .H, .conf q h .H)] ++
    List.replicate L (.conf q h .a, .conf q h .a) ++ [(.conf q h .M, .conf q h .M)] ++
    List.replicate R (.conf q h .b, .conf q h .b)) []
  simp only [List.append_nil, List.length_append, List.length_singleton, List.length_replicate]
    at this
  rw [this]
  simp only [List.nil_append, List.map_append, List.map_cons, List.map_nil, List.map_replicate,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, prod, hq, ite_false,
    hr, ite_true]
  rw [flatten_rep L _ (.r1 q h .a) rfl, flatten_rep R _ (.r1 q h .b) rfl]
  simp [mul_comm, List.append_assoc]

/-- The round-1 word of a right move, regrouped. -/
theorem W2R_eq (L R : ℕ) :
    ([.r1 q h .H, .r1 q h .H] ++ (if (act M q h).1 then [.r1 q h .a, .r1 q h .a] else []) ++
        List.replicate (4 * L) (.r1 q h .a) ++ [.r1 q h .M] ++ List.replicate R (.r1 q h .b) :
        List (Sym k)) =
      flatP ((.r1 q h .H, .r1 q h .H) :: List.replicate (2 * L + bnat (act M q h).1)
        (.r1 q h .a, .r1 q h .a)) ++ (.r1 q h .M :: List.replicate R (.r1 q h .b)) := by
  rw [show ((Sym.r1 q h .H, Sym.r1 q h .H) :: List.replicate (2 * L + bnat (act M q h).1)
      (Sym.r1 q h .a, Sym.r1 q h .a)) = [(Sym.r1 q h .H, Sym.r1 q h .H)] ++
      List.replicate (2 * L + bnat (act M q h).1) (Sym.r1 q h .a, Sym.r1 q h .a) from rfl,
    flatP_append, flatP_dup]
  cases hw : (act M q h).1
  · simp [flatP, bnat, show 2 * (2 * L) = 4 * L by ring]
  · rw [show 2 * (2 * L + bnat true) = 2 + 4 * L by simp [bnat]; ring, List.replicate_add]
    simp [flatP]

theorem round2A_R (L R : ℕ) :
    TrunF (prod M) (flatP ((.r1 q h .H, .r1 q h .H) :: List.replicate (2 * L + bnat (act M q h).1)
        (.r1 q h .a, .r1 q h .a)) ++ (.r1 q h .M :: List.replicate R (.r1 q h .b)))
      (1 + (2 * L + bnat (act M q h).1)) =
      some (.r1 q h .M :: List.replicate R (.r1 q h .b) ++
        flatP ((.r2 q h .H false, .r2 q h .H true) ::
          List.replicate (2 * L + bnat (act M q h).1) (.r2 q h .a false, .r2 q h .a true))) := by
  have := TrunF_pairs (prod M) ((.r1 q h .H, .r1 q h .H) :: List.replicate (2 * L +
    bnat (act M q h).1) (.r1 q h .a, .r1 q h .a)) (.r1 q h .M :: List.replicate R (.r1 q h .b))
  simp only [List.length_cons, List.length_replicate] at this
  rw [show 1 + (2 * L + bnat (act M q h).1) = 2 * L + bnat (act M q h).1 + 1 by ring, this]
  simp [flatP, prod, List.map_replicate, List.flatMap_replicate]

/-- Round 2, rest, `R` odd: aligned. -/
theorem round2B_odd (n j : ℕ) :
    TrunF (prod M) (.r1 q h .M :: List.replicate (2 * j + 1) (.r1 q h .b) ++
        flatP ((.r2 q h .H false, .r2 q h .H true) ::
          List.replicate n (.r2 q h .a false, .r2 q h .a true))) (j + 1) =
      some (O2R M q h n j) := by
  have hw : (Sym.r1 q h .M :: List.replicate (2 * j + 1) (Sym.r1 q h .b)) =
      flatP ((.r1 q h .M, .r1 q h .b) :: List.replicate j (.r1 q h .b, .r1 q h .b)) := by
    rw [show ((Sym.r1 q h .M, Sym.r1 q h .b) :: List.replicate j (Sym.r1 q h .b, Sym.r1 q h .b)) =
      [(Sym.r1 q h .M, Sym.r1 q h .b)] ++ List.replicate j (Sym.r1 q h .b, Sym.r1 q h .b) from rfl,
      flatP_append, flatP_dup, List.replicate_succ]
    simp [flatP]
  rw [hw]
  have := TrunF_pairs (prod M) ((.r1 q h .M, .r1 q h .b) ::
    List.replicate j (.r1 q h .b, .r1 q h .b)) (flatP ((.r2 q h .H false, .r2 q h .H true) ::
      List.replicate n (.r2 q h .a false, .r2 q h .a true)))
  simp only [List.length_cons, List.length_replicate] at this
  rw [this, O2R_split]
  simp [prod, List.map_replicate]

/-- Round 2, rest, `R` even: one single symbol is left, its read deletes the first output symbol. -/
theorem round2B_even (n j : ℕ) :
    TrunF (prod M) (.r1 q h .M :: List.replicate (2 * j) (.r1 q h .b) ++
        flatP ((.r2 q h .H false, .r2 q h .H true) ::
          List.replicate n (.r2 q h .a false, .r2 q h .a true))) (j + 1) =
      some (O2R M q h n j).tail := by
  have hw : (Sym.r1 q h .M :: List.replicate (2 * j) (Sym.r1 q h .b)) =
      Sym.r1 q h .M :: flatP ((List.replicate j (Sym.r1 q h .b)).map (fun u => (u, u))) := by
    rw [List.map_replicate, flatP_dup]
  rw [hw, List.cons_append]
  have := TrunF_single_units (prod M) (.r1 q h .M) (List.replicate j (.r1 q h .b))
    (flatP ((.r2 q h .H false, .r2 q h .H true) ::
      List.replicate n (.r2 q h .a false, .r2 q h .a true)))
  simp only [List.length_replicate, List.cons_append] at this
  rw [this, O2R_split]
  simp [prod, List.map_replicate, List.append_assoc]

/-- **A right move.** -/
theorem step_R (L R : ℕ) : ∃ N, 1 ≤ N ∧ TrunF (prod M) (Wc q h L R) N =
    some (Wc (act M q h).2.2 (decide (R % 2 = 1)) (2 * L + bnat (act M q h).1) (R / 2)) := by
  set n := 2 * L + bnat (act M q h).1 with hn
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' R
  · -- R = 2j: new head bit 0
    refine ⟨(1 + L + 1 + R) + (1 + n) + (j + 1) + (1 + n + 1 + j), by omega, ?_⟩
    rw [TrunF_add, TrunF_add, TrunF_add, round1_R M hq hr, Option.bind_some, W2R_eq M hq hr,
      round2A_R M hq hr, Option.bind_some, hj, round2B_even M hq hr, Option.bind_some,
      round3_even]
    rw [show 2 * j / 2 = j by omega, show decide (2 * j % 2 = 1) = false by simp]
  · -- R = 2j+1: new head bit 1
    refine ⟨(1 + L + 1 + R) + (1 + n) + (j + 1) + (1 + n + 1 + j), by omega, ?_⟩
    rw [TrunF_add, TrunF_add, TrunF_add, round1_R M hq hr, Option.bind_some, W2R_eq M hq hr,
      round2A_R M hq hr, Option.bind_some, hj, round2B_odd M hq hr, Option.bind_some,
      round3_odd]
    rw [show (2 * j + 1) / 2 = j by omega, show decide ((2 * j + 1) % 2 = 1) = true by simp]

end right



section left
variable {k : ℕ} (M : TM k) {q : Fin (k + 1)} (hq : q.val ≠ 0) {h : Bool}
  (hl : (act M q h).2.1 = false)
include hq hl

theorem round1_L (L R : ℕ) :
    TrunF (prod M) (Wc q h L R) (1 + L + 1 + R) = some
      (.r1 q h .H :: List.replicate L (.r1 q h .a) ++
        flatP (List.map (fun u => (u, u)) ([.r1 q h .M] ++
          List.replicate (2 * R + bnat (act M q h).1) (.r1 q h .b)))) := by
  unfold Wc
  have := TrunF_pairs (prod M) ([(.conf q h .H, .conf q h .H)] ++
    List.replicate L (.conf q h .a, .conf q h .a) ++ [(.conf q h .M, .conf q h .M)] ++
    List.replicate R (.conf q h .b, .conf q h .b)) []
  simp only [List.append_nil, List.length_append, List.length_singleton, List.length_replicate]
    at this
  rw [this]
  simp only [List.nil_append, List.map_append, List.map_cons, List.map_nil, List.map_replicate,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, prod, hq, ite_false,
    hl, Bool.false_eq_true]
  rw [flatten_rep L _ (.r1 q h .a) rfl, flatten_rep R _ (.r1 q h .b) rfl]
  cases hw : (act M q h).1
  · simp [flatP, bnat, List.map_replicate, flatP_dup, mul_comm, List.flatMap_replicate,
      show 2 * (2 * R) = 4 * R by ring]
    rw [flatten_rep _ [_, _] (Sym.r1 q h .b) rfl]
    congr 1; simp; ring
  · simp [flatP, bnat, List.map_replicate, flatP_dup, mul_comm, List.flatMap_replicate]
    rw [flatten_rep _ [_, _] (Sym.r1 q h .b) rfl]
    rw [show (R * 2 + 1) * [Sym.r1 q h .b, Sym.r1 q h .b].length = R * 4 + 1 + 1 by simp; ring,
      List.replicate_succ, List.replicate_succ]

/-- **A left move.** -/
theorem step_L (L R : ℕ) : ∃ N, 1 ≤ N ∧ TrunF (prod M) (Wc q h L R) N =
    some (Wc (act M q h).2.2 (decide (L % 2 = 1)) (L / 2) (2 * R + bnat (act M q h).1)) := by
  set m := 2 * R + bnat (act M q h).1 with hm
  have hU : flatP (List.map (fun u => (u, u)) ([Sym.r1 q h .M] ++
      List.replicate m (Sym.r1 q h .b))) =
      flatP ((Sym.r1 q h .M, Sym.r1 q h .M) :: List.replicate m (Sym.r1 q h .b, Sym.r1 q h .b)) := by
    simp [List.map_replicate]
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' L
  · -- L = 2j: new head bit 0; single `r1H` followed by equal units
    have hw : (Sym.r1 q h .H :: List.replicate L (Sym.r1 q h .a) ++
        flatP (List.map (fun u => (u, u)) ([Sym.r1 q h .M] ++ List.replicate m (Sym.r1 q h .b)))) =
        Sym.r1 q h .H :: flatP (List.map (fun u => (u, u)) (List.replicate j (Sym.r1 q h .a) ++
          [Sym.r1 q h .M] ++ List.replicate m (Sym.r1 q h .b))) ++ [] := by
      rw [hj]
      simp only [List.map_append, flatP_append, List.map_replicate, flatP_dup, List.append_nil,
        List.cons_append, List.append_assoc, show j + j = 2 * j by ring]
    refine ⟨(1 + L + 1 + R) + ((j + 1 + m) + 1) + (1 + j + 1 + m), by omega, ?_⟩
    rw [TrunF_add, TrunF_add, round1_L M hq hl, Option.bind_some, hw]
    have := TrunF_single_units (prod M) (Sym.r1 q h .H) (List.replicate j (Sym.r1 q h .a) ++
      [Sym.r1 q h .M] ++ List.replicate m (Sym.r1 q h .b)) []
    simp only [List.length_append, List.length_replicate, List.length_singleton] at this
    rw [this, Option.bind_some]
    have hO : ([] ++ prod M (Sym.r1 q h .H) ++ ((List.replicate j (Sym.r1 q h .a) ++
        [Sym.r1 q h .M] ++ List.replicate m (Sym.r1 q h .b)).map (prod M)).flatten) =
        O2R M q h j m := by
      rw [O2R_split]; simp [prod, List.map_replicate, List.flatMap_replicate, flatP]
    rw [hO, round3_even]
    rw [show L / 2 = j by omega, show decide (L % 2 = 1) = false by simp; omega]
  · -- L = 2j+1: new head bit 1; all pairs
    have hw : (Sym.r1 q h .H :: List.replicate L (Sym.r1 q h .a) ++
        flatP (List.map (fun u => (u, u)) ([Sym.r1 q h .M] ++ List.replicate m (Sym.r1 q h .b)))) =
        flatP ((Sym.r1 q h .H, Sym.r1 q h .a) :: List.replicate j (Sym.r1 q h .a, Sym.r1 q h .a)) ++
        flatP ((Sym.r1 q h .M, Sym.r1 q h .M) :: List.replicate m (Sym.r1 q h .b, Sym.r1 q h .b)) := by
      rw [hU, hj, List.replicate_succ]
      rw [show ((Sym.r1 q h .H, Sym.r1 q h .a) :: List.replicate j (Sym.r1 q h .a, Sym.r1 q h .a)) =
        [(Sym.r1 q h .H, Sym.r1 q h .a)] ++ List.replicate j (Sym.r1 q h .a, Sym.r1 q h .a) from rfl,
        flatP_append, flatP_dup]
      simp [flatP]
    refine ⟨(1 + L + 1 + R) + (j + 1) + (m + 1) + (1 + j + 1 + m), by omega, ?_⟩
    rw [TrunF_add, TrunF_add, TrunF_add, round1_L M hq hl, Option.bind_some, hw]
    have h1 := TrunF_pairs (prod M) ((Sym.r1 q h .H, Sym.r1 q h .a) ::
      List.replicate j (Sym.r1 q h .a, Sym.r1 q h .a))
      (flatP ((Sym.r1 q h .M, Sym.r1 q h .M) :: List.replicate m (Sym.r1 q h .b, Sym.r1 q h .b)))
    simp only [List.length_cons, List.length_replicate] at h1
    rw [h1, Option.bind_some]
    have h2 := TrunF_pairs (prod M) ((Sym.r1 q h .M, Sym.r1 q h .M) ::
      List.replicate m (Sym.r1 q h .b, Sym.r1 q h .b))
      (((Sym.r1 q h .H, Sym.r1 q h .a) :: List.replicate j (Sym.r1 q h .a, Sym.r1 q h .a)).map
        (fun p => prod M p.1)).flatten
    simp only [List.length_cons, List.length_replicate] at h2
    rw [h2, Option.bind_some]
    have hO : ((((Sym.r1 q h .H, Sym.r1 q h .a) :: List.replicate j (Sym.r1 q h .a, Sym.r1 q h .a)).map
        (fun p => prod M p.1)).flatten ++ (((Sym.r1 q h .M, Sym.r1 q h .M) ::
        List.replicate m (Sym.r1 q h .b, Sym.r1 q h .b)).map (fun p => prod M p.1)).flatten) =
        O2R M q h j m := by
      rw [O2R_split]; simp [prod, List.map_replicate, List.flatMap_replicate, flatP]
    rw [hO, round3_odd]
    rw [show L / 2 = j by omega, show decide (L % 2 = 1) = true by simp; omega]

end left

end V2
end BBB
