import BBB.V2Dom

/-!
# sub100: the BCT guest and its dominance lemma

Designed by Claude (Anthropic) under Alon Yuval's direction.

Bitwise cyclic tag (BCT): program `p`, data `D` (front first), start `D = [true]`.
Command `0`: delete the front (halt when the data becomes empty). Command `1x`: if the front is
`1`, append `x`. The program is read cyclically from position 0.

The V2 G-machine on appendants `βs` is the BCT program `tokS βs` at production boundaries, so the
V2 chain TM → tag → CTS → G gives (`dom`): a halting `k`-state TM has a BCT program `w ++ [0]`
with `|w| < Lb k` and last bit of `w` equal to `0` that halts after at least `M.rt` appends.
-/

namespace BBB
namespace Sub

open V2

/-- BCT state: program position, data (front first), appends so far. -/
structure BS where
  pc : ℕ
  D : List Bool
  app : ℕ
deriving DecidableEq

/-- Next program position (wrap at the end). -/
def nx (p : List Bool) (q : ℕ) : ℕ := if q < p.length then q else 0

/-- One BCT command; `none` = halted (the last data bit was deleted). -/
def bstep (p : List Bool) (s : BS) : Option BS :=
  match p.getD s.pc false, s.D with
  | false, _ :: d :: D => some ⟨nx p (s.pc + 1), d :: D, s.app⟩
  | false, _ => none
  | true, b :: D =>
      if b then some ⟨nx p (s.pc + 2), b :: (D ++ [p.getD (s.pc + 1) false]), s.app + 1⟩
      else some ⟨nx p (s.pc + 2), b :: D, s.app⟩
  | true, [] => none

/-- `n` BCT commands from `s`. -/
def bRun (p : List Bool) : ℕ → BS → Option BS
  | 0, s => some s
  | n + 1, s => (bstep p s).bind (bRun p n)

def bs0 : BS := ⟨0, [true], 0⟩

/-- The configuration after `n` commands from the start. -/
def bN (p : List Bool) (n : ℕ) : Option BS := bRun p n bs0

/-- `p` halts, with `r` appends in total. -/
def HaltsWith (p : List Bool) (r : ℕ) : Prop :=
  ∃ n s, bN p n = some s ∧ bstep p s = none ∧ s.app = r

theorem bRun_add (p : List Bool) : ∀ m n s,
    bRun p (m + n) s = (bRun p m s).bind (bRun p n)
  | 0, n, s => by simp [bRun]
  | m + 1, n, s => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [bRun]
    cases bstep p s with
    | none => rfl
    | some s' => simp only [Option.bind_some]; exact bRun_add p m n s'

theorem bRun_one (p : List Bool) (s : BS) : bRun p 1 s = bstep p s := by
  simp [bRun]

/-! ## Productions as command blocks -/

/-- One production: a `1c` command per bit, then the delete `0`. -/
def tokP (β : List Bool) : List Bool := β.flatMap (fun c => [true, c]) ++ [false]

def tokS (βs : List (List Bool)) : List Bool := βs.flatMap tokP

theorem drop_cons {p : List Bool} {pc : ℕ} {a : Bool} {t : List Bool}
    (h : p.drop pc = a :: t) : p.getD pc false = a ∧ p.drop (pc + 1) = t ∧ pc < p.length := by
  have hl : pc < p.length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (by omega)] at h
    simp at h
  rw [List.drop_eq_getElem_cons hl] at h
  simp only [List.cons.injEq] at h
  refine ⟨?_, ?_, hl⟩
  · rw [List.getD_eq_getElem _ _ hl]; exact h.1
  · exact h.2

/-- The append commands of a block. -/
theorem appends (p : List Bool) (R : List Bool) (hR : R ≠ []) : ∀ (β : List Bool) (pc : ℕ)
    (Q : List Bool) (bb : Bool) (app : ℕ),
    p.drop pc = β.flatMap (fun c => [true, c]) ++ R →
    bRun p β.length ⟨pc, bb :: Q, app⟩ =
      some ⟨pc + 2 * β.length, bb :: (Q ++ if bb then β else []),
        app + if bb then β.length else 0⟩
  | [], pc, Q, bb, app, _ => by simp [bRun]
  | c :: β, pc, Q, bb, app, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at h
    obtain ⟨h1, h1', hl1⟩ := drop_cons h
    obtain ⟨h2, h2', hl2⟩ := drop_cons h1'
    have hl3 : pc + 2 < p.length := by
      have : (p.drop (pc + 1 + 1)).length ≠ 0 := by
        rw [h2']; cases R with
        | nil => exact absurd rfl hR
        | cons _ _ => simp
      rw [List.length_drop] at this; omega
    have hs : bstep p ⟨pc, bb :: Q, app⟩ =
        some ⟨pc + 2, bb :: (Q ++ if bb then [c] else []), app + if bb then 1 else 0⟩ := by
      unfold bstep
      simp only [h1, h2, nx, if_pos hl3]
      cases bb <;> simp
    rw [List.length_cons, show β.length + 1 = 1 + β.length by omega, bRun_add, bRun_one, hs,
      Option.bind_some, appends p R hR β (pc + 2) _ bb _ (by rw [← h2'])]
    cases bb <;> simp [List.append_assoc] <;> omega

/-- A whole block: appends, then the delete. -/
theorem block (p : List Bool) (β R : List Bool) (pc : ℕ) (h : p.drop pc = tokP β ++ R)
    (Q : List Bool) (bb : Bool) (app : ℕ) :
    bRun p β.length ⟨pc, bb :: Q, app⟩ =
      some ⟨pc + 2 * β.length, bb :: (Q ++ if bb then β else []),
        app + if bb then β.length else 0⟩ ∧
    bstep p ⟨pc + 2 * β.length, bb :: (Q ++ if bb then β else []),
        app + if bb then β.length else 0⟩ =
      match Q ++ (if bb then β else []) with
      | [] => none
      | c :: Q' => some ⟨nx p (pc + 2 * β.length + 1), c :: Q',
          app + if bb then β.length else 0⟩ := by
  unfold tokP at h
  rw [List.append_assoc] at h
  refine ⟨appends p _ (by simp) β pc Q bb app h, ?_⟩
  have hd : p.drop (pc + 2 * β.length) = false :: R := by
    have : p.drop (pc + 2 * β.length) = (p.drop pc).drop (2 * β.length) := by
      rw [List.drop_drop]
    rw [this, h, List.drop_append_of_le_length (by simp; omega)]
    have : (β.flatMap (fun c => [true, c])).length = 2 * β.length := by
      induction β with
      | nil => simp
      | cons c β ih => simp [List.flatMap_cons] at ih ⊢; omega
    rw [← this, List.drop_length]; simp
  obtain ⟨h1, -, -⟩ := drop_cons hd
  unfold bstep
  simp only [h1]
  generalize Q ++ (if bb then β else []) = E
  cases E with
  | nil => simp
  | cons c Q' => simp

/-! ## The G-machine is `tokS` at production boundaries -/

/-- Start of production `i`. -/
def off (βs : List (List Bool)) (i : ℕ) : ℕ := (tokS (βs.take i)).length

theorem tokS_length (βs : List (List Bool)) :
    (tokS βs).length = (toks βs).length := by
  induction βs with
  | nil => simp [tokS, toks]
  | cons β βs ih =>
    simp only [tokS, toks, List.flatMap_cons, List.length_append, tokP, tokB] at ih ⊢
    rw [ih]
    have : ∀ (l : List Bool), (l.flatMap (fun c => [true, c])).length =
        (l.flatMap (fun c => [false, c])).length := by
      intro l; induction l with
      | nil => simp
      | cons c l ih => simp [List.flatMap_cons] at ih ⊢
    rw [this]; simp

theorem drop_off {βs : List (List Bool)} {i : ℕ} (hi : i < βs.length) :
    (tokS βs).drop (off βs i) = tokP (βs.getD i []) ++ tokS (βs.drop (i + 1)) := by
  have e : tokS βs = tokS (βs.take i) ++ (tokP (βs.getD i []) ++ tokS (βs.drop (i + 1))) := by
    have hb : βs.take i ++ βs.drop i = βs := List.take_append_drop i βs
    rw [List.drop_eq_getElem_cons hi] at hb
    conv_lhs => rw [← hb]
    rw [List.getD_eq_getElem _ _ hi]
    simp only [tokS, List.flatMap_append, List.flatMap_cons]
  rw [e, off, List.drop_left]

theorem tokP_length (β : List Bool) : (tokP β).length = 2 * β.length + 1 := by
  induction β with
  | nil => simp [tokP]
  | cons c β ih => simp [tokP, List.flatMap_cons] at ih ⊢; omega

theorem off_succ {βs : List (List Bool)} {i : ℕ} (hi : i < βs.length) :
    off βs i + 2 * (βs.getD i []).length + 1 = off βs (i + 1) := by
  unfold off
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, tokS, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_append, tokP_length,
    List.getD_eq_getElem _ _ hi]
  omega

theorem off_len (βs : List (List Bool)) : off βs βs.length = (tokS βs).length := by
  simp [off]

theorem off_lt {βs : List (List Bool)} {i : ℕ} (hi : i < βs.length) :
    off βs i < (tokS βs).length := by
  have := drop_off hi
  by_contra h
  rw [List.drop_eq_nil_of_le (by omega)] at this
  simp [tokP] at this

theorem nx_off {βs : List (List Bool)} {i : ℕ} (hi : i < βs.length) :
    nx (tokS βs) (off βs i + 2 * (βs.getD i []).length + 1) = off βs ((i + 1) % βs.length) := by
  rw [off_succ hi, nx]
  by_cases h : i + 1 < βs.length
  · rw [if_pos (off_lt h), Nat.mod_eq_of_lt h]
  · have h1 : i + 1 = βs.length := by omega
    rw [h1, off_len, if_neg (lt_irrefl _), Nat.mod_self]; simp [off, tokS]

theorem sim {βs : List (List Bool)} (hne : βs ≠ []) : ∀ k i Q bb, Grun βs k = some (i, Q, bb) →
    ∃ n, bN (tokS βs) n = some ⟨off βs i, bb :: Q, Q.length + k⟩
  | 0, i, Q, bb, h => by
    simp only [Grun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨0, by simp [bN, bRun, bs0, off, tokS]⟩
  | k + 1, i, Q, bb, h => by
    simp only [Grun, Option.bind_eq_some_iff] at h
    obtain ⟨⟨i0, Q0, b0⟩, h1, h2⟩ := h
    obtain ⟨n, hn⟩ := sim hne k i0 Q0 b0 h1
    have hi0 : i0 < βs.length := Grun_idx hne k _ h1
    obtain ⟨hb1, hb2⟩ := block (tokS βs) (βs.getD i0 []) _ _ (drop_off hi0) Q0 b0 (Q0.length + k)
    refine ⟨n + (βs.getD i0 []).length + 1, ?_⟩
    rw [bN, bRun_add, bRun_add, ← bN, hn, Option.bind_some, hb1, Option.bind_some, bRun_one,
      hb2]
    unfold Gstep at h2
    revert h2
    generalize hE : Q0 ++ (if b0 then βs.getD i0 [] else []) = E
    cases E with
    | nil => simp
    | cons c Q' =>
      intro h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      simp only [nx_off hi0, Option.some.injEq, BS.mk.injEq, true_and]
      have := congrArg List.length hE
      cases b0 <;> simp only [List.length_append, List.length_cons, List.length_nil, ite_true,
        ite_false, Bool.false_eq_true] at this ⊢ <;> omega

/-- A halting G-machine run gives a halting BCT run with as many appends as G-steps. -/
theorem halts_of_G {βs : List (List Bool)} (hne : βs ≠ []) {k : ℕ} {c : ℕ × List Bool × Bool}
    (hk : Grun βs k = some c) (hh : Gstep βs c.1 c.2.1 c.2.2 = none) :
    HaltsWith (tokS βs) k := by
  obtain ⟨i, Q, bb⟩ := c
  obtain ⟨n, hn⟩ := sim hne k i Q bb hk
  have hi : i < βs.length := Grun_idx hne k _ hk
  obtain ⟨hb1, hb2⟩ := block (tokS βs) (βs.getD i []) _ _ (drop_off hi) Q bb (Q.length + k)
  unfold Gstep at hh
  simp only at hh
  revert hh hb2
  generalize hE : Q ++ (if bb then βs.getD i [] else []) = E
  cases E with
  | cons _ _ => simp
  | nil =>
    intro hb2 _
    have hQ : Q = [] := (List.append_eq_nil_iff.mp hE).1
    have hb : (if bb then (βs.getD i []).length else 0) = 0 := by
      have := (List.append_eq_nil_iff.mp hE).2
      split_ifs at this ⊢ <;> simp_all
    rw [hE] at hb1
    refine ⟨n + (βs.getD i []).length, _, ?_, hb2, ?_⟩
    · rw [bN, bRun_add, ← bN, hn, Option.bind_some, hb1]
    · show Q.length + k + (if bb = true then (βs.getD i []).length else 0) = k
      rw [hb, hQ]; simp

/-- From a CTS that empties after `K` steps to a halting G-run of at least `K` steps
(as in `V2.guest_of_CTS`). -/
theorem G_of_CTS {apps : List (List Bool)} (hp : 1 ≤ apps.length) (w : List Bool) {K j : ℕ}
    (h : CTSrun apps w K = some (j, [])) :
    ∃ k c, K ≤ k ∧ Grun (βsOf apps w) k = some c ∧
      Gstep (βsOf apps w) c.1 c.2.1 c.2.2 = none := by
  rcases K with _ | K
  · simp only [CTSrun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨0, (0, [], true), le_rfl, rfl, by unfold Gstep; rw [βsOf_zero]; simp⟩
  · simp only [CTSrun, Option.bind_eq_some_iff] at h
    obtain ⟨⟨j0, D0⟩, h1, h2⟩ := h
    cases D0 with
    | nil => simp [CTSstep] at h2
    | cons x0 D0 =>
      have hG := Grun_aligned hp w K j0 x0 D0 h1
      have hj0 : j0 < apps.length := by
        rcases K with _ | K
        · simp only [CTSrun, Option.some.injEq, Prod.mk.injEq] at h1; omega
        · simp only [CTSrun, Option.bind_eq_some_iff] at h1
          obtain ⟨c, _, hc⟩ := h1
          unfold CTSstep at hc
          split at hc
          · simp at hc
          · simp only [Option.some.injEq, Prod.mk.injEq] at hc
            rw [← hc.1]; exact Nat.mod_lt _ (by omega)
      simp only [CTSstep, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨_, hD⟩ := h2
      have hG2 : Grun (βsOf apps w) (2 * K + 1 + 1) =
          some ((2 * j0 + 2) % (2 * apps.length), encd [], false) := by
        rw [Grun_succ, hG, Option.bind_some]; simp only
        rw [G_first hp w hj0, hD]
      exact ⟨_, _, by omega, hG2, by simp only; rw [G_second hp w hj0]⟩

/-! ## The program word `w` -/

theorem tokS_append (a b : List (List Bool)) : tokS (a ++ b) = tokS a ++ tokS b := by
  simp [tokS]

theorem tokS_snoc_ne (a : List (List Bool)) (β : List Bool) :
    ∃ u, tokS (a ++ [β]) = u ++ [false] := ⟨tokS a ++ β.flatMap (fun c => [true, c]), by
  simp [tokS, tokP]⟩

/-- `βsOf` ends with the production `encd a` of the last appendant. -/
theorem βsOf_last {apps : List (List Bool)} (hp : 1 ≤ apps.length) (w : List Bool) :
    ∃ L, L ≠ [] ∧ βsOf apps w = L ++ [encd (apps.getD (apps.length - 1) [])] := by
  obtain ⟨m, hm⟩ : ∃ m, apps.length = m + 1 := ⟨apps.length - 1, by omega⟩
  refine ⟨encd w :: (List.range (2 * m)).map
    (fun j => if j % 2 = 0 then encd (apps.getD (j / 2) []) else []), by simp, ?_⟩
  simp only [βsOf, hm, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, List.range_succ,
    List.map_append, List.map_cons, List.map_nil, List.cons_append]
  simp [show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega]

/-- The word `w` (program without its final delete) has last bit `0`. -/
theorem last_false (L : List (List Bool)) (hL : L ≠ []) (a : List Bool) :
    ∃ w, tokS (L ++ [encd a]) = w ++ [false] ∧ w ≠ [] ∧ w.getLast? = some false := by
  rcases List.eq_nil_or_concat a with rfl | ⟨a', y, rfl⟩
  · rcases List.eq_nil_or_concat L with rfl | ⟨L', l, rfl⟩
    · exact absurd rfl hL
    obtain ⟨u, hu⟩ := tokS_snoc_ne L' l
    refine ⟨tokS (L' ++ [l]), ?_, ?_, ?_⟩
    · simp [tokS, tokP]
    · rw [hu]; simp
    · rw [hu]; simp
  · refine ⟨tokS L ++ (encd a').flatMap (fun c => [true, c]) ++ [true, y, true, false], ?_,
      by simp, by simp⟩
    simp [tokS, tokP, encd, List.flatMap_append]

/-! ## Dominance -/

/-- **Dominance.** A halting `k`-state TM has a BCT program `w ++ [0]`, `|w| < Lb k`, last bit of
`w` equal to `0`, halting after at least `M.rt` appends. -/
theorem dom {k : ℕ} (M : TM k) (hM : M.Halts) :
    ∃ w : List Bool, w ≠ [] ∧ w.getLast? = some false ∧ w.length < Lb k ∧
      ∃ r, M.rt ≤ r ∧ HaltsWith (w ++ [false]) r := by
  obtain ⟨N, hN, hrun⟩ := tm_tag M hM
  have h1 := trun_map (prod M) encS (Pn M) (Pn_getD M) N _ _ hrun
  simp only [List.map_nil] at h1
  have hn : 1 ≤ nS k := by unfold nS; omega
  have hw : ValidW (nS k) ((W0 (k := k)).map encS) := by
    intro x hx; obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx; exact encS_lt s
  obtain ⟨K, j, hK, hcts⟩ := CTS_of_tag hn (fun a _ => Pn_valid M a) hw h1
  have hp : 1 ≤ (appsOf (nS k) (Pn M)).length := by rw [appsOf_length]; omega
  obtain ⟨kG, c, hkG, hG, hh⟩ := G_of_CTS hp _ hcts
  have hne : βsOf (appsOf (nS k) (Pn M)) (encw (nS k) ((W0 (k := k)).map encS)) ≠ [] := by
    simp [βsOf]
  have hH := halts_of_G hne hG hh
  obtain ⟨L, hL, hβ⟩ := βsOf_last hp (encw (nS k) ((W0 (k := k)).map encS))
  obtain ⟨w, hw1, hw2, hw3⟩ := last_false L hL _
  rw [← hβ] at hw1
  have hlen : (toks (βsOf (appsOf (nS k) (Pn M)) (encw (nS k) ((W0 (k := k)).map encS)))).length
      ≤ Lb k := by
    have hwl : (encw (nS k) ((W0 (k := k)).map encS)).length ≤ 4 * nS k := by
      rw [len_encw, List.length_map, W0_len]; omega
    have := len_toks _ _ (len_βs hwl (len_apps (Pn_len M)))
    rw [βsOf_length hp, appsOf_length] at this
    unfold Lb; nlinarith
  refine ⟨w, hw2, hw3, ?_, kG, by omega, hw1 ▸ hH⟩
  have := congrArg List.length hw1
  rw [tokS_length, List.length_append, List.length_singleton] at this
  omega

end Sub
end BBB
