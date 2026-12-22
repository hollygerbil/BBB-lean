import BBB.SubRound

/-!
# sub100: size of the ideal consumption `T*`

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 71-state construction by Codex (OpenAI).

The potential `Φ` (pairs in C, P, committed, plus a reusable placement) grows by exactly the
consumption of each ideal step, so `T* ≥ |P| - 3` for every state of the ideal run. A query from
`P` (last bit `1`) produces `|P| + 2 + G P` bits, `G P` = total usage of the programs of the
countdown of `P`; `G P ≥ 2 ^ (|P| - 2)` (programs starting with a delete) and `G P ≥ BB m + 2`
when `Lb m ≤ |P|` (`Sub.dom`). Two passes of the counter `C` then give
`T* > BB^[BB N] N` for every `N ≤ 2 ^ 14` (`Tstar_gt`).
-/

namespace BBB
namespace Sub

open V2 Classical

/-! ## Potential and ideal paths -/

def Φ (s : St) : ℕ := s.C.length + s.P.length + s.com.length + (if s.rb then 2 else 0)

theorem Φ_istep {s s' : St} {c : ℕ} (h : istep s = .next s' c) : Φ s' = Φ s + c := by
  unfold istep at h
  rcases hd : dec s.P with _ | ⟨P', w⟩
  · simp only [hd] at h
    rcases hq : qend s with _ | s''
    · simp only [hq] at h; cases h
    · simp only [hq, IR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      unfold qend at hq
      rcases hc : dec s.C.reverse with _ | ⟨C', u⟩
      · simp only [hc] at hq
        split_ifs at hq
        cases hq
        simp only [Φ, St.need, List.length_replicate, List.length_drop, List.length_nil,
          Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      · simp only [hc, Option.some.injEq] at hq
        subst hq
        have := (dec_val hc).2
        simp only [Φ, merged, St.need, List.length_reverse, List.length_append,
          List.length_replicate, List.length_cons, List.length_nil, Bool.false_eq_true,
          ↓reduceIte] at this ⊢
        split_ifs <;> omega
  · simp only [hd] at h
    have hl := (dec_val hd).2
    rcases hh : hr (w ++ [false]) with _ | r
    · simp only [hh, IR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Φ, rollback, St.need, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hh, IR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Φ, commit, St.need, List.length_append, List.length_cons,
        List.length_replicate, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega

/-- Ideal steps from `s` to `s'`. -/
inductive IPath : St → St → Prop
  | refl (s : St) : IPath s s
  | step {s s' s'' : St} {c : ℕ} : istep s = .next s' c → IPath s' s'' → IPath s s''

theorem IPath.trans {a b c : St} (h1 : IPath a b) (h2 : IPath b c) : IPath a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

theorem reach_path {s s' : St} (hp : IPath s s') :
    ∀ {T : ℕ}, IReach s T → ∃ T', IReach s' T' ∧ Φ s + T = Φ s' + T' := by
  induction hp with
  | refl s => intro T h; exact ⟨T, h, rfl⟩
  | step h1 _ ih =>
    intro T h
    cases h with
    | quiet hq => rw [h1] at hq; cases hq
    | next h2 h3 =>
      rw [h1] at h2
      simp only [IR.next.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨T', h4, h5⟩ := ih h3
      exact ⟨T', h4, by have := Φ_istep h1; omega⟩

/-! ## The countdown of one query -/

/-- Usage (pairs) of program `w ++ [0]` in the ideal run. -/
noncomputable def usage (w : List Bool) : ℕ :=
  match hr (w ++ [false]) with
  | some r => r + 2
  | none => 0

/-- Total usage over the countdown of `P`. -/
noncomputable def G (P : List Bool) : ℕ :=
  match h : dec P with
  | none => 0
  | some (P', w) => usage w + G P'
termination_by ofBits P
decreasing_by have := (dec_val h).1; omega

theorem G_some {P P' w : List Bool} (h : dec P = some (P', w)) : G P = usage w + G P' := by
  rw [G]; split <;> simp_all

theorem G_none {P : List Bool} (h : dec P = none) : G P = 0 := by
  rw [G]; split <;> simp_all

/-- Committed bits are empty or start with `RS` (`0`) and end with a dead pair `1`. -/
def CL (l : List Bool) : Prop := l = [] ∨ (l.getLast? = some true ∧ l.head? = some false)

theorem CL.head {l : List Bool} (h : CL l) : l = [] ∨ l.head? = some false := by
  rcases h with h | ⟨-, h⟩
  · exact .inl h
  · exact .inr h

theorem CL_commit {l : List Bool} (hc : CL l) (r : ℕ) :
    CL (l ++ false :: List.replicate (r + 1) true) := by
  right
  constructor
  · rw [show l ++ false :: List.replicate (r + 1) true =
      (l ++ false :: List.replicate r true) ++ [true] by simp [List.replicate_succ']]
    rw [List.getLast?_append]; rfl
  · rcases hc.head with rfl | h
    · simp
    · cases l with
      | nil => simp
      | cons a t => simpa using h

theorem countdown : ∀ n (s : St), ofBits s.P = n → CL s.com →
    ∃ s', IPath s s' ∧ dec s'.P = none ∧ s'.flag = s.flag ∧ s'.C = s.C ∧
      s'.P.length = s.P.length ∧ s'.com.length = s.com.length + G s.P ∧ CL s'.com
  | 0, s, h, hc => ⟨s, .refl s, dec_none_iff.mpr h, rfl, rfl, rfl,
      by simp [G_none (dec_none_iff.mpr h)], hc⟩
  | n + 1, s, h, hc => by
    obtain ⟨P', w, hd⟩ := dec_some_of (show ofBits s.P ≠ 0 by omega)
    have hv := dec_val hd
    rcases hh : hr (w ++ [false]) with _ | r
    · have hs : istep s = .next (rollback s P') s.need := by
        unfold istep; simp [hd, hh]
      obtain ⟨s', h1, h2, h3, h4, h5, h6, h7⟩ :=
        countdown n (rollback s P') (by simp [rollback]; omega) hc
      refine ⟨s', .step hs h1, h2, h3, h4, by rw [h5]; simp [rollback, hv.2], ?_, h7⟩
      rw [h6, G_some hd]; simp [rollback, usage, hh]
    · have hs : istep s = .next (commit s P' r) (s.need + r) := by
        unfold istep; simp [hd, hh]
      obtain ⟨s', h1, h2, h3, h4, h5, h6, h7⟩ :=
        countdown n (commit s P' r) (by simp [commit]; omega) (CL_commit hc _)
      refine ⟨s', .step hs h1, h2, h3, h4, by rw [h5]; simp [commit, hv.2], ?_, h7⟩
      rw [h6, G_some hd]; simp [commit, usage, hh]; omega

theorem merged_last {s : St} (hc : CL s.com) : (merged s).getLast? = some true := by
  unfold merged
  rcases hc with h | ⟨h, -⟩
  · rw [h]; simp
  · rw [List.getLast?_append, h]; simp

/-- Query start: nothing committed, `P` empty or with top bit `1`. -/
def QS (s : St) : Prop := s.com = [] ∧ (s.P = [] ∨ s.P.getLast? = some true)

/-- **A query ending in a merge.** -/
theorem query {s : St} (hq : QS s) (hC : ofBits s.C.reverse ≠ 0) :
    ∃ s'', IPath s s'' ∧ QS s'' ∧ s''.flag = s.flag ∧
      ofBits s''.C.reverse + 1 = ofBits s.C.reverse ∧ s''.C.length = s.C.length ∧
      s''.P.length = s.P.length + 2 + G s.P := by
  obtain ⟨s', h1, h2, h3, h4, h5, h6, h7⟩ := countdown _ s rfl (by rw [hq.1]; left; rfl)
  obtain ⟨C', u, hc⟩ := dec_some_of hC
  have hv := dec_val hc
  have hq' : qend s' = some ⟨s'.flag, C'.reverse, merged s', [], false⟩ := by
    unfold qend; rw [h4, hc]
  have hs : istep s' = .next ⟨s'.flag, C'.reverse, merged s', [], false⟩ s'.need := by
    unfold istep; simp [h2, hq']
  refine ⟨_, h1.trans (.step hs (.refl _)), ⟨rfl, Or.inr (merged_last h7)⟩, h3, ?_, ?_, ?_⟩
  · show ofBits C'.reverse.reverse + 1 = ofBits s.C.reverse
    rw [List.reverse_reverse]; exact hv.1
  · show C'.reverse.length = s.C.length
    simpa using hv.2
  · show (merged s').length = s.P.length + 2 + G s.P
    simp only [merged, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
    rw [h5, h6, hq.1]; simp <;> omega

/-- At the first underflow of `C`, renaming retains at least the length of the
old `P` in new counter bits. Dropping the first committed pair leaves a valid `P`. -/
theorem query_rn {s : St} (hq : QS s) (hC : ofBits s.C.reverse = 0) (hf : s.flag = false) :
    ∃ s'', IPath s s'' ∧ QS s'' ∧ s''.flag = true ∧
      s.C.length + s.P.length + 2 ≤ s''.C.length ∧ s''.C.head? = some true := by
  obtain ⟨s', h1, h2, h3, h4, h5, -, h7⟩ := countdown _ s rfl (by rw [hq.1]; left; rfl)
  have hc : dec s'.C.reverse = none := by rw [h4]; exact dec_none_iff.mpr hC
  let next : St := ⟨true,
    List.replicate (s'.C.length + s'.P.length + 2 + min 1 s'.com.length) true,
    s'.com.drop 1, [], false⟩
  have hq' : qend s' = some next := by
    unfold qend; rw [hc]; simp [h3, hf, next]
  have hs : istep s' = .next next s'.need := by
    unfold istep; simp [h2, hq']
  refine ⟨_, h1.trans (.step hs (.refl _)), ⟨rfl, ?_⟩, rfl, ?_, ?_⟩
  · change s'.com.drop 1 = [] ∨ (s'.com.drop 1).getLast? = some true
    by_cases hl : s'.com.length ≤ 1
    · exact Or.inl (List.drop_eq_nil_of_le hl)
    · right
      rw [List.getLast?_drop, if_neg hl]
      rcases h7 with he | ⟨he, -⟩
      · simp [he] at hl
      · exact he
  · simp [next, h4, h5]
  · simp [next, List.head?_replicate]

/-! ## Lower bounds on `G` -/

theorem G_mono : ∀ n (P Q : List Bool), ofBits P - ofBits Q = n → P.length = Q.length →
    ofBits Q ≤ ofBits P → G Q ≤ G P
  | 0, P, Q, h, hl, hle => by rw [ofBits_inj hl (by omega)]
  | n + 1, P, Q, h, hl, hle => by
    obtain ⟨P', w, hd⟩ := dec_some_of (show ofBits P ≠ 0 by omega)
    have hv := dec_val hd
    rw [G_some hd]
    have := G_mono n P' Q (by omega) (by omega) (by omega)
    omega

theorem G_mono' {P Q : List Bool} (hl : P.length = Q.length) (hle : ofBits Q ≤ ofBits P) :
    G Q ≤ G P := G_mono _ P Q rfl hl hle

theorem ofBits_replicate_false (l : List Bool) : ∀ j : ℕ,
    ofBits (List.replicate j false ++ l) = 2 ^ j * ofBits l
  | 0 => by simp
  | j + 1 => by
    rw [List.replicate_succ, List.cons_append, ofBits_cons, ofBits_replicate_false l j, pow_succ]
    simp; ring

theorem top_bit {P : List Bool} (h : P.getLast? = some true) : 2 ^ (P.length - 1) ≤ ofBits P := by
  obtain ⟨a, rfl⟩ : ∃ a, P = a ++ [true] := by
    rcases List.eq_nil_or_concat P with rfl | ⟨a, y, rfl⟩
    · simp at h
    · simp at h; exact ⟨a, by subst h; simp⟩
  rw [ofBits_append_single]; simp

theorem low_top {w : List Bool} (h : w.getLast? = some false) :
    ofBits w < 2 ^ (w.length - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, w = a ++ [false] := by
    rcases List.eq_nil_or_concat w with rfl | ⟨a, y, rfl⟩
    · simp at h
    · simp at h; exact ⟨a, by subst h; simp⟩
  rw [ofBits_append_single]; simpa using ofBits_lt a

/-- **Every word with top bit `0` and length `< |P|` is run.** -/
theorem usage_le_G {P w : List Bool} (hP : P.getLast? = some true) (hw : w.getLast? = some false)
    (hl : w.length + 1 ≤ P.length) : usage w ≤ G P := by
  set j := P.length - 1 - w.length
  have hQ : G (List.replicate j false ++ true :: w) = usage w +
      G (List.replicate j true ++ false :: w) := G_some (dec_spec w j)
  have h1 := top_bit hP
  have h2 := low_top hw
  have hwl : 1 ≤ w.length := by
    rcases w with _ | ⟨a, w⟩
    · simp at hw
    · simp
  have hv : ofBits (List.replicate j false ++ true :: w) < 2 ^ (P.length - 1) := by
    have e : ofBits (true :: w) = 1 + 2 * ofBits w := by simp
    rw [ofBits_replicate_false, e]
    have : 2 ^ (P.length - 1) = 2 ^ j * 2 ^ w.length := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    have h3 : 2 ^ w.length = 2 * 2 ^ (w.length - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h4 : 0 < 2 ^ j := by positivity
    rw [h3]
    nlinarith
  have := G_mono' (P := P) (Q := List.replicate j false ++ true :: w)
    (by simp; omega) (by omega)
  omega

/-- `n`-bit binary representation, LSB first. -/
def bitsN : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, v => (v % 2 == 1) :: bitsN n (v / 2)

theorem bitsN_length : ∀ n v, (bitsN n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [bitsN, bitsN_length n]

theorem bitsN_val : ∀ n v, v < 2 ^ n → ofBits (bitsN n v) = v
  | 0, v, h => by simp at h; simp [bitsN, h]
  | n + 1, v, h => by
    simp only [bitsN, ofBits_cons]
    rw [bitsN_val n (v / 2) (by rw [pow_succ] at h; omega)]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h] <;> omega

theorem halts_del (t : List Bool) : HaltsWith (false :: t) 0 :=
  ⟨0, bs0, rfl, by simp [bstep, bs0], rfl⟩

theorem usage_del (t : List Bool) : usage (false :: t) = 2 := by
  unfold usage
  rw [show (false :: t) ++ [false] = false :: (t ++ [false]) from rfl, hr_eq (halts_del _)]

/-- Programs starting with a delete: `G` over values `≤ 4m+1` (length `x + 2`). -/
theorem G_del (x : ℕ) : ∀ m, m < 2 ^ x →
    2 * (m + 1) ≤ G (true :: false :: bitsN x m)
  | 0, _ => by
    rw [G_some (P' := false :: false :: bitsN x 0) (w := false :: bitsN x 0) (by simp [dec]),
      usage_del]; omega
  | m + 1, hm => by
    rw [G_some (P' := false :: false :: bitsN x (m + 1)) (w := false :: bitsN x (m + 1))
      (by simp [dec]), usage_del]
    have ih := G_del x m (by omega)
    have := G_mono' (P := false :: false :: bitsN x (m + 1)) (Q := true :: false :: bitsN x m)
      (by simp [bitsN_length]) (by simp [bitsN_val x (m + 1) hm, bitsN_val x m (by omega)]; omega)
    omega

/-- **Growth.** -/
theorem G_grow {P : List Bool} (hP : P.getLast? = some true) (hl : 3 ≤ P.length) :
    2 ^ (P.length - 2) ≤ G P := by
  obtain ⟨x, hx⟩ : ∃ x, P.length = x + 3 := ⟨P.length - 3, by omega⟩
  have hp := Nat.one_le_two_pow (n := x)
  have hm : 2 ^ x - 1 < 2 ^ (x + 1) := by rw [pow_succ]; omega
  have h1 := G_del (x + 1) (2 ^ x - 1) hm
  have h2 := top_bit hP
  rw [hx, show x + 3 - 1 = x + 2 by omega] at h2
  have e2 : 2 ^ (x + 2) = 4 * 2 ^ x := by rw [pow_add]; ring
  have := G_mono' (P := P) (Q := true :: false :: bitsN (x + 1) (2 ^ x - 1))
    (by simp [bitsN_length]; omega) (by simp only [ofBits_cons, bitsN_val _ _ hm]; simp; omega)
  rw [hx, show x + 3 - 2 = x + 1 by omega, pow_succ]
  omega

/-- **Dominance at the query level.** -/
theorem G_BB {P : List Bool} (hP : P.getLast? = some true) {m : ℕ} (hm : Lb m ≤ P.length) :
    BB m + 2 ≤ G P := by
  have hmem : BB m ∈ rtsTM m := Finset.max'_mem _ (rtsTM_nonempty m)
  obtain ⟨M, hM, hrt⟩ := Finset.mem_image.mp hmem
  obtain ⟨w, -, hw2, hw3, r, hr', hH⟩ := dom M (Finset.mem_filter.mp hM).2
  have h1 := usage_le_G hP hw2 (by omega)
  have h2 : usage w = r + 2 := by unfold usage; rw [hr_eq hH]
  rw [← hrt]; omega

end Sub
end BBB
