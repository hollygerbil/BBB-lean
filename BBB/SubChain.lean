import BBB.SubRound

/-!
# sub100: size of the ideal consumption `T*`

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 52-state construction by Codex (OpenAI).

We count the total number of committed pairs. This can exceed the fuel
consumed, since a timeout commits a pair while returning all its fuel.
A query enumerates the predecessors of `P` in decreasing order and reads
each one most significant bit first. At least half the words begin with
a delete. Their cost gives the exponential lower bound `2 ^ |P| ≤ G P`.
Each new query has a block of leading ones covering at least half the
program. This places the padded programs from `dom_pad` in the countdown.
-/

namespace BBB
namespace Sub

open V2

/-! ## Ideal paths -/

def Φ (s : St) : ℕ := s.C.length + s.P.length + s.com.length

/-- Ideal steps from `s` to `s'`. -/
inductive IPath : St → St → Prop
  | refl (s : St) : IPath s s
  | step {s s' s'' : St} {c : ℕ} : istep s = .next s' c → IPath s' s'' → IPath s s''

theorem IPath.trans {a b c : St} (h1 : IPath a b) (h2 : IPath b c) : IPath a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

/-- An interval of beeping shortfalls propagates backwards through ideal
steps if every budget in the interval leaves two pairs for the suffix. -/
theorem IPath.interval {s s' : St} {d : ℕ} (hp : IPath s s')
    (hb : ∀ {T}, IReach s' T → 2 + d ≤ T ∧
      ∀ k, 2 ≤ k → k ≤ d → FEnd (T - k) s' true) :
    ∀ {T}, IReach s T → 2 + d ≤ T ∧ ∀ k, 2 ≤ k → k ≤ d → FEnd (T - k) s true := by
  induction hp with
  | refl => exact hb
  | @step s u v c h _ ih =>
    intro T hT
    cases hT with
    | quiet hq => rw [h] at hq; cases hq
    | @next _ _ _ T' h' h'' =>
      rw [h] at h'
      obtain ⟨rfl, rfl⟩ := IR.next.inj h'
      obtain ⟨ht, he⟩ := ih hb h''
      refine ⟨by omega, ?_⟩
      intro k hk hk'
      refine .next (follow h (by omega) (by unfold St.need; omega)) ?_
      rw [show c + T' - k - c = T' - k by omega]
      exact he _ hk hk'

/-! ## The countdown of one query -/

/-- Usage (pairs) of program `w ++ [0]` in the ideal run. -/
noncomputable def usage (w : List Bool) : ℕ :=
  match hr (w ++ [false]) with
  | some r => r + 2
  | none => 1

/-- Total usage over the countdown of `P`. -/
noncomputable def G (P : List Bool) : ℕ :=
  match _h : dec P with
  | none => 0
  | some (P', _) => usage P'.reverse + G P'
termination_by ofBits P
decreasing_by have := (dec_val _h).1; omega

theorem G_some {P P' w : List Bool} (h : dec P = some (P', w)) : G P = usage P'.reverse + G P' := by
  rw [G]; split <;> simp_all

theorem G_none {P : List Bool} (h : dec P = none) : G P = 0 := by
  rw [G]; split <;> simp_all

theorem countdown : ∀ n (s : St), ofBits s.P = n →
    ∃ s', IPath s s' ∧ dec s'.P = none ∧ s'.flag = s.flag ∧ s'.C = s.C ∧
      s'.P.length = s.P.length ∧ s'.com.length = s.com.length + G s.P
  | 0, s, h => ⟨s, .refl s, dec_none_iff.mpr h, rfl, rfl, rfl,
      by simp [G_none (dec_none_iff.mpr h)]⟩
  | n + 1, s, h => by
    obtain ⟨P', w, hd⟩ := dec_some_of (show ofBits s.P ≠ 0 by omega)
    have hv := dec_val hd
    rcases hh : hr (P'.reverse ++ [false]) with _ | r
    · have hs : istep s = .next (rollback s P') 0 := by
        unfold istep; simp [hd, hh]
      obtain ⟨s', h1, h2, h3, h4, h5, h6⟩ :=
        countdown n (rollback s P') (by simp [rollback]; omega)
      refine ⟨s', .step hs h1, h2, h3, h4, by rw [h5]; simp [rollback, hv.2], ?_⟩
      rw [h6, G_some hd]; simp [rollback, normCom, usage, hh]; omega
    · have hs : istep s = .next (commit s P' r) (s.need + r) := by
        unfold istep; simp [hd, hh]
      obtain ⟨s', h1, h2, h3, h4, h5, h6⟩ :=
        countdown n (commit s P' r) (by simp [commit]; omega)
      refine ⟨s', .step hs h1, h2, h3, h4, by rw [h5]; simp [commit, hv.2], ?_⟩
      rw [h6, G_some hd]; simp [commit, normCom, usage, hh]; omega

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

theorem top_bit {P : List Bool} (h : P.getLast? = some true) : 2 ^ (P.length - 1) ≤ ofBits P := by
  obtain ⟨a, rfl⟩ : ∃ a, P = a ++ [true] := by
    rcases List.eq_nil_or_concat P with rfl | ⟨a, y, rfl⟩
    · simp at h
    · have hy : y = true := by simpa using h
      exact ⟨a, by simp [hy]⟩
  rw [ofBits_append_single]; simp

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

theorem usage_del (t : List Bool) : usage (false :: t) = 2 := by
  unfold usage
  rw [show (false :: t) ++ [false] = false :: (t ++ [false]) from rfl, hr_eq (halts_del _)]

/-- Exactly those predecessors with top bit zero contribute two pairs
immediately, since reversing them puts a delete first. -/
theorem G_del : ∀ n (P : List Bool), ofBits P = n →
    n ≤ 2 ^ (P.length - 1) → G P = 2 * n
  | 0, P, h, _ => by rw [G_none (dec_none_iff.mpr h)]
  | n + 1, P, h, hl => by
    obtain ⟨P', w, hd⟩ := dec_some_of (show ofBits P ≠ 0 by omega)
    have hv := dec_val hd
    have hlt : ofBits P' < 2 ^ (P'.length - 1) := by rw [hv.2]; omega
    rw [G_some hd, G_del n P' (by omega) (by omega)]
    rcases List.eq_nil_or_concat P' with rfl | ⟨a, b, rfl⟩
    · rw [show [].reverse = ([] : List Bool) by rfl]
      unfold usage
      rw [show [] ++ [false] = [false] by rfl, hr_eq (halts_del [])]
      simp; omega
    rw [List.concat_eq_append] at hlt ⊢
    cases b
    · rw [List.reverse_append]
      change usage (false :: a.reverse) + _ = _
      rw [usage_del]; omega
    · exact absurd (top_bit (P := a ++ [true]) (by simp)) (not_le.mpr hlt)

/-- A query begins with at least half the bits equal to one, counting
from the most significant end. -/
def High (P : List Bool) : Prop :=
  ∃ lo n, P = lo ++ List.replicate n true ∧ lo.length ≤ n ∧ 0 < n

/-- After the initial renaming the counter is purely unary. -/
def QS (s : St) : Prop := (s.com = [] ∧ false ∉ s.C) ∧ High s.P

theorem High.last {P : List Bool} (h : High P) : P.getLast? = some true := by
  obtain ⟨a, _ | n, rfl, _, hp⟩ := h
  · omega
  simp [List.replicate_succ']

theorem G_grow {P : List Bool} (h : High P) : 2 ^ P.length ≤ G P := by
  have ht := top_bit h.last
  have hb := ofBits_lt P
  set q := 2 ^ (P.length - 1)
  have hv := bitsN_val P.length q (by omega)
  have hg := G_del q (bitsN P.length q) hv (by rw [bitsN_length])
  have hm := G_mono' (Q := bitsN P.length q) (bitsN_length ..).symm (hv.le.trans ht)
  have hl : P.length ≠ 0 := by
    intro he
    have := h.last
    rw [List.length_eq_zero_iff.mp he] at this
    cases this
  have hpow : 2 ^ P.length = 2 * q := by
    unfold q
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  omega

/-- The countdown reaches every predecessor, including those with leading zeros. -/
theorem usage_le_G {P w : List Bool} (hl : w.length = P.length)
    (hw : ofBits w.reverse < ofBits P) : usage w ≤ G P := by
  set n := ofBits w.reverse + 1
  have hq := bitsN_val P.length n (by have := ofBits_lt P; omega)
  obtain ⟨P', v, hd⟩ := dec_some_of (show ofBits (bitsN P.length n) ≠ 0 by omega)
  obtain ⟨hv, hp⟩ := dec_val hd
  have he : P' = w.reverse :=
    ofBits_inj (by rw [hp, bitsN_length, List.length_reverse, hl]) (by omega)
  have hm := G_mono' (Q := bitsN P.length n) (bitsN_length ..).symm (by omega)
  rw [G_some hd, he, List.reverse_reverse] at hm
  omega

/-- In most significant bit order, a zero in the leading block of ones
makes the whole word strictly smaller, irrespective of its tail. -/
theorem below_block (a v t : List Bool) {n : ℕ}
    (hl : (v ++ false :: t).length = (a ++ List.replicate n true).length)
    (hv : v.length < n) :
    ofBits (v ++ false :: t).reverse < ofBits (a ++ List.replicate n true) := by
  induction v generalizing n with
  | nil =>
    obtain _ | n := n
    · omega
    simp at hl
    have ht := ofBits_lt t.reverse
    rw [show t.reverse.length = (a ++ List.replicate n true).length by simp; omega] at ht
    rw [List.nil_append, List.reverse_cons, List.replicate_succ', ← List.append_assoc,
      ofBits_append_single, ofBits_append_single]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, one_mul]
    exact ht.trans_le (Nat.le_add_left _ _)
  | cons b v ih =>
    obtain _ | n := n
    · omega
    simp at hl
    simp only [List.length_cons] at hv
    have hlen : (v ++ false :: t).length = (a ++ List.replicate n true).length := by
      simp; omega
    have := ih hlen (by omega)
    rw [List.cons_append, List.reverse_cons, List.replicate_succ', ← List.append_assoc,
      ofBits_append_single, ofBits_append_single, List.length_reverse, hlen]
    exact add_lt_add_of_lt_of_le this (by cases b <;> simp)

theorem G_BB {P : List Bool} (h : High P) {m : ℕ} (hm : 2 * Lb69 m ≤ P.length) :
    2 * BB m + 2 ≤ G P := by
  classical
  have hmem : BB m ∈ rtsTM m := Finset.max'_mem _ (rtsTM_nonempty m)
  obtain ⟨M, hM, hrt⟩ := Finset.mem_image.mp hmem
  obtain ⟨w, hl, ⟨v, t, he, hv⟩, r, hr', hH⟩ :=
    dom_pad M (Finset.mem_filter.mp hM).2 (n := P.length) (by omega)
  have hw : ofBits w.reverse < ofBits P := by
    obtain ⟨a, n, rfl, ha, _⟩ := h
    rw [he] at hl ⊢
    simp at hm
    exact below_block _ _ _ hl (by omega)
  have h1 := usage_le_G hl hw
  have h2 : usage w = r + 2 := by unfold usage; rw [hr_eq hH]
  rw [← hrt]; omega

/-- The sole false counter bit gives eight unary counter pairs. -/
theorem query_init :
    ∃ s, IPath s0 s ∧ QS s ∧ s.flag = false ∧ s.C.length = 8 := by
  obtain ⟨t, hp, hd, hf, hc, hw, hg⟩ := countdown _ s0 rfl
  let next : St := ⟨t.flag, List.replicate (t.P.length + 3) true, normCom t, []⟩
  have hq : qend t = some next := by simp [qend, hc, s0, next]
  have hs : istep t = .next next t.need := by simp [istep, hd, hq]
  refine ⟨next, hp.trans (.step hs (.refl _)), ⟨⟨rfl, by simp [next]⟩, ?_⟩, hf, ?_⟩
  · refine ⟨[], t.com.length, rfl, Nat.zero_le _, ?_⟩
    have hh : High s0.P := ⟨[false], 4, rfl, by decide, by decide⟩
    have := G_grow hh
    have := Nat.one_le_two_pow (n := s0.P.length)
    omega
  · simp [next, hw, s0]

/-- **A query ending in a merge.** -/
theorem query {s : St} (hq : QS s) (hC : s.C.length ≠ 0) :
    ∃ s'', IPath s s'' ∧ QS s'' ∧ s''.flag = s.flag ∧
      s''.C.length + 1 = s.C.length ∧ s''.P.length = s.P.length + 3 + G s.P := by
  obtain ⟨s', h1, h2, h3, h4, h5, h6⟩ := countdown _ s rfl
  rcases hc : s.C with _ | ⟨x, C'⟩
  · simp [hc] at hC
  have hc' := hq.1.2
  simp only [hc, List.mem_cons, not_or] at hc'
  have hx : x = true := Bool.eq_true_of_ne_false (Ne.symm hc'.1)
  have hq' : qend s' = some ⟨s'.flag, C', merged s', []⟩ := by
    simp [qend, h4, hc, hx]
  have hs : istep s' = .next ⟨s'.flag, C', merged s', []⟩ s'.need := by
    unfold istep; simp [h2, hq']
  refine ⟨_, h1.trans (.step hs (.refl _)), ⟨⟨rfl, hc'.2⟩, ?_⟩, h3, ?_, ?_⟩
  · refine ⟨List.replicate s'.P.length false ++ [false, false], s'.com.length + 1, ?_, ?_, by omega⟩
    · simp [merged, normCom, List.replicate_succ]
    · have := G_grow hq.2
      have := Nat.lt_two_pow_self (n := s.P.length)
      simp; omega
  · rfl
  · change (merged s').length = s.P.length + 3 + G s.P
    simp only [merged, normCom, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
    rw [h5, h6, hq.1.1]; simp

/-- At the first underflow of `C`, renaming retains at least the length of the
old `P` in new counter bits. The committed pairs form a valid new `P`. -/
theorem query_rn {s : St} (hq : QS s) (hC : s.C.length = 0) (hf : s.flag = false) :
    ∃ s'', IPath s s'' ∧ QS s'' ∧ s''.flag = true ∧
      s.C.length + s.P.length + 2 ≤ s''.C.length ∧ s''.C.head? = some true := by
  obtain ⟨s', h1, h2, h3, h4, h5, h6⟩ := countdown _ s rfl
  have hc : s'.C = [] := by rw [h4]; exact List.length_eq_zero_iff.mp hC
  let next : St := ⟨true, List.replicate (s'.P.length + 2) true, normCom s', []⟩
  have hq' : qend s' = some next := by
    unfold qend; rw [hc]; simp [h3, hf, next]
  have hs : istep s' = .next next s'.need := by
    unfold istep; simp [h2, hq']
  refine ⟨_, h1.trans (.step hs (.refl _)), ⟨⟨rfl, by simp [next]⟩, ?_⟩, rfl, ?_, ?_⟩
  · refine ⟨[], s'.com.length, by simp [next, normCom], Nat.zero_le _, ?_⟩
    have := G_grow hq.2
    have : 0 < 2 ^ s.P.length := by positivity
    omega
  · simp [next, hC, h5]
  · simp [next, List.head?_replicate]

/-- The initial state of the last query. -/
def Final (s : St) : Prop := IPath s0 s ∧ QS s ∧ s.flag = true ∧ s.C = []

theorem Final.interval {s : St} (h : Final s) {T : ℕ} (hT : IReach s0 T) :
    2 + 2 ^ s.P.length ≤ T ∧
    ∀ k, 2 ≤ k → k ≤ 2 ^ s.P.length → FEnd (T - k) s0 true := by
  obtain ⟨p, hq, hf, hc⟩ := h
  refine p.interval ?_ hT
  intro T' h'
  have ht := top_bit hq.2.last
  have hb := ofBits_lt s.P
  have hn : 1 ≤ s.P.length := by
    by_contra h
    rw [show s.P.length = 0 by omega] at ht hb
    simp at ht hb
    omega
  have hp : 2 ^ s.P.length = 2 * 2 ^ (s.P.length - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hcost := countdown_cost h'
  refine ⟨by omega, ?_⟩
  intro k hk hk'
  exact beep_short h' hf hc hk (by omega) (by omega)

theorem Final.cost {s : St} (h : Final s) {T : ℕ} (hT : IReach s0 T) :
    2 ^ s.P.length ≤ T := le_trans (Nat.le_add_left _ _) (h.interval hT).1

theorem Final.beep {s : St} (h : Final s) {T k : ℕ} (hT : IReach s0 T)
    (hk : 2 ≤ k) (hk' : k ≤ 2 ^ s.P.length) : FEnd (T - k) s0 true :=
  (h.interval hT).2 k hk hk'

end Sub
end BBB
