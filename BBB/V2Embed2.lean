import BBB.V2Embed1b

/-!
# V2, embedding layer 2: a 2-tag system as a cyclic tag system (Cook)

Designed by Claude (Anthropic) under Alon Yuval's direction.

2-tag': alphabet `{0, ..., n-1}`, productions `P`; a step on `a :: w` gives
`drop 1 (w ++ P a)` (read `a`, append its production, delete the next symbol); the system has
halted when the word is empty. Encoding: `a` as the one-hot block of length `n`; appendants
`e(P 0), ..., e(P (n-1))` followed by `n` empty ones. One tag step = `2n` CTS steps.
-/

namespace BBB
namespace V2

def onehot (n a : ℕ) : List Bool := (List.range n).map (fun i => decide (i = a))

def encw (n : ℕ) (w : List ℕ) : List Bool := w.flatMap (onehot n)

def appsOf (n : ℕ) (P : List (List ℕ)) : List (List Bool) :=
  (List.range n).map (fun a => encw n (P.getD a [])) ++ List.replicate n []

theorem appsOf_length (n : ℕ) (P : List (List ℕ)) : (appsOf n P).length = 2 * n := by
  simp [appsOf]; ring

def Tstep (P : List (List ℕ)) (w : List ℕ) : Option (List ℕ) :=
  match w with
  | [] => none
  | a :: w' => some ((w' ++ P.getD a []).drop 1)

def Trun (P : List (List ℕ)) (w : List ℕ) : ℕ → Option (List ℕ)
  | 0 => some w
  | k + 1 => (Trun P w k).bind (Tstep P)

/-- CTS run from an arbitrary configuration. -/
def runC (apps : List (List Bool)) : ℕ → ℕ × List Bool → Option (ℕ × List Bool)
  | 0, c => some c
  | k + 1, c => (CTSstep apps c).bind (runC apps k)

theorem runC_add (apps : List (List Bool)) : ∀ a b c,
    runC apps (a + b) c = (runC apps a c).bind (runC apps b)
  | 0, b, c => by simp [runC]
  | a + 1, b, c => by
    rw [show a + 1 + b = (a + b) + 1 by ring]
    simp only [runC, Option.bind_assoc]
    cases h : CTSstep apps c with
    | none => simp
    | some c' => simp [runC_add apps a b c']

theorem CTSrun_eq (apps : List (List Bool)) (w : List Bool) : ∀ k,
    CTSrun apps w k = runC apps k (0, w) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [CTSrun, ih, show k + 1 = k + 1 from rfl, runC_add apps k 1]
    cases runC apps k (0, w) with
    | none => rfl
    | some c => simp [runC]

/-- What reading the bits `bs` from pointer `p` appends. -/
def appd (apps : List (List Bool)) : ℕ → List Bool → List Bool
  | _, [] => []
  | p, x :: bs => (if x then apps.getD p [] else []) ++ appd apps (p + 1) bs

theorem runC_read (apps : List (List Bool)) : ∀ (bs : List Bool) (p : ℕ) (D : List Bool),
    p < apps.length → p + bs.length ≤ apps.length →
    runC apps bs.length (p, bs ++ D) = some ((p + bs.length) % apps.length, D ++ appd apps p bs)
  | [], p, D, hp, _ => by
    simp only [List.length_nil, runC, List.nil_append, add_zero, appd, List.append_nil,
      Nat.mod_eq_of_lt hp]
  | x :: bs, p, D, hp, h => by
    simp only [List.length_cons, runC, List.cons_append, CTSstep, Option.bind_some, appd]
    have hp1 : (p + 1) % apps.length < apps.length := Nat.mod_lt _ (by omega)
    by_cases hl : p + 1 < apps.length
    · rw [Nat.mod_eq_of_lt hl] at hp1 ⊢
      rw [List.append_assoc, runC_read apps bs (p + 1) _ hl (by simp at h; omega)]
      simp only [List.append_assoc, Option.some.injEq, Prod.mk.injEq, and_true]
      congr 1; ring
    · have hb : bs = [] := by
        simp at h; exact List.eq_nil_of_length_eq_zero (by omega)
      subst hb
      have hL : p + 1 = apps.length := by omega
      simp [runC, hL, appd]

/-- Bits `[q = a, q+1 = a, ..., q+m-1 = a]`. -/
def hotFrom (q m a : ℕ) : List Bool := (List.range m).map (fun i => decide (q + i = a))

theorem hotFrom_succ (q m a : ℕ) : hotFrom q (m + 1) a = decide (q = a) :: hotFrom (q + 1) m a := by
  simp only [hotFrom, List.range_succ_eq_map, List.map_cons, List.map_map, add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [show q + (i + 1) = q + 1 + i by omega]

theorem hotFrom_length (q m a : ℕ) : (hotFrom q m a).length = m := by simp [hotFrom]

theorem appd_hot (apps : List (List Bool)) : ∀ m q a,
    appd apps q (hotFrom q m a) = if q ≤ a ∧ a < q + m then apps.getD a [] else []
  | 0, q, a => by
    simp only [hotFrom, List.range_zero, List.map_nil, appd]
    rw [if_neg (by omega)]
  | m + 1, q, a => by
    rw [hotFrom_succ, appd, appd_hot apps m (q + 1) a]
    rcases Nat.lt_trichotomy q a with h | h | h
    · have hq : ¬ q = a := by omega
      simp only [hq, decide_false, Bool.false_eq_true, ite_false, List.nil_append]
      by_cases hc : q + 1 ≤ a ∧ a < q + 1 + m
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg (by omega)]
    · subst h
      simp only [decide_true, ite_true]
      rw [if_neg (by omega), if_pos (by omega), List.append_nil]
    · have hq : ¬ q = a := by omega
      simp only [hq, decide_false, Bool.false_eq_true, ite_false, List.nil_append]
      rw [if_neg (by omega), if_neg (by omega)]

theorem onehot_eq (n a : ℕ) : onehot n a = hotFrom 0 n a := by simp [onehot, hotFrom]

theorem appsOf_get_lo {n : ℕ} (P : List (List ℕ)) {a : ℕ} (ha : a < n) :
    (appsOf n P).getD a [] = encw n (P.getD a []) := by
  simp only [appsOf, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [ha])]
  simp [ha]

theorem appsOf_get_hi {n : ℕ} (P : List (List ℕ)) {a : ℕ} (ha : n ≤ a) :
    (appsOf n P).getD a [] = [] := by
  simp only [appsOf, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simpa using ha)]
  simp only [List.length_map, List.length_range, List.getElem?_replicate]
  split_ifs <;> simp

/-- Reading a block `hotFrom n n b` in the second half appends nothing. -/
theorem appd_hi {n : ℕ} (P : List (List ℕ)) (b : ℕ) :
    appd (appsOf n P) n (hotFrom n n b) = [] := by
  rw [appd_hot]
  split_ifs with h
  · exact appsOf_get_hi P h.1
  · rfl

theorem appd_empty (apps : List (List Bool)) : ∀ (bs : List Bool) (p : ℕ),
    (∀ i, p ≤ i → i < p + bs.length → apps.getD i [] = []) → appd apps p bs = []
  | [], _, _ => rfl
  | x :: bs, p, h => by
    simp only [appd, h p le_rfl (by simp), ite_self, List.nil_append]
    exact appd_empty apps bs (p + 1) (fun i h1 h2 => h i (by omega) (by simp at h2 ⊢; omega))

theorem encw_cons (n a : ℕ) (w : List ℕ) : encw n (a :: w) = onehot n a ++ encw n w := by
  simp [encw]

theorem encw_append (n : ℕ) (u v : List ℕ) : encw n (u ++ v) = encw n u ++ encw n v := by
  simp [encw]

theorem onehot_length (n a : ℕ) : (onehot n a).length = n := by simp [onehot]

section tag
variable {n : ℕ} (hn : 1 ≤ n) (P : List (List ℕ))
include hn

/-- First half of a tag step: read the block of `a` (pointer `0 .. n-1`). -/
theorem half1 {a : ℕ} (ha : a < n) (w : List ℕ) :
    runC (appsOf n P) n (0, encw n (a :: w)) = some (n, encw n (w ++ P.getD a [])) := by
  have := runC_read (appsOf n P) (onehot n a) 0 (encw n w) (by rw [appsOf_length]; omega)
    (by rw [onehot_length, appsOf_length]; omega)
  rw [onehot_length] at this
  rw [encw_cons, this, onehot_eq, appd_hot, if_pos (by omega), appsOf_get_lo P ha, encw_append,
    appsOf_length, zero_add, Nat.mod_eq_of_lt (by omega)]

/-- Second half: delete the block of the next symbol (pointer `n .. 2n-1`, empty appendants). -/
theorem half2 (b : ℕ) (w : List ℕ) :
    runC (appsOf n P) n (n, encw n (b :: w)) = some (0, encw n w) := by
  have := runC_read (appsOf n P) (onehot n b) n (encw n w) (by rw [appsOf_length]; omega)
    (by rw [onehot_length, appsOf_length]; omega)
  rw [onehot_length] at this
  rw [encw_cons, this, appd_empty _ _ _ (fun i h1 h2 => appsOf_get_hi P h1), List.append_nil,
    appsOf_length, show n + n = 2 * n by ring, Nat.mod_self]

end tag

def ValidW (n : ℕ) (w : List ℕ) : Prop := ∀ s ∈ w, s < n

section tagrun
variable {n : ℕ} (hn : 1 ≤ n) {P : List (List ℕ)} (hP : ∀ a < n, ValidW n (P.getD a []))
  {w : List ℕ} (hw : ValidW n w)
include hn hP hw

theorem Trun_valid : ∀ k u, Trun P w k = some u → ValidW n u
  | 0, u, h => by simp only [Trun, Option.some.injEq] at h; subst h; exact hw
  | k + 1, u, h => by
    simp only [Trun, Option.bind_eq_some_iff] at h
    obtain ⟨v, h1, h2⟩ := h
    have hv := Trun_valid k v h1
    cases v with
    | nil => simp [Tstep] at h2
    | cons b v =>
      simp only [Tstep, Option.some.injEq] at h2; subst h2
      intro s hs
      have hs' := List.mem_of_mem_drop hs
      rcases List.mem_append.mp hs' with h | h
      · exact hv s (by simp [h])
      · exact hP b (hv b (by simp)) s h

theorem Trun_sim : ∀ k a u, Trun P w k = some (a :: u) →
    runC (appsOf n P) (2 * n * k) (0, encw n w) = some (0, encw n (a :: u))
  | 0, a, u, h => by simp only [Trun, Option.some.injEq] at h; subst h; simp [runC]
  | k + 1, a, u, h => by
    simp only [Trun, Option.bind_eq_some_iff] at h
    obtain ⟨v, h1, h2⟩ := h
    cases v with
    | nil => simp [Tstep] at h2
    | cons b v =>
      simp only [Tstep, Option.some.injEq] at h2
      have hb : b < n := Trun_valid hn hP hw k (b :: v) h1 b (by simp)
      have hIH := Trun_sim k b v h1
      obtain ⟨c, hc⟩ : ∃ c, v ++ P.getD b [] = c :: a :: u := by
        cases hvp : v ++ P.getD b [] with
        | nil => rw [hvp] at h2; simp at h2
        | cons c r => rw [hvp] at h2; simp at h2; exact ⟨c, by rw [h2]⟩
      rw [show 2 * n * (k + 1) = 2 * n * k + n + n by ring, runC_add, runC_add, hIH,
        Option.bind_some, half1 hn P hb, Option.bind_some, hc, half2 hn P]

/-- **Layer 2.** If the tag system's word is empty after `k` steps, the CTS has empty data
after some `K ≥ k` steps. -/
theorem CTS_of_tag {k : ℕ} (h : Trun P w k = some []) :
    ∃ K j, k ≤ K ∧ CTSrun (appsOf n P) (encw n w) K = some (j, []) := by
  rcases k with _ | k
  · simp only [Trun, Option.some.injEq] at h; subst h
    exact ⟨0, 0, le_rfl, by simp [CTSrun, encw]⟩
  · simp only [Trun, Option.bind_eq_some_iff] at h
    obtain ⟨v, h1, h2⟩ := h
    cases v with
    | nil => simp [Tstep] at h2
    | cons b v =>
      simp only [Tstep, Option.some.injEq] at h2
      have hb : b < n := Trun_valid hn hP hw k (b :: v) h1 b (by simp)
      have hIH := Trun_sim hn hP hw k b v h1
      cases hvp : v ++ P.getD b [] with
      | nil =>
        refine ⟨2 * n * k + n, n, by nlinarith, ?_⟩
        rw [CTSrun_eq, runC_add, hIH, Option.bind_some, half1 hn P hb, hvp]; rfl
      | cons c r =>
        rw [hvp] at h2
        have hr : r = [] := by simpa using h2
        subst hr
        refine ⟨2 * n * k + n + n, 0, by nlinarith, ?_⟩
        rw [CTSrun_eq, runC_add, runC_add, hIH, Option.bind_some, half1 hn P hb,
          Option.bind_some, hvp, half2 hn P]; rfl

end tagrun

end V2
end BBB
