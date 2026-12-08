import BBB.V2Family

/-!
# V2, embedding layer 1a: the numeric guest runs a "G-machine"

Designed by Claude (Anthropic) under Alon Yuval's direction.

A G-machine is a list of appendants `βs` (lists of bits). State: index `i`, queue `Q`, bit `b`.
Step: append `β_i` if `b`, then pop the front of the queue into `b` (halt if it is empty) and
move to `i + 1` (cyclically). Initially `i = 0`, `Q = []`, `b = true`. The code of `βs` lists
the appendants as tokens (`0 c` per bit, `1` at the end of each appendant), least significant
bit first. We show: the guest with that code does exactly this, one G-step per appendant read.
-/

namespace BBB
namespace V2

/-! ## Bits -/

def ofBits : List Bool → ℕ
  | [] => 0
  | c :: l => (if c then 1 else 0) + 2 * ofBits l

@[simp] theorem ofBits_nil : ofBits [] = 0 := rfl
@[simp] theorem ofBits_cons (c : Bool) (l : List Bool) :
    ofBits (c :: l) = (if c then 1 else 0) + 2 * ofBits l := rfl

theorem ofBits_cons_mod (c : Bool) (l : List Bool) : ofBits (c :: l) % 2 = if c then 1 else 0 := by
  cases c <;> simp <;> omega

theorem ofBits_cons_div (c : Bool) (l : List Bool) : ofBits (c :: l) / 2 = ofBits l := by
  cases c <;> simp <;> omega

theorem ofBits_append_single (l : List Bool) (c : Bool) :
    ofBits (l ++ [c]) = ofBits l + (if c then 1 else 0) * 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons d l ih => simp only [List.cons_append, ofBits_cons, ih, List.length_cons, pow_succ]; ring

theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons c l ih => simp only [ofBits_cons, List.length_cons, pow_succ]; cases c <;> simp <;> omega

theorem ofBits_eq_zero_iff (l : List Bool) : ofBits l = 0 ↔ ∀ c ∈ l, c = false := by
  induction l with
  | nil => simp
  | cons c l ih => cases c <;> simp [ih] <;> omega

/-! ## Tokens and codes -/

/-- Tokens of one appendant: `0 c` per bit, then the end mark `1`. -/
def tokB (β : List Bool) : List Bool := β.flatMap (fun c => [false, c]) ++ [true]

def toks (βs : List (List Bool)) : List Bool := βs.flatMap tokB

def codeOf (βs : List (List Bool)) : ℕ := ofBits (toks βs)

theorem toks_cons (β : List Bool) (βs : List (List Bool)) : toks (β :: βs) = tokB β ++ toks βs := by
  simp [toks]

theorem toks_ne_zero {βs : List (List Bool)} (h : βs ≠ []) : ofBits (toks βs) ≠ 0 := by
  obtain ⟨β, βs', rfl⟩ := List.exists_cons_of_ne_nil h
  intro h0
  rw [ofBits_eq_zero_iff, toks_cons] at h0
  have := h0 true (by simp [tokB])
  simp at this

/-! ## Numeric microsteps on tokens -/

def bnat (b : Bool) : ℕ := if b then 1 else 0

/-- Guest state for: stream `S`, queue `Q`, bit `bb`, counter `c`, maximum `x`. -/
def enc (S Q : List Bool) (bb : Bool) (c x : ℕ) : GS := ⟨ofBits S, ofBits Q, 2 ^ Q.length, bnat bb, c, x⟩

/-- A symbol token `0 c`. -/
theorem mu_sym (m : ℕ) (c : Bool) (S Q : List Bool) (bb : Bool) (n x : ℕ) :
    mu m (enc (false :: c :: S) Q bb n x) = enc S (Q ++ if bb then [c] else []) bb (n + 1) x := by
  unfold mu enc bnat
  simp only [ofBits_cons_mod, Bool.false_eq_true, ite_false, ite_true, ofBits_cons_div]
  cases bb
  · simp
  · simp [ofBits_append_single, pow_succ, mul_comm]

/-- The symbols of one appendant. -/
theorem mu_syms (m : ℕ) (β S Q : List Bool) (bb : Bool) (n x : ℕ) :
    (mu m)^[β.length] (enc (β.flatMap (fun c => [false, c]) ++ S) Q bb n x) =
      enc S (Q ++ if bb then β else []) bb (n + β.length) x := by
  induction β generalizing Q n with
  | nil => cases bb <;> simp
  | cons c β ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rw [mu_sym, ih]
    cases bb <;> simp <;> congr 1 <;> omega

/-- The end mark: empty queue -> halt (`P := 0`); else pop the front into `b`, and wrap the
stream to the code `m` if it is exhausted. -/
theorem mu_end (m : ℕ) (S Q : List Bool) (bb : Bool) (n x : ℕ) :
    mu m (enc (true :: S) Q bb n x) =
      match Q with
      | [] => ⟨0, 0, 0, 0, 0, max x (n + 1)⟩
      | c :: Q' => ⟨if ofBits S = 0 then m else ofBits S, ofBits Q', 2 ^ Q'.length, bnat c, n + 1, x⟩ := by
  unfold mu enc
  simp only [ofBits_cons_mod, ite_true, ofBits_cons_div, one_ne_zero, ite_false]
  cases Q with
  | nil => simp
  | cons c Q' =>
    have h1 : (2 : ℕ) ^ (c :: Q').length ≠ 1 := by
      simp only [List.length_cons, pow_succ]; have := Nat.one_le_two_pow (n := Q'.length); omega
    simp only [h1, ite_false, ofBits_cons_div, ofBits_cons_mod, List.length_cons, pow_succ,
      GS.mk.injEq, true_and, bnat]
    cases c <;> simp

/-! ## The G-machine -/

/-- One G-step from appendant `i` with queue `Q` and bit `bb`. -/
def Gstep (βs : List (List Bool)) (i : ℕ) (Q : List Bool) (bb : Bool) :
    Option (ℕ × List Bool × Bool) :=
  match Q ++ (if bb then βs.getD i [] else []) with
  | [] => none
  | c :: Q' => some ((i + 1) % βs.length, Q', c)

theorem toks_drop {βs : List (List Bool)} {i : ℕ} (hi : i < βs.length) :
    toks (βs.drop i) = tokB (βs.getD i []) ++ toks (βs.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, toks_cons]
  simp [List.getElem?_eq_getElem hi]

/-- **One appendant = one G-step.** -/
theorem Gsim {βs : List (List Bool)} {i : ℕ} (hi : i < βs.length) (Q : List Bool) (bb : Bool)
    (n x : ℕ) :
    (mu (codeOf βs))^[(βs.getD i []).length + 1] (enc (toks (βs.drop i)) Q bb n x) =
      match Gstep βs i Q bb with
      | none => ⟨0, 0, 0, 0, 0, max x (n + (βs.getD i []).length + 1)⟩
      | some (i', Q', c) => enc (toks (βs.drop i')) Q' c (n + (βs.getD i []).length + 1) x := by
  rw [Function.iterate_succ_apply', toks_drop hi]
  simp only [tokB, List.append_assoc, List.singleton_append]
  rw [mu_syms, mu_end]
  unfold Gstep
  generalize hQ : Q ++ (if bb then βs.getD i [] else []) = Q'
  cases Q' with
  | nil => simp [add_assoc]
  | cons c Q' =>
    simp only [enc]
    by_cases hlast : i + 1 = βs.length
    · have hd : βs.drop (i + 1) = [] := by simp [hlast]
      have hmod : (i + 1) % βs.length = 0 := by rw [hlast, Nat.mod_self]
      simp only [hd, toks, List.flatMap_nil, ofBits_nil, ite_true, hmod, List.drop_zero, codeOf,
        GS.mk.injEq, and_true, true_and]
    · have hlt : i + 1 < βs.length := by omega
      have hmod : (i + 1) % βs.length = i + 1 := Nat.mod_eq_of_lt hlt
      have hne : ofBits (toks (βs.drop (i + 1))) ≠ 0 :=
        toks_ne_zero (by simp; omega)
      simp only [hne, ite_false, hmod, GS.mk.injEq, and_true, true_and]

/-- The G-machine run: configuration after `k` steps (`none` = halted). -/
def Grun (βs : List (List Bool)) : ℕ → Option (ℕ × List Bool × Bool)
  | 0 => some (0, [], true)
  | k + 1 => (Grun βs k).bind fun c => Gstep βs c.1 c.2.1 c.2.2

theorem Gstep_idx {βs : List (List Bool)} (hne : βs ≠ []) {i : ℕ} {Q : List Bool} {bb : Bool}
    {c : ℕ × List Bool × Bool} (h : Gstep βs i Q bb = some c) : c.1 < βs.length := by
  unfold Gstep at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    exact Nat.mod_lt _ (List.length_pos_iff.mpr hne)

theorem Grun_idx {βs : List (List Bool)} (hne : βs ≠ []) : ∀ k c, Grun βs k = some c →
    c.1 < βs.length
  | 0, c, h => by simp only [Grun, Option.some.injEq] at h; subst h; exact List.length_pos_iff.mpr hne
  | k + 1, c, h => by
    simp only [Grun, Option.bind_eq_some_iff] at h
    obtain ⟨c', _, h2⟩ := h
    exact Gstep_idx hne h2

/-- **Simulation.** While the G-machine runs, the guest sits at the start of the current
appendant after at least `k` microsteps (and has not halted). -/
theorem Grun_sim {βs : List (List Bool)} (hne : βs ≠ []) : ∀ k c, Grun βs k = some c →
    ∃ n, k ≤ n ∧ gst (codeOf βs) n = enc (toks (βs.drop c.1)) c.2.1 c.2.2 n 0
  | 0, c, h => by
    simp only [Grun, Option.some.injEq] at h; subst h
    exact ⟨0, le_rfl, by simp [gst, g0, enc, codeOf, bnat]⟩
  | k + 1, c, h => by
    simp only [Grun, Option.bind_eq_some_iff] at h
    obtain ⟨c', h1, h2⟩ := h
    obtain ⟨n, hn, hg⟩ := Grun_sim hne k c' h1
    have hi := Grun_idx hne k c' h1
    refine ⟨n + ((βs.getD c'.1 []).length + 1), by omega, ?_⟩
    rw [gst_add, hg, Gsim hi, h2]
    simp only [add_assoc]

/-- **Layer 1a.** If the G-machine halts at step `k + 1`, the guest with code `codeOf βs`
halts, and its halting time is at least `k + 1`. -/
theorem guest_halts {βs : List (List Bool)} (hne : βs ≠ []) {k : ℕ} {c : ℕ × List Bool × Bool}
    (hk : Grun βs k = some c) (hh : Gstep βs c.1 c.2.1 c.2.2 = none) :
    (∃ i, HaltsBy (codeOf βs) i) ∧ k + 1 ≤ ht (codeOf βs) := by
  obtain ⟨n, hn, hg⟩ := Grun_sim hne k c hk
  have hi := Grun_idx hne k c hk
  have hH : HaltsBy (codeOf βs) (n + ((βs.getD c.1 []).length + 1)) := by
    unfold HaltsBy
    rw [gst_add, hg, Gsim hi, hh]
  have hnot : ¬ HaltsBy (codeOf βs) n := by
    unfold HaltsBy; rw [hg]; simp [enc]
  refine ⟨⟨_, hH⟩, ?_⟩
  by_contra hlt
  have hex : ∃ i, HaltsBy (codeOf βs) i := ⟨_, hH⟩
  exact hnot (haltsBy_mono (haltAt_ht hex).2.2 (by omega))

end V2
end BBB
