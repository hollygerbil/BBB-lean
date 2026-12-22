import BBB.V2Dom

/-!
# A one-bit cyclic tag guest and its dominance lemma

A zero deletes the front. A one acts only if the front is one. It keeps the
front, complements every bit in the tail and appends the parity of the old
tail length (one for odd). Thus the scan to the end of the queue needs
only a parity bit and can always start in the same state.

Two consecutive active commands restore the old tail and leave two copies
of the same bit. That bit is one for an even starting tail length. Our
compiler emits commands in slots of the form 1^n 0, with n even. At slot
boundaries each deletion toggles the parity of the tail length, so successive
slots alternate between outputting ones and zeros.

To encode a G-machine with appendants of length at most B we expand each
data bit to 4B copies and two zeros. Each copied bit controls one slot.
Two slots can write an even run of either bit, so four slots suffice for
one expanded bit. The last two zeros absorb a boundary between blocks,
including the initialization sequence when the guest wraps.
-/

namespace BBB
namespace Sub

open V2

/-- Guest state: program position, data (front first), appends so far. -/
structure BS where
  pc : ℕ
  D : List Bool
  app : ℕ
deriving DecidableEq

/-- Next program position (wrap at the end). -/
def nx (p : List Bool) (q : ℕ) : ℕ := if q < p.length then q else 0

def decBit (d : ℕ) : Bool := decide (d % 2 = 0)

/-- Command `0` deletes the front. Command `1` conditionally appends. -/
def bstep (p : List Bool) (s : BS) : Option BS :=
  match p.getD s.pc false, s.D with
  | false, _ :: d :: D => some ⟨nx p (s.pc + 1), d :: D, s.app⟩
  | false, _ => none
  | true, b :: D =>
      if b then some ⟨nx p (s.pc + 1), b :: (D.map Bool.not ++ [!decBit D.length]), s.app + 1⟩
      else some ⟨nx p (s.pc + 1), b :: D, s.app⟩
  | true, [] => none

/-- `n` guest commands from `s`. -/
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

namespace Parity

def ones (n : ℕ) : List Bool := List.replicate n true

def slot (n : ℕ) : List Bool := ones n ++ [false]

theorem nx_add {p : List Bool} {pc : ℕ} (h : p.drop pc ≠ []) : nx p pc = pc := by
  unfold nx
  apply ite_eq_left
  by_contra h'
  exact h (List.drop_eq_nil_of_le (by omega))

theorem decBit_succ (k : ℕ) : decBit (k + 1) = !decBit k := by
  apply Bool.eq_iff_iff.mpr
  simp [decBit]
  omega

/-- Complementing the tail twice restores it. The first new bit is
complemented by the second step and then agrees with the second new bit. -/
theorem twice (Q : List Bool) :
    (Q.map Bool.not ++ [!decBit Q.length]).map Bool.not ++
      [!decBit (Q.map Bool.not ++ [!decBit Q.length]).length] =
    Q ++ [decBit Q.length, decBit Q.length] := by
  simp [decBit_succ, List.map_map, Function.comp_def]

theorem scans (p : List Bool) : ∀ (n pc : ℕ) (R Q : List Bool) (b : Bool) (a : ℕ),
    n % 2 = 0 → R ≠ [] → p.drop pc = ones n ++ R →
    bRun p n ⟨pc, b :: Q, a⟩ =
      some ⟨pc + n, b :: (Q ++ if b then List.replicate n (decBit Q.length) else []),
        a + if b then n else 0⟩
  | 0, _, _, _, _, _, _, _, _ => by simp [bRun]
  | 1, _, _, _, _, _, h, _, _ => by contradiction
  | n + 2, pc, R, Q, b, a, hn, hR, h => by
    rw [show ones (n + 2) = true :: true :: ones n from by
      simp only [ones, List.replicate_succ], List.cons_append, List.cons_append] at h
    obtain ⟨h1, h2, -⟩ := drop_cons h
    obtain ⟨h3, h4, -⟩ := drop_cons h2
    have hx : nx p (pc + 1) = pc + 1 := nx_add (by rw [h2]; simp)
    have hy : nx p (pc + 1 + 1) = pc + 1 + 1 := nx_add (by rw [h4]; simp [hR])
    rw [show n + 2 = 2 + n by omega, bRun_add, show (2 : ℕ) = 1 + 1 by rfl,
      bRun_add, bRun_one]
    cases b
    · simp only [bstep, h1, hx, h3, hy, Bool.false_eq_true, ite_false, Option.bind_some,
        bRun_one]
      rw [scans p n _ _ _ _ _ (by omega) hR h4]
      simp [Nat.add_assoc, Nat.add_comm 2]
    · have ih := scans p n (pc + 1 + 1) R (Q ++ [decBit Q.length, decBit Q.length])
        true (a + 1 + 1) (by omega) hR h4
      simp only [List.length_append, List.length_cons, List.length_nil, decBit_succ,
        Bool.not_not, ite_true] at ih
      simp only [bstep, h1, hx, h3, hy, ite_true, Option.bind_some, bRun_one, twice]
      rw [ih]
      simp [List.replicate_succ, Nat.add_assoc, Nat.add_comm 2]

/-- `Writes t k x y` describes k slots whose first output symbol is t.
Their code is x and their concatenated output on k active inputs is y. -/
inductive Writes : Bool → ℕ → List Bool → List Bool → Prop
  | nil : Writes false 0 [] []
  | cons {t k x y} (n : ℕ) (hn : n % 2 = 0) : Writes (!t) k x y →
      Writes t (k + 1) (slot n ++ x) (List.replicate n t ++ y)

theorem Writes.run {t k x y} (h : Writes t k x y) (p : List Bool) (R : List Bool)
    (hr : R ≠ []) (b : Bool) (d : Bool) (Q : List Bool) :
    ∀ pc a, p.drop pc = x ++ R → decBit (k + Q.length) = t →
    bRun p x.length ⟨pc, List.replicate k b ++ d :: Q, a⟩ =
      some ⟨pc + x.length, d :: (Q ++ if b then y else []), a + if b then y.length else 0⟩ := by
  induction h generalizing Q with
  | nil => intros; simp [bRun]
  | @cons t k x y n hn hx ih =>
    intro pc a hd ht
    rw [List.append_assoc, slot, List.append_assoc] at hd
    have hs := scans p n pc (false :: (x ++ R)) (List.replicate k b ++ d :: Q) b a hn (by simp) hd
    simp only [List.length_append, List.length_replicate, List.length_cons,
      show k + (Q.length + 1) = k + 1 + Q.length by omega, ht] at hs
    have hd' : p.drop (pc + n) = false :: (x ++ R) := by
      rw [← List.drop_drop, hd, show n = (ones n).length by simp [ones]]
      simp [ones]
    obtain ⟨h1, h2, -⟩ := drop_cons hd'
    have he' : nx p (pc + n + 1) = pc + n + 1 := nx_add (by rw [h2]; simp [hr])
    rw [List.length_append, show (slot n).length = n + 1 by simp [slot, ones],
      List.replicate_succ, List.cons_append, bRun_add, bRun_add, hs, Option.bind_some, bRun_one,
      List.append_assoc, List.cons_append]
    generalize hT : (if b then List.replicate n t else []) = T
    have hd2 : bstep p ⟨pc + n, b :: (List.replicate k b ++ d :: (Q ++ T)),
        a + if b then n else 0⟩ = some ⟨pc + n + 1, List.replicate k b ++ d :: (Q ++ T),
          a + if b then n else 0⟩ := by
      cases k <;> simp only [bstep, h1, List.replicate_zero, List.nil_append, List.cons_append,
        he', List.replicate_succ]
    have hlen : T.length = if b then n else 0 := by rw [← hT]; cases b <;> simp
    have hbit : decBit (k + (Q ++ T).length) = !t := by
      rw [← ht, List.length_append, hlen]
      apply Bool.eq_iff_iff.mpr
      cases b <;> simp [decBit] <;> omega
    rw [hd2, Option.bind_some,
      ih (Q ++ T) _ _ h2 hbit, ← hT]
    cases b <;> simp [List.append_assoc, Nat.add_assoc]

def pair (n : ℕ) (v : Bool) : List Bool :=
  slot (if v then 0 else n) ++ slot (if v then n else 0)

theorem Writes.pair {k x y} (h : Writes false k x y) (n : ℕ) (v : Bool) (hn : n % 2 = 0) :
    Writes false (k + 2) (Parity.pair n v ++ x) (List.replicate n v ++ y) := by
  cases v
  · simpa [Parity.pair] using
      (Writes.cons (t := false) n hn (Writes.cons (t := true) 0 rfl h))
  · simpa [Parity.pair] using
      (Writes.cons (t := false) 0 rfl (Writes.cons (t := true) n hn h))

def expand (L : ℕ) (D : List Bool) : List Bool :=
  D.flatMap fun b => List.replicate L b ++ [false, false]

/-- Encode up to k output bits with four slots per bit.
Unused slots still perform one deletion each. -/
def body (L : ℕ) : ℕ → List Bool → List Bool
  | 0, _ => []
  | k + 1, [] => pair 0 false ++ (pair 0 false ++ body L k [])
  | k + 1, b :: β => pair L b ++ (pair 2 false ++ body L k β)

theorem body_writes (L : ℕ) (hL : L % 2 = 0) : ∀ k β, β.length ≤ k →
    Writes false (4 * k) (body L k β) (expand L β)
  | 0, [], _ => by simpa [body, expand] using Writes.nil
  | 0, _ :: _, h => by simp at h
  | k + 1, [], _ => by
    simpa [body, Nat.mul_succ] using
      ((body_writes L hL k [] (by simp)).pair 0 false rfl).pair 0 false rfl
  | k + 1, b :: β, h => by
    simpa [body, expand, Nat.mul_succ, List.replicate_succ] using
      ((body_writes L hL k β (by simpa using h)).pair 2 false rfl).pair L b hL

@[simp] theorem pair_length (n : ℕ) (b : Bool) : (pair n b).length = n + 2 := by
  cases b <;> simp [pair, slot, ones]

theorem body_len (L k : ℕ) (β : List Bool) :
    (body L k β).length ≤ k * (L + 6) := by
  induction k generalizing β with
  | zero => simp [body]
  | succ k ih =>
    cases β with
    | nil => have := ih []; simp [body, Nat.succ_mul]; omega
    | cons b β => have := ih β; simp [body, Nat.succ_mul]; omega

variable (B : ℕ)
def block (β : List Bool) := false :: (body (4 * B) B β ++ [false])
def blocks (βs : List (List Bool)) := βs.flatMap (block B)
def prog (βs : List (List Bool)) :=
  ones (4 * B + 2) ++ blocks B βs
def off (βs : List (List Bool)) (i : ℕ) := 4 * B + 2 + (blocks B (βs.take i)).length + 1

@[simp] theorem blocks_nil : blocks B [] = [] := rfl
@[simp] theorem blocks_cons (β : List Bool) (βs : List (List Bool)) :
    blocks B (β :: βs) = block B β ++ blocks B βs := rfl
theorem blocks_len (βs : List (List Bool)) :
    (blocks B βs).length ≤ βs.length * (B * (4 * B + 6) + 2) := by
  induction βs with
  | nil => simp
  | cons b bs ih =>
    have := body_len (4 * B) B b
    rw [blocks_cons, block, List.length_append, List.length_cons, List.length_append,
      List.length_cons, List.length_cons, List.length_nil, Nat.succ_mul bs.length]
    omega

theorem drop_off {βs : List (List Bool)} {i : ℕ} (hi : i < βs.length) :
    (prog B βs).drop (off B βs i) =
      body (4 * B) B (βs.getD i []) ++ (false :: blocks B (βs.drop (i + 1))) := by
  have he : blocks B βs =
      blocks B (βs.take i) ++ block B (βs.getD i []) ++ blocks B (βs.drop (i + 1)) := by
    have hm := List.take_append_drop i βs
    rw [List.drop_eq_getElem_cons hi] at hm
    conv_lhs => rw [← hm]
    rw [List.getD_eq_getElem _ _ hi]
    simp only [blocks, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  unfold prog off
  rw [he]
  simp only [block, List.append_assoc, List.cons_append, List.nil_append]
  rw [← List.drop_drop, ← List.drop_drop]
  conv_lhs => enter [2,2,1]; rw [show 4 * B + 2 = (ones (4 * B + 2)).length by simp [ones]]
  rw [List.drop_left, List.drop_left]; rfl

theorem off_succ {βs : List (List Bool)} {i : ℕ} (hi : i < βs.length) :
    off B βs i + (body (4 * B) B (βs.getD i [])).length + 1 + 1 = off B βs (i + 1) := by
  unfold off blocks
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]
  simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, block, List.length_append, List.length_cons, List.length_nil]
  omega

def At (p : List Bool) (pc : ℕ) (D : List Bool) (a : ℕ) : Prop :=
  ∃ n, bN p n = some ⟨pc, D, a⟩

theorem At.run {p pc D a} (h : At p pc D a)
    {n pc' D' a'} (hr : bRun p n ⟨pc, D, a⟩ = some ⟨pc', D', a'⟩) : At p pc' D' a' := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m + n, ?_⟩
  rw [bN, bRun_add, ← bN, hm, Option.bind_some]
  exact hr

def Result (p : List Bool) (pc : ℕ) (D : List Bool) (a : ℕ) : Prop :=
  (D = [] → HaltsWith p a) ∧ (D ≠ [] → At p pc D a)

theorem At.pop {p pc b D a} (h : At p pc (b :: D) a)
    {R : List Bool} (hd : p.drop pc = false :: R) :
    Result p (nx p (pc + 1)) D a := by
  obtain ⟨h1, h2, -⟩ := drop_cons hd
  constructor
  · rintro rfl
    obtain ⟨m, hm⟩ := h
    exact ⟨m, _, hm, by simp only [bstep, h1], rfl⟩
  · cases D with
    | nil => simp
    | cons d D =>
      intro _
      exact h.run (n := 1) (by rw [bRun_one]; simp only [bstep, h1])

theorem init_drop {βs : List (List Bool)} (hn : βs ≠ []) :
    ∃ R, (prog B βs).drop (4 * B + 2) = false :: R ∧ R ≠ [] := by
  cases βs with
  | nil => contradiction
  | cons β βs =>
    unfold prog
    have h : (prog B (β :: βs)).drop (4 * B + 2) = blocks B (β :: βs) :=
      by unfold prog; rw [show 4 * B + 2 = (ones (4 * B + 2)).length by simp [ones]]; simp [ones]
    exact ⟨_, h, by simp⟩

theorem blocks_ne {βs : List (List Bool)} (hn : βs ≠ []) : blocks B βs ≠ [] := by
  cases βs with
  | nil => contradiction
  | cons β βs => simp [block]

/-- Insert inactive commands just before the last bit. This lets a compiled
program occupy any sufficiently long counter word. -/
def pad (t : ℕ) : List Bool → List Bool
  | [] => []
  | [b] => ones t ++ [b]
  | b :: c :: xs => b :: pad t (c :: xs)

theorem pad_cons (t : ℕ) {xs : List Bool} (hn : xs ≠ []) (b : Bool) :
    pad t (b :: xs) = b :: pad t xs := by
  cases xs with
  | nil => contradiction
  | cons x xs => rfl

@[simp] theorem pad_zero : ∀ xs, pad 0 xs = xs
  | [] => rfl
  | [b] => rfl
  | b :: c :: xs => by rw [pad, pad_zero (c :: xs)]

theorem pad_ne (t : ℕ) {xs : List Bool} (hn : xs ≠ []) : pad t xs ≠ [] := by
  rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · contradiction
  · simp [pad]
  · simp [pad]

theorem pad_append (t : ℕ) {ys : List Bool} (hy : ys ≠ []) (xs : List Bool) :
    pad t (xs ++ ys) = xs ++ pad t ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, pad_cons _ (by simp [hy]), ih]; rfl

theorem pad_drop (t : ℕ) {R : List Bool} (hr : R ≠ []) : ∀ {p : List Bool} {pc : ℕ},
    p.drop pc = R → (pad t p).drop pc = pad t R
  | p, 0, h => by simpa using congrArg (pad t) h
  | [], _ + 1, h => by exact False.elim (hr (by simpa using h))
  | x :: p, pc + 1, h => by
    rw [List.drop_succ_cons] at h
    have hp : p ≠ [] := by rintro rfl; exact hr (by simpa using h)
    rw [pad_cons _ hp, List.drop_succ_cons]
    exact pad_drop t hr h

/-- A zero front ignores a run of one commands of either parity. -/
theorem idle {p R D : List Bool} {a : ℕ} (hr : R ≠ []) : ∀ t pc,
    p.drop pc = ones t ++ R → At p pc (false :: D) a → At p (pc + t) (false :: D) a
  | 0, _, _, h => h
  | t + 1, pc, hd, h => by
    rw [show ones (t + 1) = true :: ones t from List.replicate_succ, List.cons_append] at hd
    obtain ⟨h1, h2, -⟩ := drop_cons hd
    have h3 : nx p (pc + 1) = pc + 1 := nx_add (by rw [h2]; simp [hr])
    rw [show pc + (t + 1) = pc + 1 + t by omega]
    exact idle hr _ _ h2 (h.run (n := 1) (by
      rw [bRun_one]
      simp only [bstep, h1, h3, Bool.false_eq_true, ite_false]))

variable (t : ℕ)

theorem pad_init {βs : List (List Bool)} (hn : βs ≠ []) :
    ∃ R, (pad t (prog B βs)).drop (4 * B + 2) = false :: R ∧ R ≠ [] := by
  obtain ⟨R, hd, hr⟩ := init_drop B hn
  exact ⟨pad t R, by rw [pad_drop t (by simp) hd, pad_cons _ hr], pad_ne t hr⟩

/-- After an even number of appends starting from the seed, the
whole queue consists of ones. The first delete removes the seed. -/
theorem start_pad {βs : List (List Bool)} (hn : βs ≠ []) :
    At (pad t (prog B βs)) (off B βs 0) (List.replicate (4 * B + 2) true) (4 * B + 2) := by
  have h0 : At (pad t (prog B βs)) 0 [true] 0 := ⟨0,rfl⟩
  have h1 := h0.run (scans (pad t (prog B βs)) (4 * B + 2) 0 (pad t (blocks B βs)) []
    true 0 (by omega) (pad_ne _ (blocks_ne B hn)) (pad_append _ (blocks_ne B hn) _))
  simp only [show decBit ([] : List Bool).length = true by decide, ite_true,
    List.nil_append, zero_add] at h1
  obtain ⟨R,hd,hr⟩ := pad_init B t hn
  have hn' : nx (pad t (prog B βs)) (4 * B + 2 + 1) = 4 * B + 2 + 1 :=
    nx_add (by rw [(drop_cons hd).2.1]; exact hr)
  simpa [hn', off] using (h1.pop hd).2 (by simp)

theorem wrap_pad {βs : List (List Bool)} (hn : βs ≠ []) {D : List Bool} {a : ℕ}
    (h : At (pad t (prog B βs)) 0 (false :: D) a) :
    Result (pad t (prog B βs)) (off B βs 0) D a := by
  have h1 := h.run (scans (pad t (prog B βs)) (4 * B + 2) 0 (pad t (blocks B βs)) D
    false a (by omega) (pad_ne _ (blocks_ne B hn)) (pad_append _ (blocks_ne B hn) _))
  simp only [Bool.false_eq_true, ite_false, List.append_nil, zero_add, Nat.add_zero] at h1
  obtain ⟨R, hd, hr⟩ := pad_init B t hn
  have hn' : nx (pad t (prog B βs)) (4 * B + 2 + 1) = 4 * B + 2 + 1 :=
    nx_add (by rw [(drop_cons hd).2.1]; exact hr)
  simpa [hn', off] using h1.pop hd

theorem start {βs : List (List Bool)} (hn : βs ≠ []) :
    At (prog B βs) (off B βs 0) (List.replicate (4 * B + 2) true) (4 * B + 2) := by
  simpa using start_pad B 0 hn

theorem wrap {βs : List (List Bool)} (hn : βs ≠ []) {D : List Bool} {a : ℕ}
    (h : At (prog B βs) 0 (false :: D) a) :
    Result (prog B βs) (off B βs 0) D a := by
  simpa using wrap_pad B 0 hn (D := D) (a := a) (by simpa)

/-- Remove the last padding bit. Between blocks this is one delete.
At the wrap we cross the initial prefix with an inactive padding bit. -/
theorem finish {βs : List (List Bool)} {i : ℕ} (hi : i < βs.length) {pc a : ℕ}
    {g : Bool} {D : List Bool}
    (hg : i + 1 = βs.length → g = false) (h : At (prog B βs) (nx (prog B βs) pc) (g :: D) a)
    (hd : (prog B βs).drop pc = blocks B (βs.drop (i + 1)))
    (he : pc + 1 = off B βs (i + 1)) :
    Result (prog B βs) (off B βs ((i + 1) % βs.length)) D a := by
  by_cases hlt : i + 1 < βs.length
  · rw [Nat.mod_eq_of_lt hlt, ← he]
    rw [List.drop_eq_getElem_cons hlt, blocks_cons, block, List.cons_append] at hd
    have h1 : nx (prog B βs) pc = pc := nx_add (by rw [hd]; simp)
    rw [h1] at h
    have h2 : nx (prog B βs) (pc + 1) = pc + 1 :=
      nx_add (by rw [(drop_cons hd).2.1]; simp)
    simpa only [h2] using h.pop hd
  · have hi' : i + 1 = βs.length := by omega
    rw [hi', Nat.mod_self]
    rw [hg hi'] at h
    rw [hi', List.drop_length, blocks_nil] at hd
    have h1 : nx (prog B βs) pc = 0 := by
      have := congrArg List.length hd
      simp only [List.length_drop, List.length_nil] at this
      unfold nx
      split <;> omega
    rw [h1] at h
    exact wrap B (by rintro rfl; simp at hi) h

def data (L : ℕ) (b g : Bool) (Q : List Bool) :=
  List.replicate L b ++ g :: g :: expand L Q

@[simp] theorem expand_append (L : ℕ) (D E : List Bool) :
    expand L (D ++ E) = expand L D ++ expand L E := by simp [expand]

@[simp] theorem expand_cons (L : ℕ) (b : Bool) (Q : List Bool) :
    expand L (b :: Q) = data L b false Q := by simp [expand,data]

@[simp] theorem expand_len (L : ℕ) (D : List Bool) :
    (expand L D).length = D.length * (L + 2) := by
  induction D with
  | nil => simp [expand]
  | cons d D ih =>
    rw [expand_cons, data, List.length_append, List.length_replicate, List.length_cons,
      List.length_cons, ih, List.length_cons, Nat.succ_mul D.length]; omega

/-- At the final block the first padding bit is inactive. It absorbs
the inserted one commands. The other padding bit absorbs the startup
prefix on the next cycle. -/
theorem finish_pad {βs : List (List Bool)} {i : ℕ} (hi : i < βs.length) {pc a : ℕ}
    {g : Bool} {D : List Bool}
    (hg : i + 1 = βs.length → g = false)
    (h : At (pad t (prog B βs)) pc (g :: g :: D) a)
    (hd : (prog B βs).drop pc = false :: blocks B (βs.drop (i + 1)))
    (he : pc + 1 + 1 = off B βs (i + 1)) :
    Result (pad t (prog B βs)) (off B βs ((i + 1) % βs.length)) D a := by
  have hdrop := pad_drop t (by simp) hd
  by_cases hlt : i + 1 < βs.length
  · rw [Nat.mod_eq_of_lt hlt, ← he]
    rw [List.drop_eq_getElem_cons hlt, blocks_cons, block, List.cons_append] at hdrop
    rw [pad_cons _ (by simp), pad_cons _ (by simp)] at hdrop
    have h1 := (h.pop hdrop).2 (by simp)
    have hd' := (drop_cons hdrop).2.1
    have hc : nx (pad t (prog B βs)) (pc + 1) = pc + 1 := nx_add (by rw [hd']; simp)
    rw [hc] at h1
    have hc' : nx (pad t (prog B βs)) (pc + 1 + 1) = pc + 1 + 1 :=
      nx_add (by rw [(drop_cons hd').2.1]; exact pad_ne _ (by simp))
    simpa only [hc'] using h1.pop hd'
  · have hi' : i + 1 = βs.length := by omega
    rw [hi', Nat.mod_self]
    rw [hg hi'] at h
    rw [hi', List.drop_length, blocks_nil, pad] at hdrop
    have h1 := idle (by simp) t pc hdrop h
    have hd' : (pad t (prog B βs)).drop (pc + t) = [false] := by
      rw [← List.drop_drop, hdrop]
      simp [ones]
    have h2 := (h1.pop hd').2 (by simp)
    have hc : nx (pad t (prog B βs)) (pc + t + 1) = 0 := by
      have := congrArg List.length hd'
      simp only [List.length_drop, List.length_cons, List.length_nil] at this
      unfold nx
      split <;> omega
    rw [hc] at h2
    exact wrap_pad B t (by rintro rfl; simp at hi) h2

theorem step_pad {βs : List (List Bool)} {i : ℕ} (hi : i < βs.length)
    (hb : (βs.getD i []).length ≤ B)
    {b g : Bool} {Q : List Bool} {a : ℕ}
    (hg : i + 1 = βs.length → g = false)
    (h : At (pad t (prog B βs)) (off B βs i) (data (4 * B) b g Q) a) :
    Result (pad t (prog B βs)) (off B βs ((i + 1) % βs.length))
      (expand (4 * B) (Q ++ if b then βs.getD i [] else []))
      (a + if b then (expand (4 * B) (βs.getD i [])).length else 0) := by
  let R := pad t (false :: blocks B (βs.drop (i + 1)))
  let x := body (4 * B) B (βs.getD i [])
  have hd := pad_drop t (by simp) (drop_off B hi)
  rw [pad_append _ (by simp)] at hd
  have h1 := h.run ((body_writes (4 * B) (by omega) B _ hb).run (pad t (prog B βs)) R
    (pad_ne _ (by simp)) b g (g :: expand (4 * B) Q) _ _ hd
    (by
      rw [List.length_cons, expand_len]
      have he : Q.length * (4 * B + 2) = 2 * (Q.length * (2 * B + 1)) := by ring
      simp only [decBit, decide_eq_false_iff_not]
      omega))
  have hd' : (prog B βs).drop (off B βs i + x.length) = false :: blocks B (βs.drop (i + 1)) := by
    rw [← List.drop_drop, drop_off B hi, List.drop_left]
  have h3 := finish_pad B t hi hg h1 hd' (off_succ B hi)
  rw [expand_append]
  cases b <;> exact h3

theorem step {βs : List (List Bool)} {i : ℕ} (hi : i < βs.length)
    (hb : (βs.getD i []).length ≤ B)
    {b g : Bool} {Q : List Bool} {a : ℕ}
    (hg : i + 1 = βs.length → g = false)
    (h : At (prog B βs) (off B βs i) (data (4 * B) b g Q) a) :
    Result (prog B βs) (off B βs ((i + 1) % βs.length))
      (expand (4 * B) (Q ++ if b then βs.getD i [] else []))
      (a + if b then (expand (4 * B) (βs.getD i [])).length else 0) := by
  simpa using step_pad B 0 hi hb (b := b) (a := a) (Q := Q) hg (by simpa)

theorem data_ne (L : ℕ) (b g : Bool) (Q : List Bool) : data L b g Q ≠ [] := by
  simp [data]

theorem guard {βs : List (List Bool)} (hp : 2 ≤ βs.length) {k i : ℕ} {Q b}
    (h : Grun βs k = some (i, Q, b)) (he : i + 1 = βs.length) : decide (k = 0) = false := by
  rcases k with _ | k
  · simp [Grun] at h; omega
  · simp

/-- Initially the padding of the first symbol consists of two ones from
the bootstrap run. Both are deleted before the second block. From then
on all padding bits are zero. -/
theorem sim_pad {βs : List (List Bool)} (hp : 2 ≤ βs.length)
    (hb : ∀ β ∈ βs, β.length ≤ B) :
    ∀ k i Q b, Grun βs k = some (i,Q,b) →
      ∃ a, a = (k + Q.length + 1) * (4 * B + 2) ∧ At (pad t (prog B βs)) (off B βs i)
        (data (4 * B) b (decide (k = 0)) Q) a
  | 0, i, Q, b, h => by
    simp only [Grun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨4 * B + 2, by simp, ?_⟩
    simpa [data, expand, List.replicate_add] using
      start_pad B t (βs := βs) (by rintro rfl; simp at hp)
  | k + 1, i, Q, b, h => by
    simp only [Grun, Option.bind_eq_some_iff] at h
    obtain ⟨⟨i₀,Q₀,b₀⟩,h1,h2⟩ := h
    obtain ⟨a,ha,hat⟩ := sim_pad hp hb k i₀ Q₀ b₀ h1
    have hi : i₀ < βs.length := Grun_idx (by rintro rfl; simp at hp) k _ h1
    have hh := step_pad B t hi
      (hb _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _))
      (guard hp h1) hat
    unfold Gstep at h2
    revert h2 hh
    generalize hE : Q₀ ++ (if b₀ then βs.getD i₀ [] else []) = E
    cases E with
    | nil => simp
    | cons d D =>
      intro h2 hh
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      rw [expand_cons] at hh
      refine ⟨_, ?_, hh.2 (data_ne _ _ _ _)⟩
      have he := congrArg List.length hE
      rw [List.length_append, List.length_cons] at he
      rw [ha]
      cases b₀ <;> simp only [Bool.false_eq_true, ite_false, ite_true,
        List.length_nil, expand_len] at he ⊢
      · rw [show k + Q₀.length + 1 = k + 1 + D.length + 1 by omega, Nat.add_zero]
      · rw [← Nat.add_mul]; congr 1; omega

theorem halts_of_G_pad {βs : List (List Bool)} (hp : 2 ≤ βs.length)
    (hb : ∀ β ∈ βs, β.length ≤ B) {k : ℕ} {c : ℕ × List Bool × Bool}
    (hk : Grun βs k = some c) (hh : Gstep βs c.1 c.2.1 c.2.2 = none) :
    ∃ r, k ≤ r ∧ HaltsWith (pad t (prog B βs)) r := by
  obtain ⟨i,Q,b⟩ := c
  obtain ⟨a,ha,hat⟩ := sim_pad B t hp hb k i Q b hk
  have hi : i < βs.length := Grun_idx (by rintro rfl; simp at hp) k _ hk
  have h := step_pad B t hi
      (hb _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _))
    (guard hp hk) hat
  have he : Q ++ (if b then βs.getD i [] else []) = [] := by
    unfold Gstep at hh
    simp only at hh
    split at hh <;> simp_all only [reduceCtorEq]
  rw [he] at h
  have hm : k + Q.length + 1 ≤ a := ha.symm ▸ Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨_, by omega, h.1 rfl⟩

theorem sim {βs : List (List Bool)} (hp : 2 ≤ βs.length)
    (hb : ∀ β ∈ βs, β.length ≤ B) :
    ∀ k i Q b, Grun βs k = some (i,Q,b) →
      ∃ a, a = (k + Q.length + 1) * (4 * B + 2) ∧ At (prog B βs) (off B βs i)
        (data (4 * B) b (decide (k = 0)) Q) a
  | k, i, Q, b, h => by simpa using sim_pad B 0 hp hb k i Q b h

theorem halts_of_G {βs : List (List Bool)} (hp : 2 ≤ βs.length)
    (hb : ∀ β ∈ βs, β.length ≤ B) {k : ℕ} {c : ℕ × List Bool × Bool}
    (hk : Grun βs k = some c) (hh : Gstep βs c.1 c.2.1 c.2.2 = none) :
    ∃ r, k ≤ r ∧ HaltsWith (prog B βs) r := by
  simpa using halts_of_G_pad B 0 hp hb hk hh

theorem body_last (L : ℕ) (k : ℕ) (β : List Bool) :
    ∃ xs, body L (k + 1) β = xs ++ [false] := by
  induction k generalizing β with
  | zero =>
    cases β with
    | nil =>
      refine ⟨pair 0 false ++ slot 0, ?_⟩
      simp [body, pair, slot, ones]
    | cons b β =>
      refine ⟨pair L b ++ slot 2, ?_⟩
      simp [body, pair, slot, ones]
  | succ k ih =>
    cases β with
    | nil =>
      obtain ⟨xs, h⟩ := ih []
      rw [body, h]
      exact ⟨_, by rw [← List.append_assoc, ← List.append_assoc]⟩
    | cons b β =>
      obtain ⟨xs, h⟩ := ih β
      rw [body, h]
      exact ⟨_, by rw [← List.append_assoc, ← List.append_assoc]⟩

/-- The program ends in two delete commands, so the final one can occupy Z. -/
theorem prog_last (hb : 0 < B) {βs : List (List Bool)} (hn : βs ≠ []) :
    ∃ xs, prog B βs = xs ++ [false, false] := by
  obtain ⟨ys, β, rfl⟩ : ∃ ys β, βs = ys ++ [β] :=
    ⟨_, _, (List.dropLast_append_getLast hn).symm⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  obtain ⟨xs, h⟩ := body_last (4 * (n + 1)) n β
  refine ⟨ones (4 * (n + 1) + 2) ++ blocks (n + 1) ys ++ (false :: xs), ?_⟩
  simp [prog, blocks, block, h, List.append_assoc]

end Parity

/-- Program length bound for the one-bit guest. -/
def Lb69 (k : ℕ) := (4 * nS k + 1) * (32 * nS k + 4)^2

theorem Lb69_mono {a b : ℕ} (h : a ≤ b) : Lb69 a ≤ Lb69 b := by
  unfold Lb69 nS
  gcongr

theorem Lb69_big : Lb69 (2^14) ≤ 2^128 := by norm_num [Lb69,nS]

theorem Lb69_le4 : ∀ y, 70 ≤ y → 4 * Lb69 y ≤ 2 ^ y := by
  intro y hy
  induction y, hy using Nat.le_induction with
  | base => norm_num [Lb69, nS]
  | succ y hy ih =>
    rw [pow_succ]
    have : Lb69 (y + 1) ≤ 2 * Lb69 y := by
      obtain ⟨z, rfl⟩ : ∃ z, y = 70 + z := ⟨y-70, by omega⟩
      unfold Lb69 nS
      ring_nf
      gcongr <;> norm_num
    omega

/-- From a CTS that empties after `K` steps to a halting G-run of at least `2 * K` steps
(as in `V2.guest_of_CTS`). -/
theorem G_of_CTS {apps : List (List Bool)} (hp : 1 ≤ apps.length) (w : List Bool) {K j : ℕ}
    (h : CTSrun apps w K = some (j, [])) :
    ∃ k c, 2 * K ≤ k ∧ Grun (βsOf apps w) k = some c ∧
      Gstep (βsOf apps w) c.1 c.2.1 c.2.2 = none := by
  rcases K with _ | K
  · simp only [CTSrun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨0, (0, [], true), by simp, rfl, by unfold Gstep; rw [βsOf_zero]; simp⟩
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

private theorem bound_size (n : ℕ) (hn : 0 < n) :
    4 * (8 * n) + 2 + 4 * n * (8 * n * (4 * (8 * n) + 6) + 2) + 1 <
    (4 * n + 1) * (32 * n + 4) ^ 2 := by
  ring_nf; gcongr <;> norm_num

private theorem dom_many {k : ℕ} (M : TM k) (hM : M.Halts) :
    ∃ w : List Bool, w ≠ [] ∧ w.getLast? = some false ∧ w.length < Lb69 k ∧
      ∀ t, ∃ r, 2 * M.rt ≤ r ∧ HaltsWith (w ++ Parity.ones t ++ [false]) r := by
  obtain ⟨N, hN, hrun⟩ := tm_tag M hM
  have h1 := trun_map (prod M) encS (Pn M) (Pn_getD M) N _ _ hrun
  simp only [List.map_nil] at h1
  have hn : 1 ≤ nS k := by unfold nS; omega
  have hw : ValidW (nS k) ((W0 (k := k)).map encS) := by
    intro x hx; obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx; exact encS_lt s
  obtain ⟨K, j, hK, hcts⟩ := CTS_of_tag hn (fun a _ => Pn_valid M a) hw h1
  have hp : 1 ≤ (appsOf (nS k) (Pn M)).length := by rw [appsOf_length]; omega
  obtain ⟨kG, c, hkG, hG, hh⟩ := G_of_CTS hp _ hcts
  let βs := βsOf (appsOf (nS k) (Pn M)) (encw (nS k) ((W0 (k := k)).map encS))
  let B := 8 * nS k
  have hlen : βs.length = 4 * nS k := by
    unfold βs
    rw [βsOf_length hp, appsOf_length]; omega
  have hwl : (encw (nS k) ((W0 (k := k)).map encS)).length ≤ 4 * nS k := by
    rw [len_encw, List.length_map, W0_len]; omega
  have hb : ∀ β ∈ βs, β.length ≤ B := by
    intro β hm
    have := len_βs hwl (len_apps (Pn_len M)) β hm
    unfold B; omega
  obtain ⟨xs, hx⟩ := Parity.prog_last B (by unfold B; omega) (βs := βs) (by
    intro h; simp [h] at hlen; omega)
  refine ⟨xs ++ [false], by simp, by simp, ?_, ?_⟩
  · have hsize := Parity.blocks_len B βs
    rw [hlen] at hsize
    have hxs := congrArg List.length hx
    simp only [Parity.prog, List.length_append, Parity.ones, List.length_replicate,
      List.length_cons, List.length_nil] at hxs ⊢
    refine lt_of_le_of_lt ?_ (bound_size (nS k) hn)
    unfold B at hsize hxs
    omega
  · intro t
    obtain ⟨r, hr, hh'⟩ := Parity.halts_of_G_pad B t (βs := βs) (by omega) hb hG hh
    refine ⟨r, by omega, ?_⟩
    rw [hx, Parity.pad_append t (by simp), Parity.pad_cons _ (by simp), Parity.pad] at hh'
    simpa using hh'

/-- **Dominance.** A halting `k`-state TM has a one-bit program `w ++ [0]`, `|w| < Lb69 k`,
last bit of `w` equal to `0`, halting after at least `2 * M.rt` appends. -/
theorem dom {k : ℕ} (M : TM k) (hM : M.Halts) :
    ∃ w : List Bool, w ≠ [] ∧ w.getLast? = some false ∧ w.length < Lb69 k ∧
      ∃ r, 2 * M.rt ≤ r ∧ HaltsWith (w ++ [false]) r := by
  obtain ⟨w, h1, h2, h3, h⟩ := dom_many M hM
  exact ⟨w, h1, h2, h3, by simpa [Parity.ones] using h 0⟩

/-- A counter can offer an exact program length. Its most significant
digits need only dominate the prefix through the first zero. -/
theorem dom_pad {k : ℕ} (M : TM k) (hM : M.Halts) {n : ℕ} (hn : Lb69 k ≤ n) :
    ∃ w : List Bool, w.length = n ∧
      (∃ v v', w = v ++ false :: v' ∧ v.length < Lb69 k) ∧
      ∃ r, 2 * M.rt ≤ r ∧ HaltsWith (w ++ [false]) r := by
  obtain ⟨w, hw, hlast, hsize, h⟩ := dom_many M hM
  obtain ⟨v, rfl⟩ : ∃ v, w = v ++ [false] := by
    rcases List.eq_nil_or_concat w with rfl | ⟨v, b, rfl⟩
    · contradiction
    · have hb : b = false := by simpa using hlast
      exact ⟨v, by simp [hb]⟩
  let t := n - (v ++ [false]).length
  refine ⟨_, ?_, ?_, h t⟩
  · simp [Parity.ones, t] at hsize ⊢
    omega
  · refine ⟨v, Parity.ones t, by simp, ?_⟩
    simp at hsize
    omega

end Sub
end BBB
