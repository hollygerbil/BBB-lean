import BBB.SubGuest

/-!
# sub100: round semantics and the threshold theorem

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 46-state construction by Codex (OpenAI).

A round uses a unary counter and a binary program counter. Each successful
guest extends the program counter by the number of pairs it consumes. A
timeout extends it by one pair and recovers the whole budget. In either case
the appended bits are logical zeros, so the counter still decreases by one.
The table complements each logical bit during decrement and restores it after the guest.
-/

namespace BBB
namespace Sub

open V2

/-! ## Halting appends -/

theorem bN_none {p : List Bool} {n : ℕ} {s : BS} (h1 : bN p n = some s) (h2 : bstep p s = none) :
    ∀ k, bN p (n + 1 + k) = none := by
  intro k
  rw [bN, bRun_add, bRun_add, ← bN, h1]
  simp [h2, bRun]

theorem halts_unique {p : List Bool} {r r' : ℕ} (h : HaltsWith p r) (h' : HaltsWith p r') :
    r = r' := by
  obtain ⟨n, s, h1, h2, rfl⟩ := h
  obtain ⟨n', s', h1', h2', rfl⟩ := h'
  rcases lt_trichotomy n n' with hlt | rfl | hlt
  · have := bN_none h1 h2 (n' - n - 1)
    rw [show n + 1 + (n' - n - 1) = n' by omega, h1'] at this
    simp at this
  · rw [h1] at h1'; cases h1'; rfl
  · have := bN_none h1' h2' (n - n' - 1)
    rw [show n' + 1 + (n - n' - 1) = n by omega, h1] at this
    simp at this

/-- Appends of the halting run (`none`: the program does not halt). -/
noncomputable def hr (p : List Bool) : Option ℕ := by
  classical
  exact if h : ∃ r, HaltsWith p r then some (Nat.find h) else none

theorem hr_eq {p : List Bool} {r : ℕ} (h : HaltsWith p r) : hr p = some r := by
  classical
  unfold hr
  rw [dite_eq_left ⟨r, h⟩]
  exact congrArg some (halts_unique (Nat.find_spec (⟨r, h⟩ : ∃ r, HaltsWith p r)) h)

theorem hr_some {p : List Bool} {r : ℕ} (h : hr p = some r) : HaltsWith p r := by
  classical
  unfold hr at h
  split at h
  · rename_i hx; cases h; exact Nat.find_spec hx
  · cases h

theorem hr_none {p : List Bool} (h : hr p = none) (r : ℕ) : ¬ HaltsWith p r := by
  intro hh; rw [hr_eq hh] at h; cases h

/-! ## Binary counters -/

/-- Decrement, LSB first: the new list and the program word above the lowest `1`. -/
def dec : List Bool → Option (List Bool × List Bool)
  | [] => none
  | true :: t => some (false :: t, t)
  | false :: t => (dec t).map fun q => (true :: q.1, q.2)

theorem dec_val : ∀ {l l' w : List Bool}, dec l = some (l', w) →
    ofBits l' + 1 = ofBits l ∧ l'.length = l.length
  | [], _, _, h => by simp [dec] at h
  | true :: t, l', w, h => by
    simp only [dec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp; omega
  | false :: t, l', w, h => by
    simp only [dec, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨a, b⟩, hq, rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := dec_val hq
    simp; omega

theorem dec_none_iff : ∀ {l : List Bool}, dec l = none ↔ ofBits l = 0
  | [] => by simp [dec]
  | true :: t => by simp [dec]
  | false :: t => by
    simp only [dec, Option.map_eq_none_iff, ofBits_cons, Bool.false_eq_true, ite_false,
      zero_add]
    rw [dec_none_iff]; omega

theorem dec_some_of {l : List Bool} (h : ofBits l ≠ 0) : ∃ l' w, dec l = some (l', w) := by
  cases hd : dec l with
  | none => exact absurd (dec_none_iff.mp hd) h
  | some q => exact ⟨q.1, q.2, rfl⟩

theorem dec_spec (w : List Bool) : ∀ j : ℕ,
    dec (List.replicate j false ++ true :: w) = some (List.replicate j true ++ false :: w, w)
  | 0 => by simp [dec]
  | j + 1 => by simp [List.replicate_succ, dec, dec_spec w j]

theorem ofBits_inj : ∀ {a b : List Bool}, a.length = b.length → ofBits a = ofBits b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, h' => by
    simp only [List.length_cons, add_left_inj] at h
    simp only [ofBits_cons] at h'
    have hx : x = y := by cases x <;> cases y <;> first | rfl | (simp at h'; omega)
    subst hx
    rw [ofBits_inj h (by omega)]

theorem halts_del (t : List Bool) : HaltsWith (false :: t) 0 :=
  ⟨0, bs0, rfl, by simp [bstep, bs0], rfl⟩

@[simp] theorem ofBits_zero_extend (P : List Bool) (n : ℕ) :
    ofBits (P ++ List.replicate n false) = ofBits P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_add, ← List.append_assoc, List.replicate_one, ofBits_append_single, ih]
    simp

/-- Skip the leading ones and their terminating zero. They reappear at
the end of the cyclic program when the guest wraps. -/
def guestWord (w : List Bool) : List Bool :=
  (w.dropWhile id).tail ++ w.takeWhile id ++ [false]

def guest (P : List Bool) : List Bool :=
  if ofBits P = 0 then [false] else guestWord (P.reverse.map Bool.not)

theorem guestWord_split (t : ℕ) (v : List Bool) :
    guestWord (List.replicate t true ++ false :: v) = v ++ List.replicate t true ++ [false] := by
  have hh : (List.replicate t true ++ false :: v).dropWhile id = false :: v ∧
      (List.replicate t true ++ false :: v).takeWhile id = List.replicate t true := by
    induction t with
    | zero => simp
    | succ t ih => simp [List.replicate_succ, ih.1, ih.2]
  simp [guestWord, hh.1, hh.2]

inductive Phase
  | init | mid | last
deriving DecidableEq

def Phase.next : Phase → Phase
  | .init => .mid
  | _ => .last

def Phase.rank : Phase → ℕ
  | .init => 2
  | .mid => 1
  | .last => 0

structure St where
  flag : Phase
  C : ℕ
  P : List Bool

abbrev St.need (_ : St) : ℕ := 2

def merged (s : St) : List Bool := List.replicate (s.P.length + 1) true

/-- Merging one unary pair starts a countdown with every bit set.
At the first unary underflow, all program pairs become unary pairs. -/
def qend (s : St) : Option St :=
  match s.C with
  | k + 1 => some ⟨s.flag, k, merged s⟩
  | 0 => if s.flag = .last then none else some ⟨s.flag.next, s.P.length, [true, true]⟩

def qcost (s : St) : ℕ := if s.C = 0 then 2 else 0

def commit (s : St) (P' : List Bool) (r : ℕ) : St :=
  ⟨s.flag, s.C, P' ++ List.replicate (r + 2) false⟩

def rollback (s : St) (P' : List Bool) : St := ⟨s.flag, s.C, P' ++ [false]⟩

@[simp] theorem commit_val (s : St) (P' : List Bool) (r : ℕ) :
    ofBits (commit s P' r).P = ofBits P' := ofBits_zero_extend _ _

@[simp] theorem rollback_val (s : St) (P' : List Bool) :
    ofBits (rollback s P').P = ofBits P' := ofBits_zero_extend _ 1

inductive IR
  | next (s : St) (c : ℕ)
  | quiet (c : ℕ)

/-- Ideal step: next state and the pairs it consumes. -/
noncomputable def istep (s : St) : IR :=
  match dec s.P with
  | some (P', _) =>
    match hr (guest P') with
    | some r => .next (commit s P' r) (s.need + r)
    | none => .next (rollback s P') 0
  | none =>
    match qend s with
    | some s' => .next s' (qcost s)
    | none => .quiet s.need

inductive FR
  | next (s : St) (f : ℕ)
  | quiet
  | beep

/-- Fuel includes the two pairs holding the record boundary and the seed.
A budget of one leaves a zero seed, which fails at the first delete. -/
noncomputable def fstep (f : ℕ) (s : St) : FR :=
  if f = 0 then .beep else
  match dec s.P with
  | some (P', _) =>
    if f < s.need then .beep else
    match hr (guest P') with
    | some r => if r ≤ f - s.need then .next (commit s P' r) (f - s.need - r)
                else .next (rollback s P') f
    | none => .next (rollback s P') f
  | none =>
    match qend s with
    | some s' => if f < qcost s then .beep else .next s' (f - qcost s)
    | none => .quiet

theorem hr_two : hr (guest [false, true]) = some 1 := by
  exact hr_eq ⟨3, ⟨1, [false], 1⟩, by decide, by decide, rfl⟩

theorem follow {s s' : St} {c f : ℕ} (h : istep s = .next s' c) (hf : c ≤ f)
    (hn : s.need ≤ f) : fstep f s = .next s' (f - c) := by
  unfold istep at h
  unfold fstep
  rw [ite_eq_right (show f ≠ 0 by unfold St.need at hn; omega)]
  rcases hd : dec s.P with _ | ⟨P', w⟩
  · simp only [hd] at h
    rcases hq : qend s with _ | s''
    · simp only [hq] at h; cases h
    · simp only [hq, IR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [not_lt.mpr hf]
  · simp only [hd] at h
    have hh2 : ¬ f < s.need := not_lt.mpr hn
    simp only [hh2, ↓reduceIte]
    rcases hh : hr (guest P') with _ | r
    · simp only [hh, IR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
    · simp only [hh, IR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only; rw [ite_eq_left (by omega)]; congr 1; omega

theorem follow_q {s : St} {c f : ℕ} (h : istep s = .quiet c) (hf : c ≤ f) :
    fstep f s = .quiet := by
  unfold istep at h
  unfold fstep
  rcases hd : dec s.P with _ | ⟨P', w⟩
  · simp only [hd] at h
    rcases hq : qend s with _ | s''
    · simp only [hq, IR.quiet.injEq] at h; subst c
      unfold St.need at hf
      simp [show f ≠ 0 by omega]
    · simp only [hq] at h; cases h
  · simp only [hd] at h
    rcases hh : hr (guest P') with _ | r <;> simp only [hh] at h <;> cases h

theorem quiet_c {s : St} {c : ℕ} (h : istep s = .quiet c) : c = s.need := by
  unfold istep at h
  split at h
  · split at h <;> cases h
  · split at h
    · cases h
    · cases h; rfl

/-! ## Runs -/

/-- The ideal run from `s` ends quietly after consuming `T` pairs. -/
inductive IReach : St → ℕ → Prop
  | quiet {s : St} {c : ℕ} : istep s = .quiet c → IReach s c
  | next {s s' : St} {c T : ℕ} : istep s = .next s' c → IReach s' T → IReach s (c + T)

/-- The bounded search reaches its first failure (`true`) or completes quietly (`false`).
The physical round continues after a failure as proved in `SubCode`. -/
inductive FEnd : ℕ → St → Bool → Prop
  | beep {f : ℕ} {s : St} : fstep f s = .beep → FEnd f s true
  | quiet {f : ℕ} {s : St} : fstep f s = .quiet → FEnd f s false
  | next {f f' : ℕ} {s s' : St} {b : Bool} : fstep f s = .next s' f' → FEnd f' s' b → FEnd f s b

theorem need_le {s : St} {T : ℕ} (h : IReach s T) : 2 ≤ T := by
  induction h with
  | quiet h => rw [quiet_c h]
  | next => omega

/-- Every budget at least as large as the ideal cost finishes quietly. -/
theorem quiet_of {s : St} {T : ℕ} (h : IReach s T) : ∀ f, T ≤ f → FEnd f s false := by
  induction h with
  | quiet h => intro f hf; exact .quiet (follow_q h hf)
  | next h h' ih =>
    intro f hf
    have := need_le h'
    exact .next (follow h (by omega) (by unfold St.need; omega)) (ih _ (by omega))

/-! ## Termination -/

def μ (s : St) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (s.flag.rank, toLex (s.C, ofBits s.P))

theorem μ_commit {s : St} {P' w : List Bool} (hd : dec s.P = some (P', w)) (r : ℕ) :
    μ (commit s P' r) < μ s := by
  have := (dec_val hd).1
  simp only [μ, commit_val, Prod.Lex.toLex_lt_toLex]
  simp [commit]; omega

theorem μ_rollback {s : St} {P' w : List Bool} (hd : dec s.P = some (P', w)) :
    μ (rollback s P') < μ s := by
  have := (dec_val hd).1
  simp only [μ, rollback_val, Prod.Lex.toLex_lt_toLex]
  simp [rollback]; omega

theorem μ_qend {s s' : St} (hq : qend s = some s') : μ s' < μ s := by
  unfold qend at hq
  split at hq
  · rename_i k hC
    cases hq
    simp [μ, Prod.Lex.toLex_lt_toLex, hC]
  · split at hq
    · cases hq
    · rename_i hf
      cases hq
      simp only [μ, Prod.Lex.toLex_lt_toLex]
      left; cases h : s.flag <;> simp [h, Phase.next, Phase.rank] at hf ⊢

theorem μ_istep {s s' : St} {c : ℕ} (h : istep s = .next s' c) : μ s' < μ s := by
  unfold istep at h
  split at h
  · rename_i P' w hd
    split at h
    · cases h; exact μ_commit hd _
    · cases h; exact μ_rollback hd
  · split at h
    · rename_i s'' hq; cases h; exact μ_qend hq
    · cases h

theorem μ_fstep {s s' : St} {f f' : ℕ} (h : fstep f s = .next s' f') : μ s' < μ s := by
  unfold fstep at h
  split at h
  · cases h
  split at h
  · rename_i P' w hd
    split at h
    · cases h
    split at h
    · split at h
      · cases h; exact μ_commit hd _
      · cases h; exact μ_rollback hd
    · cases h; exact μ_rollback hd
  · split at h
    · rename_i s'' hq; split at h <;> cases h; exact μ_qend hq
    · cases h

theorem iterm : ∀ s : St, ∃ T, IReach s T := by
  intro s
  induction h : μ s using WellFoundedLT.induction generalizing s with
  | ind m ih =>
    cases hs : istep s with
    | quiet c => exact ⟨c, .quiet hs⟩
    | next s' c =>
      obtain ⟨T, hT⟩ := ih (μ s') (h ▸ μ_istep hs) s' rfl
      exact ⟨c + T, .next hs hT⟩

theorem fterm : ∀ (s : St) (f : ℕ), ∃ b, FEnd f s b := by
  intro s
  induction h : μ s using WellFoundedLT.induction generalizing s with
  | ind m ih =>
    intro f
    cases hs : fstep f s with
    | beep => exact ⟨true, .beep hs⟩
    | quiet => exact ⟨false, .quiet hs⟩
    | next s' f' =>
      obtain ⟨b, hb⟩ := ih (μ s') (h ▸ μ_fstep hs) s' rfl f'
      exact ⟨b, .next hs hb⟩

/-- The start of every round. -/
def s0 : St := ⟨.init, 1, [true, true]⟩

end Sub
end BBB
