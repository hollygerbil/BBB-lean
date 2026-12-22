import BBB.SubGuest

/-!
# sub100: round semantics and the threshold theorem

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 52-state construction by Codex (OpenAI).

The functions `fstep` and `istep` describe one code in a round with fuel `f` and the
ideal round without fuel. The state records the rename flag, unary counter `C`,
program counter `P` (LSB first) and committed bits `com`. Each guest reads the
decremented program counter in reverse order, followed by a zero. A timeout
commits a single pair and recovers the entire fuel budget.

If the ideal round consumes `T` pairs, every round with fuel `≥ T` ends quietly.
In the final query the last half of the programs start with a delete. Thus
a whole interval of shortfalls produces beeps.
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

/-- All predecessors below the halfway point begin with a delete. -/
theorem smallProgram {P P' w : List Bool} (hd : dec P = some (P', w))
    (h : ofBits P ≤ 2 ^ (P.length - 1)) : hr (P'.reverse ++ [false]) = some 0 := by
  obtain ⟨hv, hl⟩ := dec_val hd
  rcases List.eq_nil_or_concat P' with rfl | ⟨u, x, rfl⟩
  · exact hr_eq (halts_del [])
  simp only [List.concat_eq_append] at hv hl ⊢
  cases x
  · simp only [List.reverse_append, List.reverse_singleton, List.cons_append]
    exact hr_eq (halts_del _)
  · rw [← hl] at h
    rw [ofBits_append_single] at hv
    simp at h hv
    omega

structure St where
  flag : Bool
  C : List Bool
  P : List Bool
  com : List Bool

abbrev St.need (_ : St) : ℕ := 2

/-- Placement erases the record boundaries but preserves the number of pairs. -/
def normCom (s : St) := List.replicate s.com.length true

@[simp] theorem normCom_length (s : St) : (normCom s).length = s.com.length := by
  simp [normCom]

def merged (s : St) : List Bool :=
  List.replicate s.P.length false ++ [false, false, true] ++ normCom s

/-- A true counter bit merges one pair into the next program.
A false bit turns the current program and three separators into counter pairs.
At the first underflow, the old program and two separators form a new unary
counter. All committed pairs become the new program. The second underflow
ends the round quietly. -/
def qend (s : St) : Option St :=
  match s.C with
  | x :: C' => if x then some ⟨s.flag, C', merged s, []⟩ else
      some ⟨s.flag, List.replicate (s.P.length + 3) true ++ C', normCom s, []⟩
  | [] => if s.flag then none else
      some ⟨true, List.replicate (s.P.length + 2) true, normCom s, []⟩

def commit (s : St) (P' : List Bool) (r : ℕ) : St :=
  ⟨s.flag, s.C, P', normCom s ++ false :: List.replicate (r + 1) true⟩

def rollback (s : St) (P' : List Bool) : St := ⟨s.flag, s.C, P', normCom s ++ [true]⟩

inductive IR
  | next (s : St) (c : ℕ)
  | quiet (c : ℕ)

/-- Ideal step: next state and the pairs it consumes. -/
noncomputable def istep (s : St) : IR :=
  match dec s.P with
  | some (P', _) =>
    match hr (P'.reverse ++ [false]) with
    | some r => .next (commit s P' r) (s.need + r)
    | none => .next (rollback s P') 0
  | none =>
    match qend s with
    | some s' => .next s' s.need
    | none => .quiet s.need

inductive FR
  | next (s : St) (f : ℕ)
  | quiet
  | beep

/-- Step of a round with `f` free pairs. -/
noncomputable def fstep (f : ℕ) (s : St) : FR :=
  if f < s.need then
    if f = 1 ∧ dec s.P = none ∧ (qend s).isNone then .quiet else .beep
  else
  match dec s.P with
  | some (P', _) =>
    match hr (P'.reverse ++ [false]) with
    | some r => if r ≤ f - s.need then .next (commit s P' r) (f - s.need - r)
                else .next (rollback s P') f
    | none => .next (rollback s P') f
  | none =>
    match qend s with
    | some s' => .next s' (f - s.need)
    | none => .quiet

theorem follow {s s' : St} {c f : ℕ} (h : istep s = .next s' c) (hf : c ≤ f)
    (hn : s.need ≤ f) : fstep f s = .next s' (f - c) := by
  unfold istep at h
  unfold fstep
  rw [ite_eq_right (not_lt.mpr hn)]
  rcases hd : dec s.P with _ | ⟨P', w⟩
  · simp only [hd] at h
    rcases hq : qend s with _ | s''
    · simp only [hq] at h; cases h
    · simp only [hq, IR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
  · simp only [hd] at h
    rcases hh : hr (P'.reverse ++ [false]) with _ | r
    · simp only [hh, IR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [hh]
    · simp only [hh, IR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [hh]; rw [ite_eq_left (by omega)]; congr 1; omega

theorem follow_q {s : St} {c f : ℕ} (h : istep s = .quiet c) (hf : c ≤ f) :
    fstep f s = .quiet := by
  unfold istep at h
  unfold fstep
  rcases hd : dec s.P with _ | ⟨P', w⟩
  · simp only [hd] at h
    rcases hq : qend s with _ | s''
    · simp only [hq, IR.quiet.injEq] at h; subst h
      rw [ite_eq_right (by omega)]
    · simp only [hq] at h; cases h
  · simp only [hd] at h
    rcases hh : hr (P'.reverse ++ [false]) with _ | r <;> simp only [hh] at h <;> cases h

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

/-- The round from `s` with `f` free pairs ends with a beep (`true`) or quietly (`false`). -/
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

/-- Each program with a zero high bit commits two pairs before the
next placement. The final placement costs another two pairs. -/
theorem countdown_cost {s : St} {T : ℕ} (h : IReach s T) :
    2 + 2 * min (2 ^ (s.P.length - 1)) (ofBits s.P) ≤ T := by
  induction h with
  | quiet h =>
    rename_i s c
    have hc : c = 2 := quiet_c h
    unfold istep at h
    rcases hd : dec s.P with _ | ⟨P', w⟩
    · rw [dec_none_iff.mp hd]; omega
    · simp only [hd] at h; split at h <;> cases h
  | next h h' ih =>
    rename_i s s' c T
    rcases hd : dec s.P with _ | ⟨P', w⟩
    · rw [dec_none_iff.mp hd]; omega
    obtain ⟨hv,hl⟩ := dec_val hd
    unfold istep at h
    simp only [hd] at h
    rcases hh : hr (P'.reverse ++ [false]) with _ | r
    · have hp : ¬ofBits s.P ≤ 2 ^ (s.P.length - 1) := by
        intro hlt
        rw [smallProgram hd hlt] at hh
        contradiction
      simp only [hh, IR.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [rollback, hl] at ih
      omega
    · simp only [hh, IR.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [commit, hl] at ih
      unfold St.need
      omega

/-- On the last query every positive append cost is followed by
the full block of immediate deletes. Missing two to that many pairs
therefore forces a failed placement. -/
theorem beep_short {s : St} {T k : ℕ} (h : IReach s T)
    (hf : s.flag = true) (hC : s.C = []) (hk : 2 ≤ k)
    (hk' : k ≤ 2 * 2 ^ (s.P.length - 1)) (hT : k ≤ T) : FEnd (T - k) s true := by
  induction h with
  | quiet h =>
    rename_i s c
    have hc : c = 2 := quiet_c h
    refine .beep ?_
    unfold fstep St.need
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  | next h h' ih =>
    rename_i s s' c T
    have hd : dec s.P ≠ none := by
      intro hd
      simp [istep, hd, qend, hC, hf] at h
    by_cases hp : c + T - k < s.need
    · refine .beep ?_
      simp [fstep, hp, hd]
    have ht : k ≤ T ∧ s'.C = s.C ∧ s'.flag = s.flag ∧ s'.P.length = s.P.length := by
      have hcost := countdown_cost h'
      obtain ⟨P', w, hv⟩ := dec_some_of (mt dec_none_iff.mpr hd)
      obtain ⟨hv',hl⟩ := dec_val hv
      unfold istep at h
      simp only [hv] at h
      rcases hh : hr (P'.reverse ++ [false]) with _ | r
      · simp only [hh, IR.next.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨by omega, rfl, rfl, hl⟩
      · simp only [hh, IR.next.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        refine ⟨?_, rfl, rfl, hl⟩
        simp only [commit, hl] at hcost
        by_cases hm : ofBits s.P ≤ 2 ^ (s.P.length - 1)
        · rw [smallProgram hv hm] at hh
          cases hh
          unfold St.need at hp
          omega
        omega
    obtain ⟨ht, hc, he, hl⟩ := ht
    refine .next (follow h (by omega) (le_of_not_gt hp)) ?_
    rw [show c + T - k - c = T - k by omega]
    exact ih (he.trans hf) (hc.trans hC) (by rwa [hl]) ht

/-! ## Termination -/

/-- A renaming changes the flag or removes one false bit. Merges shorten
the counter and guest steps decrement the program. -/
def μ (s : St) : ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ)) :=
  toLex (cond s.flag 0 1, toLex (s.C.count false, toLex (s.C.length, ofBits s.P)))

theorem μ_commit {s : St} {P' w : List Bool} (hd : dec s.P = some (P', w)) (r : ℕ) :
    μ (commit s P' r) < μ s := by
  have := (dec_val hd).1
  simp only [μ, commit, Prod.Lex.toLex_lt_toLex]
  simp; omega

theorem μ_rollback {s : St} {P' w : List Bool} (hd : dec s.P = some (P', w)) :
    μ (rollback s P') < μ s := by
  have := (dec_val hd).1
  simp only [μ, rollback, Prod.Lex.toLex_lt_toLex]
  simp; omega

theorem μ_qend {s s' : St} (hq : qend s = some s') : μ s' < μ s := by
  unfold qend at hq
  split at hq
  · rename_i x C' hC
    cases x <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq <;> cases hq <;>
      simp [μ, Prod.Lex.toLex_lt_toLex, hC, List.count_replicate]
  · split at hq
    · cases hq
    · rename_i hf
      cases hq
      simp only [μ, Prod.Lex.toLex_lt_toLex]
      left; simp [hf]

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
  · split at h <;> cases h
  · split at h
    · rename_i P' w hd
      split at h
      · split at h
        · cases h; exact μ_commit hd _
        · cases h; exact μ_rollback hd
      · cases h; exact μ_rollback hd
    · split at h
      · rename_i s'' hq; cases h; exact μ_qend hq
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
def s0 : St := ⟨false, [false], [false, true, true, true, true], []⟩

end Sub
end BBB
