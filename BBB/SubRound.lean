import BBB.SubGuest

/-!
# sub100: round semantics and the threshold theorem

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 68-state construction by Codex (OpenAI).

The functions `fstep` and `istep` describe one code in a round with fuel `f` and the
ideal round without fuel. The state records the rename flag, counter `C` (LSB last),
program counter `P` (LSB first), committed bits `com` and rollback flag `rb`. After a
rollback, the next placement reuses the previous one at no cost.

Threshold: if the ideal round consumes `T` pairs, every round with fuel `≥ T` ends quietly
(`quiet_of`). A shortfall of one to six pairs causes a beep (`beep_short`).
-/

namespace BBB
namespace Sub

open V2 Classical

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
noncomputable def hr (p : List Bool) : Option ℕ :=
  if h : ∃ r, HaltsWith p r then some (Nat.find h) else none

theorem hr_eq {p : List Bool} {r : ℕ} (h : HaltsWith p r) : hr p = some r := by
  unfold hr
  rw [dif_pos ⟨r, h⟩]
  exact congrArg some (halts_unique (Nat.find_spec (⟨r, h⟩ : ∃ r, HaltsWith p r)) h)

theorem hr_some {p : List Bool} {r : ℕ} (h : hr p = some r) : HaltsWith p r := by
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

theorem halts_del (t : List Bool) : HaltsWith (true :: t) 0 :=
  ⟨0, bs0, rfl, by simp [bstep, bs0], rfl⟩

/-- Programs of value zero have no delete instruction. -/
theorem hr_zeros {p : List Bool} (hp : ofBits p = 0) : hr p = none := by
  have hz : ∀ i, p.getD i false = false := by
    intro i
    induction p generalizing i with
    | nil => simp
    | cons b p ih =>
      cases b
      · cases i
        · simp
        · simpa using ih (by simp at hp; omega) _
      · simp at hp
  have live : ∀ n s, bN p n = some s → s.D ≠ [] := by
    intro n
    induction n with
    | zero =>
      intro s hs
      simp [bN, bRun] at hs
      subst s; simp [bs0]
    | succ n ih =>
      intro s hs
      rw [bN, bRun_add, ← bN] at hs
      rcases h : bN p n with _ | t
      · simp [h] at hs
      have ht := ih _ h
      rcases hd : t.D with _ | ⟨b, d⟩
      · contradiction
      cases b <;> simp only [h, Option.bind_some, bRun, bstep, hz, hd] at hs <;> simp at hs <;> subst s <;> simp
  rcases he : hr p with _ | r
  · rfl
  obtain ⟨n, s, h, hs, -⟩ := hr_some he
  have := live n s h
  rcases hd : s.D with _ | ⟨b, d⟩
  · contradiction
  cases b <;> simp only [bstep, hz, hd] at hs <;> simp at hs

/-- With front bit zero, skip the trailing zeros and wrap. -/
theorem skip_zeros (p : List Bool) : ∀ n pc, p.drop pc = List.replicate (n+1) false →
    bRun p (n+1) ⟨pc, [false], 1⟩ = some ⟨0, [false], 1⟩
  | 0, pc, h => by
    have he := congrArg List.length h
    simp at he
    rw [List.replicate_succ] at h
    obtain ⟨hb, -, -⟩ := drop_cons h
    simp only [bRun, bstep, hb]
    simp [nx, show ¬ pc+1 < p.length by omega]
  | n+1, pc, h => by
    have he := congrArg List.length h
    simp at he
    rw [List.replicate_succ] at h
    obtain ⟨hb, ht, -⟩ := drop_cons h
    rw [bRun]
    simp only [bstep, hb]
    simp [nx, show pc+1 < p.length by omega]
    exact skip_zeros p n (pc+1) ht

/-- Value two selects 01 followed by zeros. The first command appends zero,
so the next cycle deletes the last data bit. -/
theorem halts_two (n : ℕ) : HaltsWith (false :: true :: List.replicate (n+1) false) 1 := by
  let p := false :: true :: List.replicate (n+1) false
  have hz : ∀ k : ℕ, evenOnes (List.replicate k false) = true := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, evenOnes, ih]
  have p1 : 1 < p.length := by simp [p]
  have p2 : 2 < p.length := by simp [p]
  have h1 : bstep p bs0 = some ⟨1,[true, false],1⟩ := by
    simp only [bstep, bs0, show p.getD 0 false = false from rfl,
      show p.drop 1 = true :: List.replicate (n+1) false from rfl, evenOnes, hz]
    simp [nx, p1]
  have h2 : bstep p ⟨1,[true, false],1⟩ = some ⟨2,[false],1⟩ := by
    simp only [bstep, show p.getD 1 false = true from rfl]
    simp [nx, p2]
  refine ⟨2 + (n+1) + 1, ⟨1,[false],1⟩, ?_, by simp [bstep], rfl⟩
  change bRun p _ _ = _
  rw [bRun_add, bRun_add, show bRun p 2 bs0 = some ⟨2,[false],1⟩ by
    simp [bRun, h1, h2], Option.bind_some, skip_zeros p n 2 rfl, Option.bind_some]
  simp only [bRun, bstep, show p.getD 0 false = false from rfl]
  simp [nx,p1]

/-- The forced delete cases are the decrements from three and six. The only
other halting guest this late in the countdown is selected at five. -/
theorem dec_small : ∀ {P P' w : List Bool}, dec P = some (P', w) →
    (ofBits P = 3 ∨ ofBits P = 6 → ofBits w = 1) ∧
    (ofBits P ≤ 6 → ofBits w = 0 ∨ ofBits w = 1 ∨ ofBits w = 2 ∧ ofBits P = 5)
  | [], _, _, h => by simp [dec] at h
  | true :: t, _, _, h => by
    simp only [dec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp; omega
  | false :: t, _, _, h => by
    simp only [dec, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨a, b⟩, hd, rfl, rfl⟩ := h
    have := dec_small hd
    simp; omega

theorem smallProgram {P P' w : List Bool} (hd : dec P = some (P', w))
    (h : ofBits P = 3 ∨ ofBits P = 6) : hr (w ++ [false]) = some 0 := by
  have hw := (dec_small hd).1 h
  cases w with
  | nil => simp at hw
  | cons x xs =>
    cases x
    · simp at hw
    · exact hr_eq (halts_del (xs ++ [false]))

theorem last_append {P P' w : List Bool} {r : ℕ} (hd : dec P = some (P', w))
    (h : ofBits P ≤ 6) (hh : hr (w ++ [false]) = some r) (hpos : 0 < r) :
    ofBits P = 5 ∧ r = 1 := by
  rcases (dec_small hd).2 h with hw | hw | ⟨hw,h5⟩
  · rw [hr_zeros (by rw [ofBits_append_single]; simp [hw])] at hh
    contradiction
  · cases w with
    | nil => simp at hw
    | cons x xs =>
      cases x
      · simp at hw
      · rw [show hr ((true :: xs) ++ [false]) = some 0 from hr_eq (halts_del (xs ++ [false]))] at hh
        simp at hh; omega
  · have he : ∃ t, w = false :: true :: List.replicate t false := by
      rcases w with _ | ⟨a, _ | ⟨b,t⟩⟩
      · simp at hw
      · cases a <;> simp at hw
      cases a <;> cases b <;> simp at hw <;> try omega
      refine ⟨t.length, ?_⟩
      have hz : t = List.replicate t.length false := by
        refine ofBits_inj (by simp) ?_
        have : ∀ k : ℕ, ofBits (List.replicate k false) = 0 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih => simp [List.replicate_succ, ih]
        rw [this]; omega
      exact congrArg (fun t => false :: true :: t) hz
    obtain ⟨t, rfl⟩ := he
    simp only [List.cons_append, ← List.replicate_succ'] at hh
    rw [hr_eq (halts_two _)] at hh
    exact ⟨h5, (Option.some.inj hh).symm⟩

/-! ## States and steps -/

structure St where
  flag : Bool
  C : List Bool
  P : List Bool
  com : List Bool
  rb : Bool

def St.need (s : St) : ℕ := if s.rb then 0 else 2

def merged (s : St) : List Bool := List.replicate s.P.length true ++ [true, true] ++ s.com

/-- When `P` is exhausted, a successful decrement of `C` merges all the pairs into `P`.
On the first underflow, a fresh blank pair becomes the flag, the previous flag
becomes a counter bit and the first committed pair becomes the separator between
the enlarged counter `C` and the remaining pairs, which form the next `P`. The `min`
also defines the step on states without committed pairs. The second underflow ends
the round quietly. -/
def qend (s : St) : Option St :=
  match dec s.C.reverse with
  | some (C', _) => some ⟨s.flag, C'.reverse, merged s, [], false⟩
  | none => if s.flag then none else
      some ⟨true, List.replicate (s.C.length + s.P.length + 3 + min 1 s.com.length) true,
        s.com.drop 1, [], false⟩

def commit (s : St) (P' : List Bool) (r : ℕ) : St :=
  ⟨s.flag, s.C, P', s.com ++ false :: List.replicate (r + 1) true, false⟩

def rollback (s : St) (P' : List Bool) : St := ⟨s.flag, s.C, P', s.com, true⟩

inductive IR
  | next (s : St) (c : ℕ)
  | quiet (c : ℕ)

/-- Ideal step: next state and the pairs it consumes. -/
noncomputable def istep (s : St) : IR :=
  match dec s.P with
  | some (P', w) =>
    match hr (w ++ [false]) with
    | some r => .next (commit s P' r) (s.need + r)
    | none => .next (rollback s P') s.need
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
  if f < s.need then .beep else
  match dec s.P with
  | some (P', w) =>
    match hr (w ++ [false]) with
    | some r => if r ≤ f - s.need then .next (commit s P' r) (f - s.need - r)
                else .next (rollback s P') (f - s.need)
    | none => .next (rollback s P') (f - s.need)
  | none =>
    match qend s with
    | some s' => .next s' (f - s.need)
    | none => .quiet

theorem need_le_c {s s' : St} {c : ℕ} (h : istep s = .next s' c) : s.need ≤ c := by
  unfold istep at h
  split at h
  · split at h <;> (cases h; omega)
  · split at h
    · cases h; omega
    · cases h

theorem follow {s s' : St} {c f : ℕ} (h : istep s = .next s' c) (hf : c ≤ f) :
    fstep f s = .next s' (f - c) := by
  have hn := need_le_c h
  unfold istep at h
  unfold fstep
  rw [if_neg (by omega)]
  rcases hd : dec s.P with _ | ⟨P', w⟩
  · simp only [hd] at h
    rcases hq : qend s with _ | s''
    · simp only [hq] at h; cases h
    · simp only [hq, IR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
  · simp only [hd] at h
    rcases hh : hr (w ++ [false]) with _ | r
    · simp only [hh, IR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [hh]
    · simp only [hh, IR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [hh]; rw [if_pos (by omega)]; congr 1; omega

theorem follow_q {s : St} {c f : ℕ} (h : istep s = .quiet c) (hf : c ≤ f) :
    fstep f s = .quiet := by
  unfold istep at h
  unfold fstep
  rcases hd : dec s.P with _ | ⟨P', w⟩
  · simp only [hd] at h
    rcases hq : qend s with _ | s''
    · simp only [hq, IR.quiet.injEq] at h; subst h
      rw [if_neg (by omega)]
    · simp only [hq] at h; cases h
  · simp only [hd] at h
    rcases hh : hr (w ++ [false]) with _ | r <;> simp only [hh] at h <;> cases h

theorem quiet_c {s : St} {c : ℕ} (h : istep s = .quiet c) : c = s.need := by
  unfold istep at h
  split at h
  · split at h <;> cases h
  · split at h
    · cases h
    · cases h; rfl

theorem rb_c {s s' : St} {c : ℕ} (h : istep s = .next s' c) (hrb : s'.rb = true) :
    c = s.need := by
  unfold istep at h
  split at h
  · split at h
    · cases h; simp [commit] at hrb
    · cases h; rfl
  · split at h
    · rename_i s'' hq
      cases h
      unfold qend at hq
      split at hq
      · cases hq; simp at hrb
      · split at hq
        · cases hq
        · cases hq; simp at hrb
    · cases h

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

theorem need_le {s : St} {T : ℕ} (h : IReach s T) : s.need ≤ T := by
  cases h with
  | quiet h => rw [quiet_c h]
  | next h _ => have := need_le_c h; omega

/-- **Enough fuel: quiet.** -/
theorem quiet_of {s : St} {T : ℕ} (h : IReach s T) : ∀ f, T ≤ f → FEnd f s false := by
  induction h with
  | quiet h => intro f hf; exact .quiet (follow_q h hf)
  | next h _ ih =>
    rename_i c T
    intro f hf
    exact .next (follow h (by omega)) (ih _ (by omega))

/-- The programs at values three and six commit and require a fresh
placement afterwards, even when a preceding rollback made this one free. -/
theorem countdown_cost {s : St} {T : ℕ} (h : IReach s T) :
    s.need + 2 * min 2 (ofBits s.P / 3) ≤ T := by
  induction h with
  | quiet h =>
    rename_i s c
    have hc := quiet_c h
    unfold istep at h
    rcases hd : dec s.P with _ | ⟨P', w⟩
    · rw [dec_none_iff.mp hd]; omega
    · simp only [hd] at h; split at h <;> cases h
  | next h h' ih =>
    rename_i s s' c T
    have hc := need_le_c h
    rcases hd : dec s.P with _ | ⟨P', w⟩
    · rw [dec_none_iff.mp hd]; omega
    · have hv := (dec_val hd).1
      unfold istep at h
      simp only [hd] at h
      rcases hh : hr (w ++ [false]) with _ | r
      · have hp : ¬(ofBits s.P = 3 ∨ ofBits s.P = 6) := by
          intro hlt
          rw [smallProgram hd hlt] at hh
          contradiction
        simp only [hh, IR.next.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [St.need, rollback] at ih
        omega
      · simp only [hh, IR.next.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [St.need, commit] at ih
        omega

/-- After a rollback at five with no fuel left, either the next program
commits or the one at three does. Both force another placement. -/
theorem beep_four (s : St) {P : List Bool} (hv : ofBits P = 4) :
    FEnd 0 (rollback s P) true := by
  obtain ⟨P', w, hd⟩ := dec_some_of (show ofBits P ≠ 0 by omega)
  have h3 : ofBits P' = 3 := by have := (dec_val hd).1; omega
  have h : FEnd 0 (rollback (rollback s P) P') true := by
    obtain ⟨P'', u, hu⟩ := dec_some_of (show ofBits P' ≠ 0 by omega)
    have ht := smallProgram hu (.inl h3)
    refine .next (s' := commit (rollback (rollback s P) P') P'' 0) (f' := 0) ?_ (.beep ?_)
    · simp [fstep, St.need, rollback, hu, ht]
    · simp [fstep, St.need, commit]
  rcases hh : hr (w ++ [false]) with _ | _ | r
  · exact .next (by simp [fstep, St.need, rollback, hd, hh]) h
  · refine .next (s' := commit (rollback s P) P' 0) (f' := 0) ?_ (.beep ?_)
    · simp [fstep, St.need, rollback, hd, hh]
    · simp [fstep, St.need, commit]
  · exact .next (by simp [fstep, St.need, rollback, hd, hh]) h

/-- A shortfall of up to six pairs forces a failed placement. The only
positive append cost with fewer than six pairs of future consumption comes
at program five. In this case an append failure leaves no fuel. -/
theorem beep_short {s : St} {T k : ℕ} (h : IReach s T) (hk : 1 ≤ k) (hk' : k ≤ 6)
    (hT : k ≤ T) : FEnd (T - k) s true := by
  induction h with
  | quiet h =>
    have hc := quiet_c h
    refine .beep ?_
    unfold fstep
    rw [if_pos (by omega)]
  | next h h2 ih =>
    rename_i s s' c T
    by_cases hT' : k ≤ T
    · rw [show c + T - k = c + (T - k) by omega]
      exact .next (follow h (by omega)) (by rw [Nat.add_sub_cancel_left]; exact ih hT')
    by_cases hp : c + T - k < s.need
    · exact .beep (by unfold fstep; rw [if_pos hp])
    have hcost := countdown_cost h2
    unfold istep at h
    rcases hd : dec s.P with _ | ⟨P', w⟩
    · simp only [hd] at h; split at h <;> cases h; omega
    simp only [hd] at h
    rcases hh : hr (w ++ [false]) with _ | r
    · simp only [hh, IR.next.injEq] at h; omega
    simp only [hh, IR.next.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [St.need, commit] at hcost
    have hv := (dec_val hd).1
    obtain ⟨h5,rfl⟩ := last_append hd (by omega) hh (by omega)
    rw [show s.need + 1 + T - k = s.need by omega]
    exact .next (by simp [fstep, hd, hh]) (beep_four s (P := P') (by omega))

theorem beep_of {s : St} {T : ℕ} (h : IReach s T) (hT : 1 ≤ T) : FEnd (T - 1) s true :=
  beep_short h le_rfl (by decide) hT

theorem beep_of_two {s : St} {T : ℕ} (h : IReach s T) (hT : 2 ≤ T) : FEnd (T - 2) s true :=
  beep_short h (by decide) (by decide) hT

/-! ## Termination -/

/-- Lexicographic measure: rename flag, counter, program counter. -/
def μ (s : St) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (cond s.flag 0 1, toLex (ofBits s.C.reverse, ofBits s.P))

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
  · rename_i C' w hd
    cases hq
    have := (dec_val hd).1
    simp only [μ, Prod.Lex.toLex_lt_toLex, List.reverse_reverse]
    simp; omega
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
  · cases h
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
def s0 : St := ⟨false, [true, true, false], [], [], false⟩

end Sub
end BBB
