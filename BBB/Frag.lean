import BBB.GTM

/-!
# Layer 1: machine fragments and combinators

A *fragment* `Frag Λ E` is a 2-symbol TM piece with internal states `Λ` and
labelled exits `E` (a GTM is a fragment with one exit = halt). Moving to an exit
counts as a step, exactly like halting.

`A.Runs q t h k e t' h'`: started in state `q` on tape `t` with head `h`, the
fragment reaches exit `e` with tape `t'`, head `h'` after exactly `k` steps, and
not earlier.

Combinators (state count is additive: `Fintype.card_sum`):
* `wire A B w` — run `A`; on exit `e`, jump to state `w e` of `B` or exit.
  This gives sequencing and branching.
* `loop A` — exit `inl ()` of `A` restarts `A`; exit `inr f` leaves.
-/

namespace BBB

structure Frag (Λ E : Type) where
  δ : Λ → Bool → Bool × Bool × (Λ ⊕ E)
  start : Λ

structure FCfg (Λ E : Type) where
  state : Λ ⊕ E
  tape : ℤ → Bool
  head : ℤ

def moveHead (d : Bool) (h : ℤ) : ℤ := if d then h + 1 else h - 1

variable {Λ Λa Λb E F : Type}

namespace Frag

/-- One step; a configuration at an exit stays put. -/
def step (A : Frag Λ E) (c : FCfg Λ E) : FCfg Λ E :=
  match c.state with
  | .inr _ => c
  | .inl q =>
    let a := A.δ q (c.tape c.head)
    ⟨a.2.2, Function.update c.tape c.head a.1, moveHead a.2.1 c.head⟩

def Runs (A : Frag Λ E) (q : Λ) (t : ℤ → Bool) (h : ℤ) (k : ℕ) (e : E)
    (t' : ℤ → Bool) (h' : ℤ) : Prop :=
  A.step^[k] ⟨.inl q, t, h⟩ = ⟨.inr e, t', h'⟩ ∧
    ∀ j < k, (A.step^[j] ⟨.inl q, t, h⟩).state.isLeft = true

end Frag

/-- Generic simulation lemma: if `L` commutes `g` into `f` on `P`, and the
`g`-trajectory stays in `P`, then iterates commute. -/
theorem iterate_comm {α β : Type} (f : α → α) (g : β → β) (L : β → α) (P : β → Prop)
    (hc : ∀ c, P c → f (L c) = L (g c)) :
    ∀ (k : ℕ) (c : β), (∀ j < k, P (g^[j] c)) → f^[k] (L c) = L (g^[k] c)
  | 0, _, _ => rfl
  | k + 1, c, hP => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hc c (hP 0 (by omega))]
    refine iterate_comm f g L P hc k (g c) fun j hj => ?_
    have := hP (j + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

namespace Frag

/-- Reach an internal state, then run: the times add. -/
theorem Runs.prepend {X : Frag Λ E} {q q' : Λ} {t t1 t2 : ℤ → Bool} {h h1 h2 : ℤ}
    {k1 k2 : ℕ} {e : E}
    (hs : X.step^[k1] ⟨.inl q, t, h⟩ = ⟨.inl q', t1, h1⟩)
    (hlive : ∀ j < k1, (X.step^[j] ⟨.inl q, t, h⟩).state.isLeft = true)
    (hr : X.Runs q' t1 h1 k2 e t2 h2) : X.Runs q t h (k1 + k2) e t2 h2 := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [show k1 + k2 = k2 + k1 by omega, Function.iterate_add_apply, hs]; exact hr.1
  · by_cases hjk : j < k1
    · exact hlive j hjk
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + k1 := ⟨j - k1, by omega⟩
      rw [Function.iterate_add_apply, hs]
      exact hr.2 i (by omega)

/-! ## wire -/

/-- Where `A`'s targets go inside `wire A B w`. -/
def wl (w : E → Λb ⊕ F) : Λa ⊕ E → (Λa ⊕ Λb) ⊕ F :=
  Sum.elim (fun q => .inl (.inl q)) fun e => Sum.elim (fun qb => .inl (.inr qb)) .inr (w e)

/-- Where `B`'s targets go inside `wire A B w`. -/
def wr : Λb ⊕ F → (Λa ⊕ Λb) ⊕ F := Sum.elim (fun q => .inl (.inr q)) .inr

def wire (A : Frag Λa E) (B : Frag Λb F) (w : E → Λb ⊕ F) : Frag (Λa ⊕ Λb) F where
  δ
    | .inl q, s => let a := A.δ q s; (a.1, a.2.1, wl w a.2.2)
    | .inr q, s => let a := B.δ q s; (a.1, a.2.1, wr a.2.2)
  start := .inl A.start

section wire
variable (A : Frag Λa E) (B : Frag Λb F) (w : E → Λb ⊕ F)

def liftL (c : FCfg Λa E) : FCfg (Λa ⊕ Λb) F := ⟨wl w c.state, c.tape, c.head⟩
def liftR (c : FCfg Λb F) : FCfg (Λa ⊕ Λb) F := ⟨wr c.state, c.tape, c.head⟩

theorem step_liftL (c : FCfg Λa E) (hc : c.state.isLeft = true) :
    (wire A B w).step (liftL (Λb := Λb) w c) = liftL w (A.step c) := by
  rcases c with ⟨_ | e, t, h⟩
  · rfl
  · simp at hc

theorem step_liftR (c : FCfg Λb F) :
    (wire A B w).step (liftR (Λa := Λa) c) = liftR (B.step c) := by
  rcases c with ⟨_ | f, t, h⟩ <;> rfl

theorem Runs.wire_right {qb : Λb} {t t' : ℤ → Bool} {h h' : ℤ} {k : ℕ} {f : F}
    (hB : B.Runs qb t h k f t' h') : (wire A B w).Runs (.inr qb) t h k f t' h' := by
  have hit : ∀ j, (wire A B w).step^[j] (liftR (Λa := Λa) ⟨.inl qb, t, h⟩) =
      liftR (B.step^[j] ⟨.inl qb, t, h⟩) := fun j =>
    iterate_comm _ _ liftR (fun _ => True) (fun c _ => step_liftR A B w c) j _ (fun _ _ => trivial)
  refine ⟨?_, fun j hj => ?_⟩
  · have := hit k; rw [hB.1] at this; exact this
  · have := hit j
    simp only [liftR, wr, Sum.elim_inl] at this
    rw [this]
    have hl := hB.2 j hj
    revert hl
    cases (B.step^[j] ⟨.inl qb, t, h⟩).state <;> simp

theorem trajL {q : Λa} {t : ℤ → Bool} {h : ℤ} (k : ℕ)
    (hl : ∀ j < k, (A.step^[j] ⟨.inl q, t, h⟩).state.isLeft = true) :
    (wire A B w).step^[k] ⟨.inl (.inl q), t, h⟩ = liftL w (A.step^[k] ⟨.inl q, t, h⟩) :=
  iterate_comm _ _ (liftL (Λb := Λb) w) (fun c => c.state.isLeft = true)
    (fun c hc => step_liftL A B w c hc) k ⟨.inl q, t, h⟩ hl

theorem liveL {q : Λa} {t : ℤ → Bool} {h : ℤ} (k : ℕ)
    (hl : ∀ j < k, (A.step^[j] ⟨.inl q, t, h⟩).state.isLeft = true) :
    ∀ j < k, ((wire A B w).step^[j] ⟨.inl (.inl q), t, h⟩).state.isLeft = true := by
  intro j hj
  rw [trajL A B w j (fun i hi => hl i (by omega))]
  have := hl j hj
  revert this
  simp only [liftL]
  cases (A.step^[j] ⟨.inl q, t, h⟩).state <;> simp [wl]

/-- Sequencing: `A` exits at `e`, which is wired into `B`, which then exits at `f`. -/
theorem Runs.wire_through {q : Λa} {t t1 t2 : ℤ → Bool} {h h1 h2 : ℤ} {k1 k2 : ℕ} {e : E}
    {qb : Λb} {f : F}
    (hA : A.Runs q t h k1 e t1 h1) (hw : w e = .inl qb) (hB : B.Runs qb t1 h1 k2 f t2 h2) :
    (wire A B w).Runs (.inl q) t h (k1 + k2) f t2 h2 := by
  refine Runs.prepend ?_ (liveL A B w k1 hA.2) (Runs.wire_right A B w hB)
  rw [trajL A B w k1 hA.2, hA.1]
  simp [liftL, wl, hw]

/-- `A` exits at `e`, which is wired straight to an exit of the whole. -/
theorem Runs.wire_out {q : Λa} {t t1 : ℤ → Bool} {h h1 : ℤ} {k : ℕ} {e : E} {f : F}
    (hA : A.Runs q t h k e t1 h1) (hw : w e = .inr f) :
    (wire A B w).Runs (.inl q) t h k f t1 h1 := by
  refine ⟨?_, liveL A B w k hA.2⟩
  rw [trajL A B w k hA.2, hA.1]
  simp [liftL, wl, hw]

end wire

/-! ## loop -/

def lp (A : Frag Λ (Unit ⊕ F)) : Λ ⊕ (Unit ⊕ F) → Λ ⊕ F :=
  Sum.elim .inl (Sum.elim (fun _ => .inl A.start) .inr)

def loop (A : Frag Λ (Unit ⊕ F)) : Frag Λ F where
  δ q s := let a := A.δ q s; (a.1, a.2.1, lp A a.2.2)
  start := A.start

section loop
variable (A : Frag Λ (Unit ⊕ F))

def liftLp (c : FCfg Λ (Unit ⊕ F)) : FCfg Λ F := ⟨lp A c.state, c.tape, c.head⟩

theorem step_liftLp (c : FCfg Λ (Unit ⊕ F)) (hc : c.state.isLeft = true) :
    (loop A).step (liftLp A c) = liftLp A (A.step c) := by
  rcases c with ⟨_ | e, t, h⟩
  · rfl
  · simp at hc

theorem trajLp {q : Λ} {t : ℤ → Bool} {h : ℤ} (k : ℕ)
    (hl : ∀ j < k, (A.step^[j] ⟨.inl q, t, h⟩).state.isLeft = true) :
    (loop A).step^[k] ⟨.inl q, t, h⟩ = liftLp A (A.step^[k] ⟨.inl q, t, h⟩) :=
  iterate_comm _ _ (liftLp A) (fun c => c.state.isLeft = true)
    (fun c hc => step_liftLp A c hc) k ⟨.inl q, t, h⟩ hl

theorem liveLp {q : Λ} {t : ℤ → Bool} {h : ℤ} (k : ℕ)
    (hl : ∀ j < k, (A.step^[j] ⟨.inl q, t, h⟩).state.isLeft = true) :
    ∀ j < k, ((loop A).step^[j] ⟨.inl q, t, h⟩).state.isLeft = true := by
  intro j hj
  rw [trajLp A j (fun i hi => hl i (by omega))]
  have := hl j hj
  revert this
  simp only [liftLp]
  cases (A.step^[j] ⟨.inl q, t, h⟩).state <;> simp [lp]

/-- One more iteration: `A` exits at `inl ()`, then the loop restarts. -/
theorem Runs.loop_again {q : Λ} {t t1 t2 : ℤ → Bool} {h h1 h2 : ℤ} {k1 k2 : ℕ} {f : F}
    (hA : A.Runs q t h k1 (.inl ()) t1 h1) (hL : (loop A).Runs A.start t1 h1 k2 f t2 h2) :
    (loop A).Runs q t h (k1 + k2) f t2 h2 := by
  refine Runs.prepend ?_ (liveLp A k1 hA.2) hL
  rw [trajLp A k1 hA.2, hA.1]
  rfl

/-- Leaving the loop: `A` exits at `inr f`. -/
theorem Runs.loop_exit {q : Λ} {t t1 : ℤ → Bool} {h h1 : ℤ} {k : ℕ} {f : F}
    (hA : A.Runs q t h k (.inr f) t1 h1) : (loop A).Runs q t h k f t1 h1 := by
  refine ⟨?_, liveLp A k hA.2⟩
  rw [trajLp A k hA.2, hA.1]
  rfl

end loop

/-! ## Atoms and the bridge to GTM -/

/-- One step: on symbol `s` write `wr s`, move `mv s`, exit `ex s`. -/
def atom (wr mv : Bool → Bool) (ex : Bool → E) : Frag Unit E where
  δ _ s := (wr s, mv s, .inr (ex s))
  start := ()

theorem atom_runs (wr mv : Bool → Bool) (ex : Bool → E) (t : ℤ → Bool) (h : ℤ) :
    (atom wr mv ex).Runs () t h 1 (ex (t h)) (Function.update t h (wr (t h)))
      (moveHead (mv (t h)) h) :=
  ⟨rfl, fun j hj => by obtain rfl : j = 0 := by omega
                       rfl⟩

/-- Example: two atoms in sequence ("write 1, move right" twice) take 2 steps. -/
example (t : ℤ → Bool) (h : ℤ) :
    (wire (atom (fun _ => true) (fun _ => true) (fun _ => ()))
          (atom (fun _ => true) (fun _ => true) (fun _ => ()))
          (fun _ => .inl ())).Runs (.inl ()) t h 2 ()
      (Function.update (Function.update t h true) (h + 1) true) (h + 2) := by
  have := Runs.wire_through _ _ (fun _ : Unit => (.inl () : Unit ⊕ Unit))
    (atom_runs (fun _ => true) (fun _ => true) (fun _ => ()) t h) rfl
    (atom_runs (fun _ => true) (fun _ => true) (fun _ => ()) _ _)
  simpa [moveHead, add_assoc] using this

section bridge
variable [Fintype Λ] [DecidableEq Λ]

/-- A fragment with a single exit is a machine; the exit becomes halting. -/
def toGTM (A : Frag Λ Unit) : GTM Λ :=
  ⟨fun q s => let a := A.δ q s; (a.1, a.2.1, a.2.2.elim some fun _ => none), A.start⟩

def toG (c : FCfg Λ Unit) : GCfg Λ := ⟨c.state.elim some fun _ => none, c.tape, c.head⟩

theorem step_toG (A : Frag Λ Unit) (c : FCfg Λ Unit) :
    (toGTM A).step (toG c) = toG (A.step c) := by
  rcases c with ⟨_ | _, t, h⟩ <;> rfl

theorem cfgAt_toGTM (A : Frag Λ Unit) (k : ℕ) :
    (toGTM A).cfgAt k = toG (A.step^[k] ⟨.inl A.start, fun _ => false, 0⟩) :=
  iterate_comm _ _ toG (fun _ => True) (fun c _ => step_toG A c) k
    ⟨.inl A.start, fun _ => false, 0⟩ (fun _ _ => trivial)

/-- A run of the fragment from blank tape is a halting run of the machine. -/
theorem toGTM_halts {A : Frag Λ Unit} {k : ℕ} {t' : ℤ → Bool} {h' : ℤ}
    (hr : A.Runs A.start (fun _ => false) 0 k () t' h') :
    (toGTM A).cfgAt k = ⟨none, t', h'⟩ ∧ ∀ j < k, ((toGTM A).cfgAt j).state.isSome := by
  refine ⟨by rw [cfgAt_toGTM, hr.1]; rfl, fun j hj => ?_⟩
  rw [cfgAt_toGTM]
  have := hr.2 j hj
  revert this
  simp only [toG]
  cases (A.step^[j] _).state <;> simp

end bridge

end Frag

end BBB
