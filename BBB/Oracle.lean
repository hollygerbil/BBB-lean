import Mathlib

/-!
# Abstract model of the BBB-simulation argument (formalizes `proof.md` §1–§4)

* An oracle machine `S` has a step function: halt, an ordinary step, or a query
  on `k` with a continuation receiving the oracle's answer.
* `run S g fuel c` runs `S` with a *partial* oracle `g` for at most `fuel` steps and
  returns `(steps, list of (query, answer))` if it halts.
* The beeping machine `B` at round `t` runs `S` with the approximation `approx t`
  for `t` steps (`P t`) and beeps iff that result is new (`Beep t`).
  By the collapse lemma (proof.md §2) this is exactly the branching/pruning tree.

Main theorem `main`: finitely many beeps, and some beep happens at a round
`≥` the runtime of the true run `S^BB`.
-/

namespace BBB

inductive Step (C : Type) where
  | halt : Step C
  | next : C → Step C
  | query : ℕ → (ℕ → C) → Step C

structure OracleMachine where
  Cfg : Type
  step : Cfg → Step Cfg

variable (S : OracleMachine)

/-- Run `S` from `c` with partial oracle `g`, at most `fuel` steps. -/
def run (g : ℕ → Option ℕ) : ℕ → S.Cfg → Option (ℕ × List (ℕ × ℕ))
  | 0, c =>
    match S.step c with
    | .halt => some (0, [])
    | _ => none
  | f + 1, c =>
    match S.step c with
    | .halt => some (0, [])
    | .next c' => (run g f c').map fun r => (r.1 + 1, r.2)
    | .query k κ =>
      match g k with
      | none => none
      | some a => (run g f (κ a)).map fun r => (r.1 + 1, (k, a) :: r.2)

variable {S}

theorem run_steps_le {g : ℕ → Option ℕ} :
    ∀ {f : ℕ} {c : S.Cfg} {r}, run S g f c = some r → r.1 ≤ f
  | 0, c, r, h => by
    rw [run.eq_1] at h
    cases hs : S.step c <;> simp only [hs] at h
    · simp at h; subst h; simp
    all_goals simp at h
  | f + 1, c, r, h => by
    rw [run.eq_2] at h
    cases hs : S.step c with
    | halt => simp only [hs] at h; simp at h; subst h; simp
    | next c' =>
      simp only [hs] at h
      rcases h' : run S g f c' with _ | r' <;> rw [h'] at h <;> simp at h
      subst h; have := run_steps_le h'; simp; omega
    | query k κ =>
      simp only [hs] at h
      rcases ha : g k with _ | a <;> rw [ha] at h <;> simp only at h
      · simp at h
      · rcases h' : run S g f (κ a) with _ | r' <;> rw [h'] at h <;> simp at h
        subst h; have := run_steps_le h'; simp; omega

/-- Recorded answers really come from the oracle. -/
theorem run_answers {g : ℕ → Option ℕ} :
    ∀ {f : ℕ} {c : S.Cfg} {r}, run S g f c = some r → ∀ p ∈ r.2, g p.1 = some p.2
  | 0, c, r, h => by
    rw [run.eq_1] at h
    cases hs : S.step c <;> simp only [hs] at h
    · simp at h; subst h; simp
    all_goals simp at h
  | f + 1, c, r, h => by
    rw [run.eq_2] at h
    cases hs : S.step c with
    | halt => simp only [hs] at h; simp at h; subst h; simp
    | next c' =>
      simp only [hs] at h
      rcases h' : run S g f c' with _ | r' <;> rw [h'] at h <;> simp at h
      subst h; exact fun p hp => run_answers h' p hp
    | query k κ =>
      simp only [hs] at h
      rcases ha : g k with _ | a <;> rw [ha] at h <;> simp only at h
      · simp at h
      · rcases h' : run S g f (κ a) with _ | r' <;> rw [h'] at h <;> simp at h
        subst h
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ha
        · exact run_answers h' p hp

/-- More fuel does not change a halting result. -/
theorem run_succ {g : ℕ → Option ℕ} :
    ∀ {f : ℕ} {c : S.Cfg} {r}, run S g f c = some r → run S g (f + 1) c = some r
  | 0, c, r, h => by
    rw [run.eq_1] at h
    rw [run.eq_2]
    cases hs : S.step c <;> simp only [hs] at h ⊢
    · exact h
    all_goals simp at h
  | f + 1, c, r, h => by
    rw [run.eq_2] at h
    rw [run.eq_2]
    cases hs : S.step c with
    | halt => simp only [hs] at h ⊢; exact h
    | next c' =>
      simp only [hs] at h ⊢
      rcases h' : run S g f c' with _ | r' <;> rw [h'] at h <;> simp at h
      rw [run_succ h']; simpa using h
    | query k κ =>
      simp only [hs] at h ⊢
      rcases ha : g k with _ | a <;> rw [ha] at h <;> simp only at h ⊢
      · simp at h
      · rcases h' : run S g f (κ a) with _ | r' <;> rw [h'] at h <;> simp at h
        rw [run_succ h']; simpa using h

theorem run_mono {g : ℕ → Option ℕ} {f f' : ℕ} {c : S.Cfg} {r}
    (h : run S g f c = some r) (hf : f ≤ f') : run S g f' c = some r := by
  induction hf with
  | refl => exact h
  | step _ ih => exact run_succ ih

/-- A run only depends on the oracle at the queries it made. -/
theorem run_agree {g g' : ℕ → Option ℕ} :
    ∀ {f : ℕ} {c : S.Cfg} {r}, run S g f c = some r →
      (∀ p ∈ r.2, g' p.1 = some p.2) → run S g' f c = some r
  | 0, c, r, h, _ => by
    rw [run.eq_1] at h ⊢
    cases hs : S.step c <;> simp only [hs] at h ⊢
    · exact h
    all_goals simp at h
  | f + 1, c, r, h, hg => by
    rw [run.eq_2] at h ⊢
    cases hs : S.step c with
    | halt => simp only [hs] at h ⊢; exact h
    | next c' =>
      simp only [hs] at h ⊢
      rcases h' : run S g f c' with _ | r' <;> rw [h'] at h <;> simp at h
      subst h
      rw [run_agree h' hg]; simp
    | query k κ =>
      simp only [hs] at h ⊢
      rcases ha : g k with _ | a <;> rw [ha] at h <;> simp only at h
      · simp at h
      · rcases h' : run S g f (κ a) with _ | r' <;> rw [h'] at h <;> simp at h
        subst h
        have hk : g' k = some a := hg (k, a) (by simp)
        rw [hk]; simp only
        rw [run_agree h' (fun p hp => hg p (by simp [hp]))]; simp

/-! ## The beeping simulation -/

variable (S) (approx : ℕ → ℕ → Option ℕ) (c0 : S.Cfg)

/-- Round `t`: run `S` with the current guesses `approx t` for `t` steps. -/
def P (t : ℕ) : Option (ℕ × List (ℕ × ℕ)) := run S (approx t) t c0

/-- `B` beeps at round `t` iff a (new) active branch completes the simulation of `S`. -/
def Beep (t : ℕ) : Prop :=
  ∃ r, P S approx c0 t = some r ∧ (t = 0 ∨ P S approx c0 (t - 1) ≠ some r)

variable {S approx c0}

theorem eventually_true (bbv : ℕ → ℕ)
    (hstab : ∀ k, ∃ T, ∀ t ≥ T, approx t k = some (bbv k))
    {F : ℕ} {r} (htrue : run S (fun k => some (bbv k)) F c0 = some r) :
    ∃ T, ∀ t ≥ T, P S approx c0 t = some r := by
  choose Tk hTk using hstab
  refine ⟨F + (r.2.map fun p => Tk p.1).sum, fun t ht => ?_⟩
  have hans := run_answers htrue
  have hag : ∀ p ∈ r.2, approx t p.1 = some p.2 := by
    intro p hp
    have hle : Tk p.1 ≤ (r.2.map fun p => Tk p.1).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hp)
    rw [hTk p.1 t (by omega)]
    exact hans p hp
  exact run_mono (run_agree htrue hag) (by omega)

/-- **Main theorem (abstract).** If `approx` stabilises on the true values `bbv`
and `S^bbv` halts with result `r` (taking `r.1` steps), then `B` beeps only finitely
often and beeps at some round `t ≥ r.1`. -/
theorem main (bbv : ℕ → ℕ)
    (hstab : ∀ k, ∃ T, ∀ t ≥ T, approx t k = some (bbv k))
    {F : ℕ} {r} (htrue : run S (fun k => some (bbv k)) F c0 = some r) :
    (∃ N, ∀ t > N, ¬ Beep S approx c0 t) ∧
      ∃ t, Beep S approx c0 t ∧ P S approx c0 t = some r ∧ r.1 ≤ t := by
  classical
  obtain ⟨T, hT⟩ := eventually_true bbv hstab htrue
  refine ⟨⟨T, fun t ht hb => ?_⟩, ?_⟩
  · obtain ⟨r', hr', hnew⟩ := hb
    rw [hT t (by omega)] at hr'
    cases hr'
    rcases hnew with h0 | hne
    · omega
    · exact hne (hT (t - 1) (by omega))
  · have ex : ∃ t, ∀ t' ≥ t, P S approx c0 t' = some r := ⟨T, hT⟩
    have hspec := Nat.find_spec ex
    refine ⟨Nat.find ex, ⟨r, hspec _ le_rfl, ?_⟩, hspec _ le_rfl, ?_⟩
    · by_cases h0 : Nat.find ex = 0
      · exact Or.inl h0
      · refine Or.inr fun heq => ?_
        apply Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
        intro t' ht'
        by_cases e : t' = Nat.find ex - 1
        · subst e; exact heq
        · exact hspec t' (by omega)
    · exact run_steps_le (hspec _ le_rfl)

/-! ## Concrete approximation from runtimes (proof.md §1) -/

section Approx

variable (rts : ℕ → Finset ℕ) (hne : ∀ k, (rts k).Nonempty)

/-- `rts k` = runtimes of the halting `k`-state machines. -/
def bb (k : ℕ) : ℕ := (rts k).max' (hne k)

/-- Largest runtime observed after running all `k`-state machines for `t` steps. -/
def approxOf (t k : ℕ) : Option ℕ :=
  if h : ((rts k).filter (· ≤ t)).Nonempty then some (((rts k).filter (· ≤ t)).max' h)
  else none

theorem approxOf_stable (k t : ℕ) (ht : bb rts hne k ≤ t) :
    approxOf rts t k = some (bb rts hne k) := by
  unfold bb at ht ⊢
  have hmem : (rts k).max' (hne k) ∈ (rts k).filter (· ≤ t) :=
    Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ht⟩
  unfold approxOf
  rw [dite_eq_left_of_eq_true (eq_true ⟨_, hmem⟩)]
  congr 1
  apply le_antisymm
  · exact Finset.max'_subset _ (Finset.filter_subset _ _)
  · exact Finset.le_max' _ _ hmem

theorem approxOf_le {t k a : ℕ} (h : approxOf rts t k = some a) : a ≤ t := by
  unfold approxOf at h
  split_ifs at h with hn
  cases h
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hn)).2

/-- **Main theorem, concrete approximation.** Some beep happens at a round `t` that is
at least the runtime of the true run *and* at least every oracle answer it received
(an answer `a` is only available once a machine has been seen halting at time `a`). -/
theorem main_concrete {F : ℕ} {r}
    (htrue : run S (fun k => some (bb rts hne k)) F c0 = some r) :
    (∃ N, ∀ t > N, ¬ Beep S (approxOf rts) c0 t) ∧
      ∃ t, Beep S (approxOf rts) c0 t ∧ r.1 ≤ t ∧ ∀ p ∈ r.2, p.2 ≤ t := by
  obtain ⟨h1, t, hb, hP, hle⟩ :=
    main (bb rts hne) (fun k => ⟨bb rts hne k, approxOf_stable rts hne k⟩) htrue
  exact ⟨h1, t, hb, hle, fun p hp => approxOf_le rts (run_answers hP p hp)⟩

end Approx

end BBB
