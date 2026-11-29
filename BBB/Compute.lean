import BBB.TM

/-!
# B is effective

* `obs k t`: computable set of runtimes observed after running every `k`-state
  machine for `t` steps; `obs_eq` shows it equals `(rtsTM k).filter (· ≤ t)`.
* `approxC = approxOf rtsTM` (so the abstract `B` really only uses finite
  simulation), and `beepB` is a computable Boolean version of `Beep`.
* `#eval` examples of the beep timeline.

This is step 1 towards discharging `hB`: B = "for t = 0,1,2,…: if beepB t then beep".
-/

namespace BBB

variable {n : ℕ}

instance (M : TM n) : DecidablePred M.HaltsBy := fun t =>
  inferInstanceAs (Decidable ((M.cfgAt t).state = none))

theorem cfgAt_succ (M : TM n) (t : ℕ) : M.cfgAt (t + 1) = M.step (M.cfgAt t) := by
  unfold TM.cfgAt; rw [Function.iterate_succ_apply']

theorem haltsBy_succ {M : TM n} {t : ℕ} (h : M.HaltsBy t) : M.HaltsBy (t + 1) := by
  unfold TM.HaltsBy at *
  rw [cfgAt_succ]
  unfold TM.step
  rw [h]
  exact h

theorem haltsBy_mono {M : TM n} {t t' : ℕ} (h : M.HaltsBy t) (ht : t ≤ t') : M.HaltsBy t' := by
  induction ht with
  | refl => exact h
  | step _ ih => exact haltsBy_succ ih

theorem rt_haltsBy {M : TM n} (h : M.Halts) : M.HaltsBy M.rt := by
  unfold TM.rt; rw [dite_eq_left_of_eq_true (eq_true h)]; exact @Nat.find_spec _ (fun _ => Classical.propDecidable _) h

/-- For a halting machine, being halted at `t` means `rt ≤ t`. -/
theorem haltsBy_iff {M : TM n} (h : M.Halts) (t : ℕ) : M.HaltsBy t ↔ M.rt ≤ t := by
  constructor
  · intro ht
    unfold TM.rt; rw [dite_eq_left_of_eq_true (eq_true h)]; exact @Nat.find_min' _ (fun _ => Classical.propDecidable _) h _ ht
  · intro ht; exact haltsBy_mono (rt_haltsBy h) ht

/-- `s` is the first halting time of `M`. -/
def FirstHalt (M : TM n) (s : ℕ) : Prop := M.HaltsBy s ∧ (s = 0 ∨ ¬ M.HaltsBy (s - 1))

instance (M : TM n) (s : ℕ) : Decidable (FirstHalt M s) := by
  unfold FirstHalt; infer_instance

theorem firstHalt_iff (M : TM n) (s : ℕ) : FirstHalt M s ↔ M.Halts ∧ M.rt = s := by
  constructor
  · rintro ⟨hs, h0⟩
    have hH : M.Halts := ⟨s, hs⟩
    refine ⟨hH, le_antisymm ((haltsBy_iff hH s).mp hs) ?_⟩
    rcases h0 with rfl | h1
    · exact Nat.zero_le _
    · by_contra hlt
      exact h1 ((haltsBy_iff hH _).mpr (by omega))
  · rintro ⟨hH, rfl⟩
    refine ⟨rt_haltsBy hH, ?_⟩
    by_cases h0 : M.rt = 0
    · exact Or.inl h0
    · refine Or.inr fun h1 => ?_
      have := (haltsBy_iff hH _).mp h1
      omega

/-- Runtimes observed by running all `k`-state machines for `t` steps (computable). -/
def obs (k t : ℕ) : Finset ℕ :=
  (Finset.range (t + 1)).filter fun s => ∃ M : TM k, FirstHalt M s

theorem obs_eq (k t : ℕ) : obs k t = (rtsTM k).filter (· ≤ t) := by
  ext s
  simp only [obs, rtsTM, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and, firstHalt_iff]
  constructor
  · rintro ⟨hs, M, hH, rfl⟩; exact ⟨⟨M, hH, rfl⟩, by omega⟩
  · rintro ⟨⟨M, hH, rfl⟩, hs⟩; exact ⟨by omega, M, hH, rfl⟩

/-- Computable current guess for `BB k` at round `t`. -/
def approxC (t k : ℕ) : Option ℕ :=
  if h : (obs k t).Nonempty then some ((obs k t).max' h) else none

theorem approxC_eq : approxC = approxOf rtsTM := by
  funext t k
  simp only [approxC, approxOf, obs_eq]

/-- Computable beep test for round `t`. -/
def beepB (S : OracleMachine) (c0 : S.Cfg) (t : ℕ) : Bool :=
  match run S (approxC t) t c0 with
  | none => false
  | some r => t == 0 || run S (approxC (t - 1)) (t - 1) c0 != some r

theorem beepB_iff (S : OracleMachine) (c0 : S.Cfg) (t : ℕ) :
    beepB S c0 t = true ↔ Beep S (approxOf rtsTM) c0 t := by
  unfold beepB Beep P
  rw [← approxC_eq]
  rcases h : run S (approxC t) t c0 with _ | r
  · simp
  · simp

/-! ## Toy examples -/

/-- Queries `BB(2)`; if `wait`, counts down the answer before halting. -/
inductive Ex | start | count (m : ℕ) | done

def exS (wait : Bool) : OracleMachine where
  Cfg := Ex
  step
    | .start => .query 2 fun a => if wait then .count a else .done
    | .count 0 => .next .done
    | .count (m + 1) => .next (.count m)
    | .done => .halt

/-- Rounds `≤ 12` at which `B` beeps. -/
def beepRounds (wait : Bool) : List ℕ :=
  (List.range 13).filter fun t => beepB (exS wait) Ex.start t

end BBB
