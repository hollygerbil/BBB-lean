import BBB.Count
import BBB.IPSmall
import BBB.Spec
import BBB.V2Final
import BBB.SubTop

/-!
# Bridge to the Coq/Rocq definition of BBB (carrino/Coq-BBB4)

The trusted definitions (in `BBB/Spec.lean`) transliterate `theories/BBB4_Statement.v` and
`BBB4_Spec.v` of https://github.com/carrino/Coq-BBB4 (the development proving
BBB(4) = 32,779,478 and used for BBB(2), BBB(3)), generalised from 4 states to `n` states:
* a machine maps (state, symbol) to `Option Trans`; `none` = undefined transition = halt
  (no step is taken);
* the tape is head-relative: left/right half-tapes `ℕ → Sym`, nearest cell first;
* `VisitsAt tm q k`: the configuration with index `k` exists and is in state `q`;
* `Attains tm B`: some state `q` is last visited at index `s` with `B = s + 1`;
* `BBB_is n B`: `B` is attained and bounds every attained value.

Symbols: `S0 = false`, `S1 = true`.

**`BBBlit_is`**: `BBB_is n (BBBlit n)` for every `n ≥ 1`, i.e. our `BBBlit` is exactly
the Coq-style BBB value.
-/

namespace BBB
namespace Coq

variable {n : ℕ} (h : 0 < n)

/-! ## Translation between the two machine models -/

/-- Our machine as a Coq machine: a halting transition becomes undefined. -/
def toC (M : TM n) : CTM n := fun q s =>
  match M q s with
  | (w, d, some q') => some ⟨w, if d then .DR else .DL, q'⟩
  | (_, _, none) => none

/-- A Coq machine as one of ours. -/
def ofC (tm : CTM n) : TM n := fun q s =>
  match tm q s with
  | some tr => (tr.t_write, tr.t_dir = .DR, some tr.t_next)
  | none => (false, true, none)

theorem toC_ofC (tm : CTM n) : toC (ofC tm) = tm := by
  funext q s
  simp only [toC, ofC]
  cases h : tm q s with
  | none => rfl
  | some tr =>
    simp only
    rcases tr with ⟨w, d, q'⟩
    cases d <;> rfl

/-- Head-relative view of our tape. -/
def view (T : ℤ → Bool) (hd : ℤ) : Tape :=
  ⟨fun i => T (hd - 1 - i), T hd, fun i => T (hd + 1 + i)⟩

theorem tape_move_view (T : ℤ → Bool) (hd : ℤ) (w d : Bool) :
    tape_move (if d then .DR else .DL) w (view T hd) =
      view (Function.update T hd w) (if d then hd + 1 else hd - 1) := by
  cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true, tape_move, view] <;> congr 1 <;>
    (try funext i) <;> (try rcases i with _ | i) <;>
    simp only [tail_side, push_side, Function.update_apply] <;> split_ifs <;>
    first | rfl | (push_cast at *; omega) | (congr 1; push_cast; omega)

/-- Our configuration at time `k` corresponds to the Coq configuration with index `k`. -/
def Corr (c : Cfg n) (o : Option (ExecState n)) : Prop :=
  match c.state with
  | none => o = none
  | some q => o = some (q, view c.tape c.head)

theorem stepn_succ' (tm : CTM n) : ∀ (m : ℕ) (c : ExecState n),
    stepn tm (m + 1) c = (stepn tm m c).bind (step tm)
  | 0, c => by simp only [stepn, Option.bind_some]; cases step tm c <;> rfl
  | m + 1, c => by
    show (match step tm c with | none => none | some c' => stepn tm (m + 1) c') = _
    rw [show stepn tm (m + 1) c = (match step tm c with | none => none | some c' => stepn tm m c')
      from rfl]
    cases step tm c with
    | none => rfl
    | some c' => exact stepn_succ' tm m c'

theorem corr_at (M : TM n) : ∀ k, Corr (M.cfgAt k) (stepn (toC M) k (InitES h))
  | 0 => by
    simp only [Corr, TM.cfgAt, Function.iterate_zero, id, Cfg.init, h, dite_eq_left, stepn, InitES]
    simp [view]; rfl
  | k + 1 => by
    have ih := corr_at M k
    rw [stepn_succ']
    unfold TM.cfgAt at ih ⊢
    rw [Function.iterate_succ_apply']
    generalize (M.step)^[k] (Cfg.init n) = c at ih ⊢
    generalize stepn (toC M) k (InitES h) = o at ih ⊢
    rcases c with ⟨_ | q, T, hd⟩
    · simp only [Corr] at ih; subst ih; simp [Corr, TM.step]
    · simp only [Corr] at ih; subst ih
      simp only [Option.bind_some, step, TM.step, toC, view]
      rcases hM : M q (T hd) with ⟨w, d, _ | q'⟩
      · simp [Corr]
      · simp only [Corr]
        rw [← tape_move_view]; rfl

theorem visits_iff (M : TM n) (q : Fin n) (k : ℕ) :
    VisitsAt h (toC M) q k ↔ k ∈ BeepTM.beepSet (M, q) := by
  have hc := corr_at h M k
  simp only [VisitsAt, BeepTM.beepSet, Set.mem_ofPred_eq]
  revert hc
  generalize M.cfgAt k = c
  rcases c with ⟨_ | q', T, hd⟩ <;> intro hc <;> simp only [Corr] at hc <;> rw [hc]
  · simp
  · simp

theorem quietAfter_iff (M : TM n) (q : Fin n) (s : ℕ) :
    QuietAfter h (toC M) q s ↔ BeepTM.QuasiHalts (M, q) ∧ BeepTM.lastBeep (M, q) = s := by
  simp only [QuietAfter, visits_iff]
  constructor
  · rintro ⟨hs, hmax⟩
    have hsub : BeepTM.beepSet (M, q) ⊆ Set.Iic s := fun k hk => by
      by_contra hc; exact hmax k (lt_of_not_ge hc) hk
    have hq : BeepTM.QuasiHalts (M, q) := ⟨(Set.finite_Iic s).subset hsub, ⟨s, hs⟩⟩
    refine ⟨hq, le_antisymm (csSup_le ⟨s, hs⟩ hsub) (le_lastBeep hq hs)⟩
  · rintro ⟨hq, rfl⟩
    refine ⟨Nat.sSup_mem hq.2 hq.1.bddAbove, fun k hk hb => ?_⟩
    have := le_lastBeep hq hb; omega

theorem attains_iff (M : TM n) (B : ℕ) :
    Attains h (toC M) B ↔ ∃ q, BeepTM.QuasiHalts (M, q) ∧ BeepTM.lastBeep (M, q) + 1 = B := by
  simp only [Attains, quietAfter_iff]
  constructor
  · rintro ⟨q, s, ⟨hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, _, ⟨hq, rfl⟩, rfl⟩

/-- **Our `BBBlit n` is exactly the Coq-style BBB value for `n`-state machines.** -/
theorem BBBlit_is : BBB_is h (BBBlit n) := by
  have hfin : BddAbove ((fun B : BeepTM n => B.lastBeep + 1) '' {B | B.QuasiHalts}) :=
    ((Set.finite_range _).subset (Set.image_subset_range _ _)).bddAbove
  -- the machine halting at once, beep state 0, quasihalts
  have hne : ((fun B : BeepTM n => B.lastBeep + 1) '' {B | B.QuasiHalts}).Nonempty := by
    refine ⟨_, Set.mem_image_of_mem _ (show BeepTM.QuasiHalts (haltM n, ⟨0, h⟩) from ?_)⟩
    have hb : BeepTM.beepSet (haltM n, ⟨0, h⟩) ⊆ {0} := by
      intro k hk
      simp only [BeepTM.beepSet, Set.mem_ofPred_eq] at hk
      rcases k with _ | k
      · rfl
      · exfalso
        have h1 : ((haltM n).cfgAt 1).state = none := by
          simp [TM.cfgAt, TM.step, Cfg.init, h, haltM]
        have : ∀ j, ((haltM n).cfgAt (j + 1)).state = none := by
          intro j; induction j with
          | zero => exact h1
          | succ j ih =>
            unfold TM.cfgAt at ih ⊢
            rw [Function.iterate_succ_apply', TM.step]
            generalize (haltM n).step^[j + 1] (Cfg.init n) = c at ih ⊢
            simp [ih]
        rw [this k] at hk; cases hk
    exact ⟨(Set.finite_singleton 0).subset hb, ⟨0, by simp [BeepTM.beepSet, TM.cfgAt, Cfg.init, h]⟩⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨M, q⟩, hq, he⟩ := Nat.sSup_mem hne hfin
    exact ⟨toC M, (attains_iff h M _).mpr ⟨q, hq, by rw [BBBlit]; exact he⟩⟩
  · intro tm B' hB'
    rw [← toC_ofC tm] at hB'
    obtain ⟨q, hq, rfl⟩ := (attains_iff h (ofC tm) B').mp hB'
    exact le_csSup hfin ⟨(ofC tm, q), hq, rfl⟩

/-! ## BB in the same model

A Coq-model machine halts after `t` steps if the configuration with index `t` does not
exist (the step reading an undefined transition counts, so `1RB1LB_1LA---` takes 6). -/

theorem haltsIn_iff (M : TM n) (t : ℕ) : HaltsIn h (toC M) t ↔ M.HaltsBy t := by
  have hc := corr_at h M t
  simp only [HaltsIn, TM.HaltsBy]
  revert hc
  generalize M.cfgAt t = c
  rcases c with ⟨_ | q', T, hd⟩ <;> intro hc <;> simp only [Corr] at hc <;> rw [hc] <;> simp

theorem rt_spec (M : TM n) (hM : M.Halts) : M.HaltsBy M.rt ∧ ∀ t < M.rt, ¬ M.HaltsBy t := by
  unfold TM.rt; rw [dite_eq_left hM]
  have e : @Nat.find _ (fun a => Classical.propDecidable (M.HaltsBy a)) hM = Nat.find hM :=
    @Nat.find_congr' M.HaltsBy M.HaltsBy (fun a => Classical.propDecidable _) _ hM hM Iff.rfl
  rw [e]
  exact ⟨Nat.find_spec hM, fun t ht => Nat.find_min hM ht⟩

theorem BB_is_BB : BB_is h (BB n) := by
  have hmem : BB n ∈ rtsTM n := Finset.max'_mem _ (rtsTM_nonempty n)
  refine ⟨?_, fun tm t ht hmin => ?_⟩
  · simp only [rtsTM, Finset.mem_image, Finset.mem_filter] at hmem
    obtain ⟨M, ⟨-, hM⟩, hrt⟩ := hmem
    obtain ⟨h1, h2⟩ := rt_spec M hM
    rw [hrt] at h1 h2
    exact ⟨toC M, (haltsIn_iff h M _).mpr h1, fun t' ht' => by rw [haltsIn_iff]; exact h2 t' ht'⟩
  · rw [← toC_ofC tm] at ht hmin
    rw [haltsIn_iff] at ht
    have hH : (ofC tm).Halts := ⟨t, ht⟩
    obtain ⟨h1, h2⟩ := rt_spec (ofC tm) hH
    have : (ofC tm).rt = t := by
      rcases lt_trichotomy (ofC tm).rt t with hlt | heq | hgt
      · exact absurd ((haltsIn_iff h _ _).mpr h1) (hmin _ hlt)
      · exact heq
      · exact absurd ht (h2 t hgt)
    rw [← this]; exact rt_le_BB _ hH

/-- The main explicit result, stated with the Coq-style BBB value. -/
theorem iterBB_lt_coqBBB : ∀ N (hN : 45 ≤ N), ∃ B, @BBB_is N (Nat.lt_of_lt_of_le (Nat.succ_pos 44) hN) B ∧
    BB^[BB N] N < B := fun N hN =>
  ⟨BBBlit N, BBBlit_is (by omega), Sub.BBBlit_gt_iterBB_45 N hN⟩

theorem BBB_is_unique {B B' : ℕ} (h1 : BBB_is h B) (h2 : BBB_is h B') : B = B' := by
  obtain ⟨⟨tm, ha⟩, hle⟩ := h1
  obtain ⟨⟨tm', ha'⟩, hle'⟩ := h2
  exact le_antisymm (hle' tm B ha) (hle tm' B' ha')

theorem BB_is_unique {B B' : ℕ} (h1 : BB_is h B) (h2 : BB_is h B') : B = B' := by
  obtain ⟨⟨tm, ha, hm⟩, hle⟩ := h1
  obtain ⟨⟨tm', ha', hm'⟩, hle'⟩ := h2
  exact le_antisymm (hle' tm B ha hm) (hle tm' B' ha' hm')

theorem one_le_BB (k : ℕ) (hk : 0 < k) : 1 ≤ BB k := by
  have hH := haltM_halts k
  have hrt : (haltM k).rt = 1 := by
    obtain ⟨h1, h2⟩ := rt_spec (haltM k) hH
    have h0 : ¬ (haltM k).HaltsBy 0 := by simp [TM.HaltsBy, TM.cfgAt, Cfg.init, hk]
    have : (haltM k).HaltsBy 1 := by
      simp [TM.HaltsBy, TM.cfgAt, TM.step, Cfg.init, hk, haltM]
    rcases Nat.lt_or_ge (haltM k).rt 1 with hl | hl
    · exact absurd (by rwa [show (haltM k).rt = 0 by omega] at h1) h0
    · exact le_antisymm (not_lt.mp fun hlt => h2 1 hlt this) hl
  rw [← hrt]; exact rt_le_BB _ hH

/-- **Main result, stated purely with the definitions of `BBB/Spec.lean`.** -/
theorem main_45 :
    ∀ (N : ℕ) (hN : 45 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 45) hN) B → bb^[bb N] N < B := by
  intro N hN bb hbb B hB
  have e : ∀ k, 0 < k → bb k = BB k := fun k hk => BB_is_unique hk (hbb k hk) (BB_is_BB hk)
  have it : ∀ j x, 0 < x → bb^[j] x = BB^[j] x := by
    intro j; induction j with
    | zero => intro x _; rfl
    | succ j ih =>
      intro x hx
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e x hx]
      exact ih _ (lt_of_lt_of_le Nat.zero_lt_one (one_le_BB x hx))
  rw [e N (by omega), it _ _ (by omega), BBB_is_unique (by omega) hB (BBBlit_is (by omega))]
  exact Sub.BBBlit_gt_iterBB_45 N hN

theorem main_46 :
    ∀ (N : ℕ) (hN : 46 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 46) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_47 :
    ∀ (N : ℕ) (hN : 47 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 47) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_48 :
    ∀ (N : ℕ) (hN : 48 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 48) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_49 :
    ∀ (N : ℕ) (hN : 49 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 49) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_50 :
    ∀ (N : ℕ) (hN : 50 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 50) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_52 :
    ∀ (N : ℕ) (hN : 52 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 52) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_53 :
    ∀ (N : ℕ) (hN : 53 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 53) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_54 :
    ∀ (N : ℕ) (hN : 54 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 54) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_55 :
    ∀ (N : ℕ) (hN : 55 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 55) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_56 :
    ∀ (N : ℕ) (hN : 56 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 56) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_57 :
    ∀ (N : ℕ) (hN : 57 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 57) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_58 :
    ∀ (N : ℕ) (hN : 58 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 58) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_60 :
    ∀ (N : ℕ) (hN : 60 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 60) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_61 :
    ∀ (N : ℕ) (hN : 61 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 61) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_62 :
    ∀ (N : ℕ) (hN : 62 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 62) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_63 :
    ∀ (N : ℕ) (hN : 63 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 63) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_64 :
    ∀ (N : ℕ) (hN : 64 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 64) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

theorem main_65 :
    ∀ (N : ℕ) (hN : 65 ≤ N) (bb : ℕ → ℕ), (∀ k (hk : 0 < k), BB_is hk (bb k)) →
      ∀ B : ℕ, BBB_is (lt_of_lt_of_le (by decide : 0 < 65) hN) B → bb^[bb N] N < B :=
  fun N hN => main_45 N (by omega)

/-- The theorem in the trusted specification. -/
theorem main : MainStatement := main_45

/-- The stronger bound, with the hypotheses spelled out. -/
theorem main_coq (N : ℕ) (hN : 45 ≤ N) (bb : ℕ → ℕ)
    (hbb : ∀ k (hk : 0 < k), BB_is hk (bb k)) (B : ℕ) (hB : @BBB_is N (Nat.lt_of_lt_of_le (Nat.succ_pos 44) hN) B) :
    bb^[bb N] N < B :=
  main_45 N hN bb hbb B hB

end Coq
end BBB
