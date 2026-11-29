import BBB.CM
import BBB.Rounds

/-!
# From a counter program to the main theorem

* `writer n` (`n + 2` states) writes `n` ones on cells `0..n-1` and returns the head
  to 0. Read in the column layout this is the register file `raw R n`
  (`raw R n i = #{b ≥ 0 | b*R + i < n}`), so `n = Σ_i raw R n i`.
* `progBody P f` runs program `P`, then tests flag register `f`.

`BBB_ge_of_prog`: if a single counter program `P` (independent of `n`) has, for
every `n`, a run sequence `r 0 = raw R n`, `P : r t ⇒ r (t+1)` whose flag after
round `t` is nonzero exactly when `beepB S (inp n) t`, then
`BBB (n + c) ≥` runtime of `S^BB`, with `c = 2 + (card P.St + card TestSt) + 2`.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

namespace BBB

open Frag

/-! ## The writer -/

def ones (n : ℕ) (p : ℤ) : Bool := decide (0 ≤ p ∧ p < n)

def writer (n : ℕ) : Frag (Fin n ⊕ Bool) Unit where
  δ
    | .inl j, _ => (true, true,
        if h : j.val + 1 < n then .inl (.inl ⟨j.val + 1, h⟩) else .inl (.inr false))
    | .inr false, _ => (false, false, .inl (.inr true))
    | .inr true, s => if s then (s, false, .inl (.inr true)) else (s, true, .inr ())
  start := if h : 0 < n then .inl ⟨0, h⟩ else .inr false

theorem ones_succ (j : ℕ) : Function.update (ones j) (j : ℤ) true = ones (j + 1) := by
  funext p
  by_cases hp : p = j
  · subst hp; simp [ones]
  · rw [Function.update_of_ne hp]; simp only [ones]; push_cast
    apply decide_eq_decide.mpr; omega

theorem writer_ret2 (n : ℕ) : ∀ (d : ℕ) (p : ℤ), p = -1 + d → p < n →
    (writer n).Runs (.inr true) (ones n) p (d + 1) () (ones n) 0
  | 0, p, hp, _ => by
    have hs : ones n p = false := by simp [ones]; omega
    have hδ : (writer n).δ (.inr true) (ones n p) = (ones n p, true, .inr ()) := by rw [hs]; rfl
    have := Runs.one hδ
    rw [Function.update_eq_self] at this
    simpa [moveHead, hp] using this
  | d + 1, p, hp, hpn => by
    have hs : ones n p = true := by simp [ones]; push_cast at hp; omega
    have hδ : (writer n).δ (.inr true) (ones n p) = (ones n p, false, .inl (.inr true)) := by
      rw [hs]; rfl
    refine Runs.cons' hδ ?_
    exact writer_ret2 n d (p - 1) (by push_cast at hp; omega) (by omega)

theorem writer_ret (n : ℕ) :
    ∃ K, (writer n).Runs (.inr false) (ones n) n K () (ones n) 0 := by
  have hu : Function.update (ones n) (n : ℤ) false = ones n :=
    Function.update_eq_self_iff.mpr (by simp [ones])
  have h := writer_ret2 n n ((n : ℤ) - 1) (by ring) (by omega)
  refine ⟨n + 1 + 1, Runs.cons (q' := .inr true) (w := false) (d := false) rfl ?_⟩
  rw [hu]; exact h

theorem writer_fill (n : ℕ) : ∀ (d j : ℕ) (hj : j < n), j + d + 1 = n →
    ∃ K, (writer n).Runs (.inl ⟨j, hj⟩) (ones j) j K () (ones n) 0
  | 0, j, hj, hd => by
    have hδ : (writer n).δ (.inl ⟨j, hj⟩) (ones j j) = (true, true, .inl (.inr false)) := by
      show (true, true, if h : j + 1 < n then _ else _) = _
      rw [dite_eq_right (by omega)]
    obtain ⟨K, hK⟩ := writer_ret n
    refine ⟨K + 1, Runs.cons hδ ?_⟩
    rw [ones_succ, show j + 1 = n by omega]
    have hm : moveHead true (j : ℤ) = n := by simp [moveHead]; omega
    rw [hm]; exact hK
  | d + 1, j, hj, hd => by
    obtain ⟨K, hK⟩ := writer_fill n d (j + 1) (by omega) (by omega)
    have hδ : (writer n).δ (.inl ⟨j, hj⟩) (ones j j) =
        (true, true, .inl (.inl ⟨j + 1, by omega⟩)) := by
      show (true, true, if h : j + 1 < n then _ else _) = _
      rw [dite_eq_left (by omega)]
    refine ⟨K + 1, Runs.cons hδ ?_⟩
    rw [ones_succ]
    simpa [moveHead] using hK

theorem writer_runs (n : ℕ) :
    ∃ K, (writer n).Runs (writer n).start (fun _ => false) 0 K () (ones n) 0 := by
  have h0 : (fun _ : ℤ => false) = ones 0 := by funext p; simp [ones]
  rw [h0]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨K, hK⟩ := writer_ret 0
    exact ⟨K, by simpa [writer] using hK⟩
  · obtain ⟨K, hK⟩ := writer_fill n (n - 1) 0 hn (by omega)
    exact ⟨K, by simpa [writer, hn] using hK⟩

theorem card_writer (n : ℕ) : Fintype.card (Fin n ⊕ Bool) = n + 2 := by simp

/-! ## Raw registers -/

variable {R : ℕ} [NeZero R]

/-- Registers read off `n` consecutive ones. -/
def raw (R : ℕ) (n : ℕ) (i : Fin R) : ℕ := (n + R - 1 - i) / R

theorem ones_eq_tapeOf (n : ℕ) : ones n = tapeOf R (raw R n) := by
  funext p
  have hR := R_pos (R := R)
  have hd := decomp (R := R) p
  simp only [ones, tapeOf, raw]
  by_cases h0 : 0 ≤ p
  · have hb : 0 ≤ p / R := Int.ediv_nonneg h0 hR.le
    simp only [h0, true_and, decide_true, Bool.true_and]
    apply decide_eq_decide.mpr
    set b := (p / R).toNat with hbdef
    set i := (offOf R p).val with hidef
    have hi : i < R := (offOf R p).isLt
    have hpb : p = (b : ℤ) * R + i := by rw [hd]; simp [hbdef, hidef, Int.toNat_of_nonneg hb]
    have : (b : ℤ) * R + i < n ↔ b * R + i < n := by constructor <;> intro h <;> exact_mod_cast h
    rw [hpb, this]
    have key : b < (n + R - 1 - i) / R ↔ (b + 1) * R ≤ n + R - 1 - i := by
      rw [← Nat.le_div_iff_mul_le (NeZero.pos R)]; omega
    rw [key, Nat.add_mul, one_mul]
    omega
  · simp [h0]

/-! ## Program body and the reduction -/

/-- Run `P`, then report whether flag register `f` is nonzero. -/
def progBody (P : Prog R) (f : Fin R) : Frag (P.St ⊕ TestSt R) Bool :=
  Frag.wire P.compile (testF f) fun _ => .inl (testF f).start

theorem progBody_runs (P : Prog R) (f : Fin R) {r r' : Fin R → ℕ} (he : P.Eval r r') :
    ∃ K, (progBody P f).Runs (progBody P f).start (tapeOf R r) 0 K (decide (0 < r' f))
      (tapeOf R r') 0 := by
  obtain ⟨K1, h1⟩ := Prog.compile_correct he
  obtain ⟨K2, h2⟩ := testF_runs f r'
  exact ⟨K1 + K2, Frag.Runs.wire_through _ _ _ h1 rfl h2⟩

/-- **Main theorem, counter-program form.** -/
theorem BBB_ge_of_prog (S : OracleMachine) (inp : ℕ → S.Cfg) (P : Prog R) (f : Fin R)
    (hseq : ∀ n, ∃ r : ℕ → Fin R → ℕ, r 0 = raw R n ∧
      ∀ t, P.Eval (r t) (r (t + 1)) ∧ decide (0 < r (t + 1) f) = beepB S (inp n) t)
    (n F : ℕ) {res} (htrue : run S (fun k => some (BB k)) F (inp n) = some res) :
    Below res (BBB (n + (2 + (Fintype.card (P.St ⊕ TestSt R) + 2)))) := by
  refine BBB_ge_of_body S inp (progBody P f) 2 (fun n => ?_) n F htrue
  obtain ⟨r, hr0, hrt⟩ := hseq n
  have hb : ∀ t, ∃ K, (progBody P f).Runs (progBody P f).start (tapeOf R (r t)) 0 K
      (beepB S (inp n) t) (tapeOf R (r (t + 1))) 0 := fun t => by
    rw [← (hrt t).2]; exact progBody_runs P f (hrt t).1
  choose k hk using hb
  obtain ⟨kw, hkw⟩ := writer_runs n
  refine ⟨Fin n ⊕ Bool, inferInstance, inferInstance, writer n, card_writer n,
    fun t => (tapeOf R (r t), 0), k, kw, ?_, hk⟩
  show (writer n).Runs _ _ 0 kw () (tapeOf R (r 0)) 0
  rw [hr0, ← ones_eq_tapeOf]; exact hkw

/-! ## Final form: init program in the writer, flag cleared after the test -/

/-- Writer followed by a fixed initialisation program. -/
def initWriter (n : ℕ) (Pi : Prog R) : Frag ((Fin n ⊕ Bool) ⊕ Pi.St) Unit :=
  Frag.wire (writer n) Pi.compile fun _ => .inl Pi.compile.start

/-- Run `P`, test flag `f`, then decrement `f` (in both branches). -/
def clrBody (P : Prog R) (f : Fin R) :
    Frag (P.St ⊕ (TestSt R ⊕ (DecSt R ⊕ DecSt R))) Bool :=
  Frag.wire P.compile
    (Frag.wire (testF f)
      (Frag.wire ((decF f).mapExit fun _ => false) ((decF f).mapExit fun _ => true) .inr)
      fun b => if b then .inl (.inr (decF f).start) else .inl (.inl (decF f).start))
    fun _ => .inl (.inl (testF f).start)

theorem clrBody_runs (P : Prog R) (f : Fin R) {r r' : Fin R → ℕ} (he : P.Eval r r') :
    ∃ K, (clrBody P f).Runs (clrBody P f).start (tapeOf R r) 0 K (decide (0 < r' f))
      (tapeOf R (Function.update r' f (r' f - 1))) 0 := by
  obtain ⟨K1, h1⟩ := Prog.compile_correct he
  obtain ⟨K2, h2⟩ := testF_runs f r'
  obtain ⟨K3, h3⟩ := decF_runs f r'
  refine ⟨K1 + (K2 + K3), Frag.Runs.wire_through _ _ _ h1 rfl ?_⟩
  cases hb : decide (0 < r' f)
  · rw [hb] at h2
    exact Frag.Runs.wire_through _ _ _ h2 rfl
      (Frag.Runs.wire_out _ _ _ (h3.mapExit fun _ => false) rfl)
  · rw [hb] at h2
    exact Frag.Runs.wire_through _ _ _ h2 rfl
      (Frag.Runs.wire_right _ _ _ (h3.mapExit fun _ => true))

/-- **Main theorem, final program form.** Everything is now about counter
programs: an init program `Pi` and a round program `P`, both independent of `n`. -/
theorem BBB_ge_of_progs (S : OracleMachine) (inp : ℕ → S.Cfg) (Pi P : Prog R) (f : Fin R)
    (hseq : ∀ n, ∃ r : ℕ → Fin R → ℕ, Pi.Eval (raw R n) (r 0) ∧
      ∀ t, ∃ r', P.Eval (r t) r' ∧ r (t + 1) = Function.update r' f (r' f - 1) ∧
        decide (0 < r' f) = beepB S (inp n) t)
    (n F : ℕ) {res} (htrue : run S (fun k => some (BB k)) F (inp n) = some res) :
    Below res (BBB (n + ((2 + Fintype.card Pi.St) +
      (Fintype.card (P.St ⊕ (TestSt R ⊕ (DecSt R ⊕ DecSt R))) + 2)))) := by
  refine BBB_ge_of_body S inp (clrBody P f) (2 + Fintype.card Pi.St) (fun n => ?_) n F htrue
  obtain ⟨r, hr0, hrt⟩ := hseq n
  have hb : ∀ t, ∃ K, (clrBody P f).Runs (clrBody P f).start (tapeOf R (r t)) 0 K
      (beepB S (inp n) t) (tapeOf R (r (t + 1))) 0 := fun t => by
    obtain ⟨r', he, hnext, hflag⟩ := hrt t
    rw [← hflag, hnext]; exact clrBody_runs P f he
  choose k hk using hb
  obtain ⟨kw, hkw⟩ := writer_runs n
  obtain ⟨ki, hki⟩ := Prog.compile_correct hr0
  refine ⟨(Fin n ⊕ Bool) ⊕ Pi.St, inferInstance, inferInstance, initWriter n Pi,
    by simp [Fintype.card_sum]; omega, fun t => (tapeOf R (r t), 0), k, kw + ki, ?_, hk⟩
  rw [ones_eq_tapeOf (R := R)] at hkw
  exact Frag.Runs.wire_through _ _ _ hkw rfl hki

end BBB
