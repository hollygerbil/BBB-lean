import BBB.Body

/-!
# Generic reduction: arbitrary beep-bit sequences

The main chain (`BBB_ge_of_progs`) is phrased for the oracle simulation `beepB`.
Here the same machine construction (writer + init program + round program + flag
test) is used with an *arbitrary* round bit `b t`: if `b` is eventually false, every
round `t0` with `b t0 = true` satisfies `t0 < BBB (n + c)`.
-/

namespace BBB

theorem lt_BBB_of_times {N : ℕ} (B : BeepTM N) (time : ℕ → ℕ) (hmono : StrictMono time)
    (hpos : 0 < time 0) (b : ℕ → Bool)
    (hiff : ∀ τ, τ ∈ B.beepSet ↔ ∃ t, b t = true ∧ τ = time t)
    (hfin : ∃ T, ∀ t > T, b t = false) {t0 : ℕ} (hb : b t0 = true) : t0 < BBB N := by
  obtain ⟨T, hT⟩ := hfin
  have hsub : B.beepSet ⊆ time '' Set.Iic T := by
    intro τ hτ
    obtain ⟨t, hbt, rfl⟩ := (hiff τ).mp hτ
    refine ⟨t, ?_, rfl⟩
    by_contra hc
    have := hT t (lt_of_not_ge hc)
    simp_all
  have hq : B.QuasiHalts :=
    ⟨((Set.finite_Iic T).image time).subset hsub, ⟨time t0, (hiff _).mpr ⟨t0, hb, rfl⟩⟩⟩
  have h1 : time t0 ≤ B.lastBeep := le_lastBeep hq ((hiff _).mpr ⟨t0, hb, rfl⟩)
  have h2 : t0 < time t0 := by
    have : ∀ t, t + time 0 ≤ time t := fun t => by
      induction t with
      | zero => simp
      | succ t ih => have := hmono (show t < t + 1 by omega); omega
    have := this t0; omega
  have h3 := lastBeep_le_BBB hq
  omega

theorem lt_BBB_of_GTM {Λ : Type} [Fintype Λ] [DecidableEq Λ] (M : GTM Λ) (qb : Λ)
    (time : ℕ → ℕ) (hmono : StrictMono time) (hpos : 0 < time 0) (b : ℕ → Bool)
    (hiff : ∀ τ, (M.cfgAt τ).state = some qb ↔ ∃ t, b t = true ∧ τ = time t)
    (hfin : ∃ T, ∀ t > T, b t = false) {t0 : ℕ} (hb : b t0 = true) :
    t0 < BBB (Fintype.card Λ) :=
  lt_BBB_of_times (M.toTM, M.enum qb) time hmono hpos b
    (by rw [GTM.beepSet_toTM]; exact hiff) hfin hb

/-! ## Padding with unreachable states -/

namespace GTM
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- `M` with `d` extra unreachable states. -/
def pad (M : GTM Λ) (d : ℕ) : GTM (Λ ⊕ Fin d) where
  δ
    | .inl q, s => let a := M.δ q s; (a.1, a.2.1, a.2.2.map .inl)
    | .inr _, _ => (false, false, none)
  start := .inl M.start

theorem cfgAt_pad (M : GTM Λ) (d : ℕ) (t : ℕ) :
    (M.pad d).cfgAt t = ⟨(M.cfgAt t).state.map .inl, (M.cfgAt t).tape, (M.cfgAt t).head⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [cfgAt, Function.iterate_succ_apply'] at ih ⊢
    rw [ih]
    rcases h : (M.step^[t] M.init).state with _ | q
    · simp [step, h]
    · simp only [step, h, pad]; rfl

end GTM

theorem lt_BBB_of_GTM_le {Λ : Type} [Fintype Λ] [DecidableEq Λ] (M : GTM Λ) (qb : Λ)
    (time : ℕ → ℕ) (hmono : StrictMono time) (hpos : 0 < time 0) (b : ℕ → Bool)
    (hiff : ∀ τ, (M.cfgAt τ).state = some qb ↔ ∃ t, b t = true ∧ τ = time t)
    (hfin : ∃ T, ∀ t > T, b t = false) {t0 : ℕ} (hb : b t0 = true) {N : ℕ}
    (hN : Fintype.card Λ ≤ N) : t0 < BBB N := by
  have := lt_BBB_of_GTM (M.pad (N - Fintype.card Λ)) (.inl qb) time hmono hpos b
    (fun τ => by
      rw [GTM.cfgAt_pad, ← hiff]
      rcases (M.cfgAt τ).state with _ | q <;> simp) hfin hb
  simpa [Fintype.card_sum, show Fintype.card Λ + (N - Fintype.card Λ) = N by omega] using this

section body
variable {Λw Λ : Type} [Fintype Λw] [DecidableEq Λw] [Fintype Λ] [DecidableEq Λ]

theorem lt_BBB_of_body (W : Frag Λw Unit) (Body : Frag Λ Bool)
    (T : ℕ → (ℤ → Bool) × ℤ) (k : ℕ → ℕ) (b : ℕ → Bool) (kw : ℕ)
    (hW : W.Runs W.start (fun _ => false) 0 kw () (T 0).1 (T 0).2)
    (hB : ∀ t, Body.Runs Body.start (T t).1 (T t).2 (k t) (b t) (T (t + 1)).1 (T (t + 1)).2)
    (hfin : ∃ T, ∀ t > T, b t = false) {t0 : ℕ} (hb : b t0 = true) {N : ℕ}
    (hN : Fintype.card Λw + (Fintype.card Λ + 2) ≤ N) : t0 < BBB N :=
  lt_BBB_of_GTM_le (topM W Body) beepQ (fun t => sT k b kw t + k t)
    (beepTime_strictMono hW hB) (Nat.add_pos_right _ (hB 0).pos) b (beep_iff hW hB) hfin hb
    (by simpa [Fintype.card_sum] using hN)

end body

variable {R : ℕ} [NeZero R]

/-- **Counter-program form.** An init program `Pi` (run once after the writer) and a
round program `P` with flag `f` (decremented after each round). If the flag sequence is
eventually zero, every round with a nonzero flag is `< BBB N` for every
`N ≥ n + c`. -/
theorem lt_BBB_of_progs (Pi P : Prog R) (f : Fin R) (n : ℕ) (r : ℕ → Fin R → ℕ)
    (b : ℕ → Bool) (hr0 : Pi.Eval (raw R n) (r 0))
    (hrt : ∀ t, ∃ r', P.Eval (r t) r' ∧ r (t + 1) = Function.update r' f (r' f - 1) ∧
        decide (0 < r' f) = b t)
    (hfin : ∃ T, ∀ t > T, b t = false) {t0 : ℕ} (hb : b t0 = true) {N : ℕ}
    (hN : n + ((2 + Fintype.card Pi.St) +
      (Fintype.card (P.St ⊕ (TestSt R ⊕ (DecSt R ⊕ DecSt R))) + 2)) ≤ N) : t0 < BBB N := by
  classical
  have hbr : ∀ t, ∃ K, (clrBody P f).Runs (clrBody P f).start (tapeOf R (r t)) 0 K
      (b t) (tapeOf R (r (t + 1))) 0 := fun t => by
    obtain ⟨r', he, hnext, hflag⟩ := hrt t
    rw [← hflag, hnext]; exact clrBody_runs P f he
  choose k hk using hbr
  obtain ⟨kw, hkw⟩ := writer_runs n
  obtain ⟨ki, hki⟩ := Prog.compile_correct hr0
  rw [ones_eq_tapeOf (R := R)] at hkw
  exact lt_BBB_of_body (initWriter n Pi) (clrBody P f) (fun t => (tapeOf R (r t), 0)) k b
    (kw + ki) (Frag.Runs.wire_through _ _ _ hkw rfl hki) hk hfin hb
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at hN ⊢; omega)

end BBB
