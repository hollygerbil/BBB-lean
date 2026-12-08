import BBB.V2TMcode
import BBB.Bits

/-!
# V2: dominance of the final chain value

Designed by Claude (Anthropic) under Alon Yuval's direction.
`BB` is monotone (padding), `Lb y ≤ 2 ^ y` for `y ≥ 64`, hence `BB y ≤ Γ y` there, and
`BB^[BB N] N ≤ Ffin` for every `N ≤ 399`.
-/

namespace BBB
namespace V2

open Classical

section mono

/-- Two machines halting at the same times have the same runtime. -/
theorem rt_eq_of_iff {a b : ℕ} (M : TM a) (M' : TM b) (h : ∀ t, M.HaltsBy t ↔ M'.HaltsBy t) :
    (M.Halts ↔ M'.Halts) ∧ M.rt = M'.rt := by
  have hH : M.Halts ↔ M'.Halts := ⟨fun ⟨t, ht⟩ => ⟨t, (h t).1 ht⟩, fun ⟨t, ht⟩ => ⟨t, (h t).2 ht⟩⟩
  refine ⟨hH, ?_⟩
  by_cases hM : M.Halts
  · have hM' := hH.1 hM
    simp only [TM.rt, hM, hM', dite_true]
    apply le_antisymm
    · convert Nat.find_min' hM ((h _).2 (Nat.find_spec hM')) using 2 <;> congr
    · convert Nat.find_min' hM' ((h _).1 (Nat.find_spec hM)) using 2 <;> congr
  · have hM' : ¬ M'.Halts := fun x => hM (hH.2 x)
    simp [TM.rt, hM, hM']

/-- A TM as a GTM on `Fin k`. -/
noncomputable def ofTM {k : ℕ} (M : TM k) (hk : 0 < k) : GTM (Fin k) := ⟨M, ⟨0, hk⟩⟩

theorem cfgAt_ofTM {k : ℕ} (M : TM k) (hk : 0 < k) (t : ℕ) :
    (ofTM M hk).cfgAt t = ⟨(M.cfgAt t).state, (M.cfgAt t).tape, (M.cfgAt t).head⟩ := by
  induction t with
  | zero => simp [GTM.cfgAt, TM.cfgAt, GTM.init, Cfg.init, hk, ofTM]
  | succ t ih =>
    simp only [GTM.cfgAt, TM.cfgAt, Function.iterate_succ_apply'] at ih ⊢
    rw [ih]
    rcases h : (M.step^[t] (Cfg.init k)).state with _ | q
    · simp [GTM.step, TM.step, h]
    · simp only [GTM.step, TM.step, h, ofTM]; congr

theorem BB_le_add (k d : ℕ) : BB k ≤ BB (k + d) := by
  have hmem : BB k ∈ rtsTM k := Finset.max'_mem _ (rtsTM_nonempty k)
  obtain ⟨M, hM, hrt⟩ := Finset.mem_image.mp hmem
  have hH := (Finset.mem_filter.mp hM).2
  rw [← hrt]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : M.HaltsBy 0 := by simp [TM.HaltsBy, TM.cfgAt, Cfg.init]
    have : M.rt = 0 := by
      simp only [TM.rt, hH, dite_true]
      exact Nat.le_zero.mp (by convert Nat.find_min' hH h0 using 2 <;> congr)
    omega
  · set G := (ofTM M hk).pad d
    have hiff : ∀ t, M.HaltsBy t ↔ G.toTM.HaltsBy t := by
      intro t
      simp only [TM.HaltsBy, G, GTM.cfgAt_toTM, GTM.mapCfg, GTM.cfgAt_pad, cfgAt_ofTM]
      cases (M.cfgAt t).state <;> simp
    obtain ⟨hHH, hrt'⟩ := rt_eq_of_iff M G.toTM hiff
    have key : ∀ n (M' : TM n), M'.Halts → n = k + d → M'.rt ≤ BB (k + d) := by
      rintro n M' h rfl; exact rt_le_BB M' h
    have := key _ G.toTM (hHH.1 hH) (by simp)
    omega

theorem BB_mono {k k' : ℕ} (h : k ≤ k') : BB k ≤ BB k' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact BB_le_add k d

end mono

section bounds

theorem Lb_le : ∀ y, 64 ≤ y → Lb y ≤ 2 ^ y := by
  intro y hy
  induction y, hy using Nat.le_induction with
  | base => norm_num [Lb, nS]
  | succ y hy ih =>
    rw [pow_succ]
    have : Lb (y + 1) ≤ 2 * Lb y := by unfold Lb nS; nlinarith
    omega

theorem Γ_mono {y y' : ℕ} (h : y ≤ y') : Γ y ≤ Γ y' := by
  unfold Γ
  apply Finset.sup_mono
  apply Finset.range_mono
  exact Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.pow_le_pow_right (show 0 < 2 by norm_num) h)

theorem BB_le_Γ_self {y : ℕ} (hy : 64 ≤ y) : BB y ≤ Γ y := BB_le_Γ (Lb_le y hy)

theorem X1_eq : X1 = Γ (Γ (Γ 3)) := by simp [X1, Function.iterate_succ_apply']

theorem Γ3 : 16 ≤ Γ 3 := by have := Γ_ge 3 (by norm_num); norm_num at this; exact this

theorem Γ16 : 4 ^ 15 ≤ Γ (Γ 3) := le_trans (Γ_ge 16 (by norm_num)) (Γ_mono Γ3)

theorem X1_ge_BB399 : BB 399 ≤ X1 := by
  have aux : ∀ x, 399 ≤ x → BB 399 ≤ Γ x := fun x hx =>
    BB_le_Γ (le_trans (Lb_le 399 (by norm_num)) (Nat.pow_le_pow_right (show 0 < 2 by norm_num) hx))
  rw [X1_eq]
  exact le_trans (aux _ (by norm_num)) (Γ_mono Γ16)

theorem X1_ge : 4 ^ 15 ≤ X1 := by
  rw [X1_eq]; exact le_trans Γ16 (growth _ (le_trans (by norm_num) Γ16))

/-- **Dominance.** For `N ≤ 399`, `BB^[BB N] N ≤ Ffin`. -/
theorem dom (N : ℕ) (hN : N ≤ 399) : BB^[BB N] N ≤ Ffin := by
  have h3 : 3 ≤ X1 := le_trans (by norm_num) X1_ge
  have key : ∀ j, BB^[j] N ≤ Γ^[j] X1 := by
    intro j
    induction j with
    | zero => simp only [Function.iterate_zero, id]; exact le_trans (by omega) X1_ge
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine le_trans (BB_mono ih) (BB_le_Γ_self ?_)
      exact le_trans (le_trans (by norm_num) X1_ge) (iter_mono growth h3 (Nat.zero_le j))
  refine le_trans (key _) (iter_mono growth h3 ?_)
  exact le_trans (BB_mono hN) X1_ge_BB399

end bounds

end V2
end BBB
