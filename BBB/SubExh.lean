import BBB.SubRound

/-!
# sub100: a guest run with bounded fuel halts or exhausts

Designed by Claude (Anthropic) under Alon Yuval's direction.

`exhaust`: for every nonempty program and fuel `F`, either the run halts with at most `F`
appends, or it reaches a configuration with `F` appends whose next command is an append
(command `1`, front `1`). Proof: otherwise the run is infinite with at most `F` appends. The
program counter follows a data-independent periodic orbit; if the orbit has no `0` command the
front stays `1` and every step appends; otherwise `|D| - appends` drops every period.
-/

namespace BBB
namespace Sub

open V2 Classical

def nextPc (p : List Bool) (q : ℕ) : ℕ := nx p (q + if p.getD q false then 2 else 1)

def BInv (p : List Bool) (s : BS) : Prop := s.pc < p.length ∧ s.D ≠ [] ∧ s.D.length ≤ 1 + s.app

theorem nx_lt {p : List Bool} (hp : p ≠ []) (q : ℕ) : nx p q < p.length := by
  unfold nx; split_ifs with h
  · exact h
  · exact List.length_pos_of_ne_nil hp

/-- Facts about one step. -/
theorem bstep_facts {p : List Bool} {s s' : BS} (h : bstep p s = some s') :
    s'.pc = nextPc p s.pc ∧
    s'.D.length + s.app ≤ s.D.length + s'.app ∧
    (p.getD s.pc false = false → s'.D.length + s.app + 1 ≤ s.D.length + s'.app) ∧
    (s'.app = s.app ∨ (s'.app = s.app + 1 ∧ p.getD s.pc false = true ∧ s.D.head? = some true)) ∧
    s'.D ≠ [] ∧ (s.D.length ≤ 1 + s.app → s'.D.length ≤ 1 + s'.app) := by
  obtain ⟨pc, D, app⟩ := s
  unfold bstep at h
  rcases hc : p.getD pc false with _ | _ <;> simp only [hc] at h
  · rcases D with _ | ⟨x, _ | ⟨y, D⟩⟩ <;> simp at h
    subst h
    refine ⟨by simp only [nextPc, hc]; rfl, by simp, fun _ => by simp, .inl rfl, by simp, ?_⟩
    simp; omega
  · rcases D with _ | ⟨x, D⟩
    · simp at h
    · cases x <;> simp at h <;> subst h
      · refine ⟨by simp only [nextPc, hc]; rfl, by simp, by simp, .inl rfl, by simp, by simp⟩
      · refine ⟨by simp only [nextPc, hc]; rfl, by simp; omega, by simp, .inr ⟨rfl, rfl, rfl⟩, by simp,
          by simp; omega⟩

theorem bN_succ (p : List Bool) (n : ℕ) : bN p (n + 1) = (bN p n).bind (bstep p) := by
  unfold bN
  rw [bRun_add]
  rcases bRun p n bs0 with _ | s
  · rfl
  · simp [bRun_one]

theorem binv_run {p : List Bool} (hp : p ≠ []) : ∀ n s, bN p n = some s → BInv p s
  | 0, s, h => by
    simp [bN, bRun] at h; subst h
    exact ⟨List.length_pos_of_ne_nil hp, by simp [bs0], by simp [bs0]⟩
  | n + 1, s', h => by
    rw [bN_succ] at h
    rcases hs : bN p n with _ | s
    · simp [hs] at h
    · simp only [hs, Option.bind_some] at h
      obtain ⟨i1, i2, i3⟩ := binv_run hp n s hs
      obtain ⟨f1, -, -, -, f5, f6⟩ := bstep_facts h
      exact ⟨by rw [f1]; exact nx_lt hp _, f5, f6 i3⟩

theorem ret {p : List Bool} : ∀ m q, p.length - q = m → q < p.length →
    ∃ t, 1 ≤ t ∧ (nextPc p)^[t] q = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro q hm hq
    by_cases h : q + (if p.getD q false then 2 else 1) < p.length
    · obtain ⟨t, ht, ht'⟩ := ih (p.length - (q + (if p.getD q false then 2 else 1)))
        (by split_ifs at h ⊢ <;> omega) _ rfl h
      refine ⟨t + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply]
      have : nextPc p q = q + (if p.getD q false then 2 else 1) := by
        unfold nextPc nx; rw [if_pos h]
      rw [this]; exact ht'
    · refine ⟨1, le_refl _, ?_⟩
      simp only [Function.iterate_one, nextPc, nx]; rw [if_neg h]

/-- **A bounded-fuel run halts or exhausts.** -/
theorem exhaust (p : List Bool) (hp : p ≠ []) (F : ℕ) :
    (∃ r, r ≤ F ∧ HaltsWith p r) ∨
    (∃ n s, bN p n = some s ∧ s.app = F ∧ p.getD s.pc false = true ∧ s.D.head? = some true) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hA, hB⟩ := hcon
  have claim : ∀ n, ∃ s, bN p n = some s ∧ s.app ≤ F := by
    intro n
    induction n with
    | zero => exact ⟨bs0, rfl, by simp [bs0]⟩
    | succ n ih =>
      obtain ⟨s, hs, ha⟩ := ih
      rw [bN_succ, hs, Option.bind_some]
      rcases h : bstep p s with _ | s'
      · exact absurd ⟨n, s, hs, h, rfl⟩ (hA s.app ha)
      · refine ⟨s', rfl, ?_⟩
        obtain ⟨-, -, -, f4, -⟩ := bstep_facts h
        rcases f4 with e | ⟨e, hc, hd⟩
        · omega
        · have : s.app ≠ F := fun e' => hB n s hs e' hc hd
          omega
  choose S hS hSF using claim
  have hS0 : S 0 = bs0 := by
    have := hS 0; unfold bN at this; simp only [bRun, Option.some.injEq] at this; exact this.symm
  have hstep : ∀ n, bstep p (S n) = some (S (n + 1)) := by
    intro n
    have := hS (n + 1)
    rw [bN_succ, hS n, Option.bind_some] at this
    exact this
  have hpc : ∀ n, (S n).pc = (nextPc p)^[n] 0 := by
    intro n
    induction n with
    | zero => rw [hS0]; rfl
    | succ n ih =>
      rw [(bstep_facts (hstep n)).1, ih, Function.iterate_succ_apply']
  by_cases hall : ∀ n, p.getD ((nextPc p)^[n] 0) false = true
  · -- no delete on the orbit: the front stays 1, every step appends
    have key : ∀ n, (S n).app = n ∧ (S n).D.head? = some true := by
      intro n
      induction n with
      | zero => rw [hS0]; exact ⟨rfl, rfl⟩
      | succ n ih =>
        have h := hstep n
        have hc0 := hall n
        rw [← hpc n] at hc0
        generalize S (n + 1) = s' at h ⊢
        generalize S n = s at h ih hc0
        obtain ⟨pc, D, app⟩ := s
        obtain ⟨e1, e2⟩ := ih
        simp only at e1 e2 hc0
        rcases D with _ | ⟨x, D⟩
        · simp at e2
        · simp at e2; subst e2
          unfold bstep at h; simp only [hc0, if_true] at h
          rw [← Option.some.inj h]; exact ⟨by simp [e1], rfl⟩
    have := hSF (F + 1); rw [(key (F + 1)).1] at this; omega
  · push_neg at hall
    obtain ⟨m, hm⟩ := hall
    obtain ⟨L, hL1, hL⟩ := ret (p := p) _ 0 rfl (List.length_pos_of_ne_nil hp)
    have hper : ∀ i, (nextPc p)^[m + i * L] 0 = (nextPc p)^[m] 0 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [show m + (i + 1) * L = L + (m + i * L) by ring, Function.iterate_add_apply, ih,
          ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hL]
    let Ψ : ℕ → ℕ := fun n => (S n).D.length + F - (S n).app
    have mono1 : ∀ n, Ψ (n + 1) ≤ Ψ n := by
      intro n
      obtain ⟨-, f2, -⟩ := bstep_facts (hstep n)
      have := hSF n; have := hSF (n + 1)
      simp only [Ψ]; omega
    have monok : ∀ n k, Ψ (n + k) ≤ Ψ n := by
      intro n k
      induction k with
      | zero => simp
      | succ k ih => exact le_trans (mono1 (n + k)) ih
    have strict : ∀ i, Ψ (m + i * L + 1) < Ψ (m + i * L) := by
      intro i
      obtain ⟨-, -, f3, -⟩ := bstep_facts (hstep (m + i * L))
      have hc : p.getD (S (m + i * L)).pc false = false := by rw [hpc, hper]; simpa using hm
      have := f3 hc
      have := hSF (m + i * L); have := hSF (m + i * L + 1)
      simp only [Ψ]; omega
    have drop : ∀ i, Ψ (m + i * L) + i ≤ Ψ m := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have h1 := strict i
        have h2 := monok (m + i * L + 1) (L - 1)
        rw [show m + i * L + 1 + (L - 1) = m + (i + 1) * L by
          rw [Nat.succ_mul]; omega] at h2
        omega
    have := drop (Ψ m + 1)
    omega

end Sub
end BBB
