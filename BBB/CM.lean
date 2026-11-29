import BBB.Frag

/-!
# Layer 2: counter machines on a 2-symbol tape

Registers `regs : Fin R → ℕ` in unary, **register `i` in column `i`**: the tape
is cut into blocks of width `R`; cell `b*R + i` (block `b ≥ 0`) holds `1` iff
`b < regs i`. Everything left of 0 is blank. No shifting is ever needed.

Every operation starts and ends with the head at 0. Offsets inside a block are
tracked in the finite control (`Fin R`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace BBB

open Frag

variable {R : ℕ} [NeZero R]

theorem R_pos : (0 : ℤ) < R := by exact_mod_cast (NeZero.pos R)

/-- Offset of a cell inside its block. -/
def offOf (R : ℕ) [NeZero R] (p : ℤ) : Fin R :=
  ⟨(p % R).toNat, by
    have h1 := Int.emod_lt_of_pos p (R_pos (R := R))
    have h2 := Int.emod_nonneg p (R_pos (R := R)).ne'
    omega⟩

def nxt (o : Fin R) : Fin R := ⟨(o.val + 1) % R, Nat.mod_lt _ (NeZero.pos R)⟩
def prv (o : Fin R) : Fin R := ⟨(o.val + R - 1) % R, Nat.mod_lt _ (NeZero.pos R)⟩

theorem emod_nonneg' (p : ℤ) : 0 ≤ p % (R : ℤ) := Int.emod_nonneg p (R_pos (R := R)).ne'
theorem emod_lt' (p : ℤ) : p % (R : ℤ) < R := Int.emod_lt_of_pos p (R_pos (R := R))

theorem offOf_val (p : ℤ) : ((offOf R p).val : ℤ) = p % R := by
  simp only [offOf]; have := emod_nonneg' (R := R) p; omega

theorem offOf_ext {p q : ℤ} : offOf R p = offOf R q ↔ p % R = q % R := by
  constructor
  · intro h; rw [← offOf_val, ← offOf_val, h]
  · intro h; apply Fin.ext; have := offOf_val (R := R) p; have := offOf_val (R := R) q; omega

theorem offOf_succ (p : ℤ) : offOf R (p + 1) = nxt (offOf R p) := by
  apply Fin.ext
  have h1 : ((offOf R (p + 1)).val : ℤ) = (p % R + 1) % R := by
    rw [offOf_val, Int.emod_add_emod]
  have h2 : (((offOf R p).val + 1 : ℕ) : ℤ) % (R : ℤ) = ((((offOf R p).val + 1) % R : ℕ) : ℤ) := by
    push_cast; rfl
  have h3 := offOf_val (R := R) p
  simp only [nxt]
  have : ((offOf R (p + 1)).val : ℤ) = ((((offOf R p).val + 1) % R : ℕ) : ℤ) := by
    rw [h1, ← h2]; push_cast; rw [h3]
  exact_mod_cast this

theorem offOf_pred (p : ℤ) : offOf R (p - 1) = prv (offOf R p) := by
  apply Fin.ext
  have hR := R_pos (R := R)
  have h1 : ((offOf R (p - 1)).val : ℤ) = (p % R + (R - 1)) % R := by
    rw [offOf_val, Int.emod_add_emod]
    rw [show p + (R - 1 : ℤ) = (p - 1) + R * 1 by ring, Int.add_mul_emod_self_left]
  have h3 := offOf_val (R := R) p
  simp only [prv]
  have hle : 1 ≤ (offOf R p).val + R := by have := NeZero.pos R; omega
  have : ((offOf R (p - 1)).val : ℤ) = ((((offOf R p).val + R - 1) % R : ℕ) : ℤ) := by
    rw [h1]; push_cast [Nat.cast_sub hle]; rw [h3]; ring_nf
  exact_mod_cast this

theorem block_emod (b : ℤ) (i : Fin R) : (b * R + i) % (R : ℤ) = i := by
  rw [add_comm, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)

theorem block_ediv (b : ℤ) (i : Fin R) : (b * R + i) / (R : ℤ) = b := by
  rw [add_comm, Int.add_mul_ediv_right _ _ (R_pos (R := R)).ne']
  rw [Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast i.isLt)]; ring

theorem offOf_block (b : ℤ) (i : Fin R) : offOf R (b * R + i) = i := by
  apply Fin.ext
  have := offOf_val (R := R) (b * R + i)
  rw [block_emod] at this; exact_mod_cast this

/-- Every cell is `block * R + offset`. -/
theorem decomp (p : ℤ) : p = p / R * R + (offOf R p : ℤ) := by
  rw [offOf_val]; exact (Int.ediv_mul_add_emod p R).symm

/-- The tape representing registers `regs`. -/
def tapeOf (R : ℕ) [NeZero R] (regs : Fin R → ℕ) (p : ℤ) : Bool :=
  decide (0 ≤ p) && decide ((p / R).toNat < regs (offOf R p))

theorem tapeOf_block (regs : Fin R → ℕ) (b : ℤ) (i : Fin R) :
    tapeOf R regs (b * R + i) = (decide (0 ≤ b) && decide (b.toNat < regs i)) := by
  simp only [tapeOf, block_ediv, offOf_block]
  have hR := R_pos (R := R)
  by_cases hb : 0 ≤ b
  · have : 0 ≤ b * R + i := by positivity
    simp [hb, this]
  · have : ¬ 0 ≤ b * R + i := by
      have : b * R ≤ -R := by nlinarith
      have := i.isLt; omega
    simp [hb, this]

theorem tapeOf_neg (regs : Fin R → ℕ) {p : ℤ} (hp : p < 0) : tapeOf R regs p = false := by
  simp [tapeOf, not_le.mpr hp]

theorem tapeOf_update (regs : Fin R → ℕ) (i : Fin R) (m : ℕ) (p : ℤ) :
    tapeOf R (Function.update regs i m) p =
      if offOf R p = i then (decide (0 ≤ p) && decide ((p / R).toNat < m)) else tapeOf R regs p := by
  by_cases h : offOf R p = i
  · simp [tapeOf, h]
  · simp [tapeOf, h, Function.update_of_ne h]

/-- Incrementing register `i` sets one cell. -/
theorem tapeOf_inc (regs : Fin R → ℕ) (i : Fin R) :
    tapeOf R (Function.update regs i (regs i + 1)) =
      Function.update (tapeOf R regs) ((regs i : ℤ) * R + i) true := by
  funext p
  rw [tapeOf_update]
  by_cases hp : p = (regs i : ℤ) * R + i
  · subst hp; simp [offOf_block, block_ediv]; positivity
  · rw [Function.update_of_ne hp]
    by_cases ho : offOf R p = i
    · rw [ite_eq_left ho]
      have hd := decomp (R := R) p
      rw [ho] at hd
      have hne : p / R ≠ (regs i : ℤ) := fun h => hp (by rw [hd, h])
      simp only [tapeOf, ho]
      by_cases h0 : 0 ≤ p
      · have : 0 ≤ p / R := Int.ediv_nonneg h0 (R_pos (R := R)).le
        simp only [h0, decide_true, Bool.true_and, decide_eq_decide]
        omega
      · simp [h0]
    · rw [ite_eq_right ho]

/-- Decrementing a positive register `i` clears one cell. -/
theorem tapeOf_dec (regs : Fin R → ℕ) (i : Fin R) (hpos : 0 < regs i) :
    tapeOf R (Function.update regs i (regs i - 1)) =
      Function.update (tapeOf R regs) (((regs i - 1 : ℕ) : ℤ) * R + i) false := by
  funext p
  rw [tapeOf_update]
  by_cases hp : p = ((regs i - 1 : ℕ) : ℤ) * R + i
  · subst hp; simp [offOf_block, block_ediv]
  · rw [Function.update_of_ne hp]
    by_cases ho : offOf R p = i
    · rw [ite_eq_left ho]
      have hd := decomp (R := R) p
      rw [ho] at hd
      have hne : p / R ≠ ((regs i - 1 : ℕ) : ℤ) := fun h => hp (by rw [hd, h])
      simp only [tapeOf, ho]
      by_cases h0 : 0 ≤ p
      · have : 0 ≤ p / R := Int.ediv_nonneg h0 (R_pos (R := R)).le
        simp only [h0, decide_true, Bool.true_and, decide_eq_decide]
        omega
      · simp [h0]
    · rw [ite_eq_right ho]

/-! ## Basic run lemmas -/

namespace Frag
variable {Λ E : Type}

theorem Runs.cons {A : Frag Λ E} {q q' : Λ} {t t' : ℤ → Bool} {h h' : ℤ} {w d : Bool}
    {k : ℕ} {e : E} (hδ : A.δ q (t h) = (w, d, .inl q'))
    (hr : A.Runs q' (Function.update t h w) (moveHead d h) k e t' h') :
    A.Runs q t h (k + 1) e t' h' := by
  have hs : A.step ⟨.inl q, t, h⟩ = ⟨.inl q', Function.update t h w, moveHead d h⟩ := by
    simp [step, hδ]
  refine ⟨by rw [Function.iterate_succ_apply, hs]; exact hr.1, fun j hj => ?_⟩
  rcases j with _ | j
  · rfl
  · rw [Function.iterate_succ_apply, hs]; exact hr.2 j (by omega)

theorem Runs.one {A : Frag Λ E} {q : Λ} {t : ℤ → Bool} {h : ℤ} {w d : Bool} {e : E}
    (hδ : A.δ q (t h) = (w, d, .inr e)) :
    A.Runs q t h 1 e (Function.update t h w) (moveHead d h) := by
  refine ⟨by simp [step, hδ], fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  rfl

/-- Same, phrased with "write back what was read". -/
theorem Runs.cons' {A : Frag Λ E} {q q' : Λ} {t t' : ℤ → Bool} {h h' : ℤ} {d : Bool}
    {k : ℕ} {e : E} (hδ : A.δ q (t h) = (t h, d, .inl q'))
    (hr : A.Runs q' t (moveHead d h) k e t' h') : A.Runs q t h (k + 1) e t' h' :=
  Runs.cons hδ (by rwa [Function.update_eq_self])

end Frag

/-! ## Shared phases: walking home, walking back along a column -/

/-- The "home" rule at offset `o`: move right; exit when leaving cell `-1`. -/
def hRule {Λ E : Type} (home : Fin R → Λ) (ex : E) (o : Fin R) (s : Bool) :
    Bool × Bool × (Λ ⊕ E) :=
  if o.val + 1 = R then (s, true, .inr ex) else (s, true, .inl (home (nxt o)))

section phases
variable {Λ E : Type} (A : Frag Λ E) (home : Fin R → Λ) (ex : E)
  (hhome : ∀ o s, A.δ (home o) s = hRule home ex o s)

theorem emod_of_neg {p : ℤ} (h1 : -(R : ℤ) ≤ p) (h2 : p < 0) : p % (R : ℤ) = p + R := by
  rw [← Int.add_mul_emod_self_left p R 1, mul_one]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem offOf_eq_last {p : ℤ} (h1 : -(R : ℤ) ≤ p) (h2 : p ≤ -1) :
    (offOf R p).val + 1 = R ↔ p = -1 := by
  have := offOf_val (R := R) p
  rw [emod_of_neg h1 (by omega)] at this
  omega

include hhome in
/-- Applying the home rule from a cell in `[-R, -1]` walks to cell `0` and exits. -/
theorem hRule_runs : ∀ (d : ℕ) (p : ℤ) (q : Λ) (t : ℤ → Bool), p = -1 - d → -(R : ℤ) ≤ p →
    A.δ q (t p) = hRule home ex (offOf R p) (t p) → A.Runs q t p (d + 1) ex t 0
  | 0, p, q, t, hp, _, hq => by
    have hl : (offOf R p).val + 1 = R := (offOf_eq_last (by omega) (by omega)).mpr (by omega)
    rw [hRule, ite_eq_left hl] at hq
    have := Runs.one hq
    rw [Function.update_eq_self] at this
    simpa [moveHead, hp] using this
  | d + 1, p, q, t, hp, hR, hq => by
    have hl : ¬ (offOf R p).val + 1 = R := fun h => by
      have := (offOf_eq_last hR (by omega)).mp h; omega
    rw [hRule, ite_eq_right hl] at hq
    refine Runs.cons' hq ?_
    show A.Runs (home (nxt (offOf R p))) t (p + 1) (d + 1) ex t 0
    rw [← offOf_succ]
    exact hRule_runs d (p + 1) _ t (by omega) (by omega) (hhome _ _)

variable (i : Fin R) (bk : Fin R → Λ)
  (hback : ∀ o s, A.δ (bk o) s =
    if o = i ∧ s = false then hRule home ex o s else (s, false, .inl (bk (prv o))))

include hhome in
/-- From the left end of column `i` walk home. -/
theorem home_from_col (t : ℤ → Bool) (q : Λ) (_ht : t ((i : ℤ) - R) = false)
    (hq : A.δ q (t ((i : ℤ) - R)) = hRule home ex (offOf R ((i : ℤ) - R)) (t ((i : ℤ) - R))) :
    ∃ K, A.Runs q t ((i : ℤ) - R) K ex t 0 := by
  have hi := i.isLt
  exact ⟨_, hRule_runs A home ex hhome (R - 1 - i) _ q t (by omega) (by omega) hq⟩

theorem offOf_left (i : Fin R) : offOf R ((i : ℤ) - R) = i := by
  have := offOf_block (R := R) (-1) i
  rwa [show (-1 : ℤ) * R + i = i - R by ring] at this

include hhome hback in
/-- Walking left along column `i` (all ones down to block 0), then home. -/
theorem back_runs (regs : Fin R → ℕ) : ∀ (d : ℕ) (p : ℤ), p = (i : ℤ) - R + d →
    p < (regs i : ℤ) * R + i →
    ∃ K, A.Runs (bk (offOf R p)) (tapeOf R regs) p K ex (tapeOf R regs) 0
  | 0, p, hp, _ => by
    subst hp
    simp only [Nat.cast_zero, add_zero]
    have hneg : (i : ℤ) - R < 0 := by have := i.isLt; omega
    refine home_from_col A home ex hhome i _ _ (tapeOf_neg regs hneg) ?_
    rw [hback, offOf_left, ite_eq_left ⟨rfl, tapeOf_neg regs hneg⟩]
  | d + 1, p, hp, hlt => by
    have hR := R_pos (R := R)
    have hcond : ¬ (offOf R p = i ∧ tapeOf R regs p = false) := by
      rintro ⟨ho, hs⟩
      have hd := decomp (R := R) p
      rw [ho] at hd
      have hb0 : 0 ≤ p / R := by
        by_contra hc
        have : p / R * R ≤ -R := by nlinarith
        omega
      have hb1 : p / R < regs i := by
        by_contra hc
        have : (regs i : ℤ) * R ≤ p / R * R := by nlinarith
        omega
      rw [hd, tapeOf_block] at hs
      simp [hb0] at hs
      omega
    obtain ⟨K, hK⟩ := back_runs regs d (p - 1) (by push_cast at hp; omega) (by omega)
    refine ⟨K + 1, Runs.cons' (by rw [hback, ite_eq_right hcond]) ?_⟩
    show A.Runs (bk (prv (offOf R p))) _ (p - 1) K ex _ 0
    rw [← offOf_pred]; exact hK

end phases

/-! ## The three operations -/

section ops
variable {Λ E : Type} (A : Frag Λ E) (home : Fin R → Λ) (ex : E)
  (hhome : ∀ o s, A.δ (home o) s = hRule home ex o s)
  (i : Fin R) (bk : Fin R → Λ)
  (hback : ∀ o s, A.δ (bk o) s =
    if o = i ∧ s = false then hRule home ex o s else (s, false, .inl (bk (prv o))))

include hhome hback in
theorem inc_seek_runs (sk : Fin R → Λ)
    (hseek : ∀ o s, A.δ (sk o) s =
      if o = i ∧ s = false then (true, false, .inl (bk (prv o))) else (s, true, .inl (sk (nxt o))))
    (regs : Fin R → ℕ) : ∀ (d : ℕ) (p : ℤ), p = (regs i : ℤ) * R + i - d → 0 ≤ p →
    ∃ K, A.Runs (sk (offOf R p)) (tapeOf R regs) p K ex
      (tapeOf R (Function.update regs i (regs i + 1))) 0
  | 0, p, hp, _ => by
    subst hp
    simp only [Nat.cast_zero, sub_zero]
    have hs : tapeOf R regs ((regs i : ℤ) * R + i) = false := by simp [tapeOf_block]
    have hR := R_pos (R := R)
    obtain ⟨K, hK⟩ := back_runs A home ex hhome i bk hback (Function.update regs i (regs i + 1))
      (regs i * R + R - 1) ((regs i : ℤ) * R + i - 1)
      (by have := NeZero.pos R; push_cast [Nat.sub_add_cancel (show 1 ≤ regs i * R + R by nlinarith)]
          ring_nf; omega)
      (by simp; nlinarith)
    refine ⟨K + 1, Runs.cons (by rw [hseek, offOf_block, ite_eq_left ⟨rfl, hs⟩]) ?_⟩
    rw [← tapeOf_inc]
    rw [show prv i = offOf R ((regs i : ℤ) * R + i - 1) by rw [offOf_pred, offOf_block]]
    exact hK
  | d + 1, p, hp, h0 => by
    have hR := R_pos (R := R)
    have hcond : ¬ (offOf R p = i ∧ tapeOf R regs p = false) := by
      rintro ⟨ho, hs⟩
      have hd := decomp (R := R) p
      rw [ho] at hd
      have hb0 : 0 ≤ p / R := Int.ediv_nonneg h0 hR.le
      have hb1 : p / R < regs i := by
        by_contra hc
        have : (regs i : ℤ) * R ≤ p / R * R := by nlinarith
        push_cast at hp; omega
      rw [hd, tapeOf_block] at hs
      simp [hb0] at hs
      omega
    obtain ⟨K, hK⟩ := inc_seek_runs sk hseek regs d (p + 1) (by push_cast at hp; omega) (by omega)
    refine ⟨K + 1, Runs.cons' (by rw [hseek, ite_eq_right hcond]) ?_⟩
    show A.Runs (sk (nxt (offOf R p))) _ (p + 1) K ex _ 0
    rw [← offOf_succ]; exact hK

include hhome hback in
theorem dec_back1_runs (b1 : Fin R → Λ)
    (hb1 : ∀ o s, A.δ (b1 o) s =
      if o = i then (if s = true then (false, false, .inl (bk (prv o))) else hRule home ex o s)
      else (s, false, .inl (b1 (prv o))))
    (regs : Fin R → ℕ) : ∀ (d : ℕ) (p : ℤ), p = (regs i : ℤ) * R + i - R + d → d < R →
    ∃ K, A.Runs (b1 (offOf R p)) (tapeOf R regs) p K ex
      (tapeOf R (Function.update regs i (regs i - 1))) 0
  | 0, p, hp, _ => by
    have hR := R_pos (R := R)
    have hpb : p = ((regs i : ℤ) - 1) * R + i := by rw [hp]; push_cast; ring
    have ho : offOf R p = i := by rw [hpb, offOf_block]
    rcases Nat.eq_zero_or_pos (regs i) with h0 | hpos
    · have hp' : p = (i : ℤ) - R := by rw [hpb, h0]; push_cast; ring
      rw [show regs i - 1 = regs i by omega, Function.update_eq_self]
      have hneg : p < 0 := by have := i.isLt; omega
      subst hp'
      refine home_from_col A home ex hhome i _ _ (tapeOf_neg regs hneg) ?_
      rw [hb1, ho, ite_eq_left rfl, tapeOf_neg regs hneg]; rfl
    · have hs : tapeOf R regs p = true := by
        rw [hpb, tapeOf_block]; simp; omega
      have hpc : p = ((regs i - 1 : ℕ) : ℤ) * R + i := by
        rw [hpb]; push_cast [Nat.cast_sub (show 1 ≤ regs i by omega)]; ring
      obtain ⟨K, hK⟩ := back_runs A home ex hhome i bk hback
        (Function.update regs i (regs i - 1)) (regs i * R - 1) (p - 1)
        (by rw [hpb]; push_cast [Nat.cast_sub (show 1 ≤ regs i * R by nlinarith)]; ring)
        (by simp; rw [hpb]; push_cast [Nat.cast_sub (show 1 ≤ regs i by omega)]; ring_nf; omega)
      refine ⟨K + 1, Runs.cons (by rw [hb1, ho, ite_eq_left rfl, hs]; rfl) ?_⟩
      rw [hpc, ← tapeOf_dec regs i hpos, ← hpc]
      rw [show prv i = offOf R (p - 1) by rw [offOf_pred, ho]]
      exact hK
  | d + 1, p, hp, hd => by
    have hR := R_pos (R := R)
    have ho : offOf R p ≠ i := by
      intro ho
      have hdc := decomp (R := R) p
      rw [ho] at hdc
      have hx : (p / R - (regs i - 1)) * R = d + 1 := by push_cast at hp; nlinarith
      have h1 : 0 < p / R - (regs i - 1) := by
        by_contra hc; push_neg at hc
        have : (p / R - (regs i - 1)) * R ≤ 0 := by nlinarith
        omega
      have : R ≤ (p / R - (regs i - 1)) * R := by nlinarith
      omega
    obtain ⟨K, hK⟩ := dec_back1_runs b1 hb1 regs d (p - 1) (by push_cast at hp; omega) (by omega)
    refine ⟨K + 1, Runs.cons' (by rw [hb1, ite_eq_right ho]) ?_⟩
    show A.Runs (b1 (prv (offOf R p))) _ (p - 1) K ex _ 0
    rw [← offOf_pred]; exact hK

include hhome hback in
theorem dec_seek_runs (sk b1 : Fin R → Λ)
    (hseek : ∀ o s, A.δ (sk o) s =
      if o = i ∧ s = false then (false, false, .inl (b1 (prv o))) else (s, true, .inl (sk (nxt o))))
    (hb1 : ∀ o s, A.δ (b1 o) s =
      if o = i then (if s = true then (false, false, .inl (bk (prv o))) else hRule home ex o s)
      else (s, false, .inl (b1 (prv o))))
    (regs : Fin R → ℕ) : ∀ (d : ℕ) (p : ℤ), p = (regs i : ℤ) * R + i - d → 0 ≤ p →
    ∃ K, A.Runs (sk (offOf R p)) (tapeOf R regs) p K ex
      (tapeOf R (Function.update regs i (regs i - 1))) 0
  | 0, p, hp, _ => by
    subst hp
    simp only [Nat.cast_zero, sub_zero]
    have hs : tapeOf R regs ((regs i : ℤ) * R + i) = false := by simp [tapeOf_block]
    have hR := R_pos (R := R)
    obtain ⟨K, hK⟩ := dec_back1_runs A home ex hhome i bk hback b1 hb1 regs (R - 1)
      ((regs i : ℤ) * R + i - 1)
      (by have := NeZero.pos R; push_cast [Nat.cast_sub (show 1 ≤ R by omega)]; ring)
      (by have := NeZero.pos R; omega)
    refine ⟨K + 1, Runs.cons' (by rw [hseek, offOf_block, ite_eq_left ⟨rfl, hs⟩, hs]) ?_⟩
    rw [show prv i = offOf R ((regs i : ℤ) * R + i - 1) by rw [offOf_pred, offOf_block]]
    exact hK
  | d + 1, p, hp, h0 => by
    have hR := R_pos (R := R)
    have hcond : ¬ (offOf R p = i ∧ tapeOf R regs p = false) := by
      rintro ⟨ho, hs⟩
      have hd := decomp (R := R) p
      rw [ho] at hd
      have hb0 : 0 ≤ p / R := Int.ediv_nonneg h0 hR.le
      have hb1 : p / R < regs i := by
        by_contra hc
        have : (regs i : ℤ) * R ≤ p / R * R := by nlinarith
        push_cast at hp; omega
      rw [hd, tapeOf_block] at hs
      simp [hb0] at hs
      omega
    obtain ⟨K, hK⟩ := dec_seek_runs sk b1 hseek hb1 regs d (p + 1)
      (by push_cast at hp; omega) (by omega)
    refine ⟨K + 1, Runs.cons' (by rw [hseek, ite_eq_right hcond]) ?_⟩
    show A.Runs (sk (nxt (offOf R p))) _ (p + 1) K ex _ 0
    rw [← offOf_succ]; exact hK

end ops

section test
variable {Λ E : Type} (A : Frag Λ E) (i : Fin R) (exb : Bool → E)
  (bt : Bool → Fin R → Λ)
  (hbt : ∀ b o s, A.δ (bt b o) s =
    if o.val + 1 = R then (s, true, .inr (exb b)) else (s, false, .inl (bt b (prv o))))

theorem offOf_small {p : ℤ} (h0 : 0 ≤ p) (h1 : p < R) : ((offOf R p).val : ℤ) = p := by
  rw [offOf_val]; exact Int.emod_eq_of_lt h0 h1

include hbt in
theorem test_back_runs (b : Bool) (t : ℤ → Bool) : ∀ (d : ℕ) (p : ℤ), p = -1 + d → p < i →
    A.Runs (bt b (offOf R p)) t p (d + 1) (exb b) t 0
  | 0, p, hp, _ => by
    have hl : (offOf R p).val + 1 = R :=
      (offOf_eq_last (by have := NeZero.pos R; omega) (by omega)).mpr (by omega)
    have := Runs.one (by rw [hbt, ite_eq_left hl] : A.δ (bt b (offOf R p)) (t p) = _)
    rw [Function.update_eq_self] at this
    simpa [moveHead, hp] using this
  | d + 1, p, hp, hi => by
    have hiR := i.isLt
    have hl : ¬ (offOf R p).val + 1 = R := by
      have := offOf_small (R := R) (p := p) (by omega) (by omega); omega
    refine Runs.cons' (by rw [hbt, ite_eq_right hl]) ?_
    show A.Runs (bt b (prv (offOf R p))) t (p - 1) (d + 1) (exb b) t 0
    rw [← offOf_pred]
    exact test_back_runs b t d (p - 1) (by push_cast at hp; omega) (by omega)

include hbt in
theorem test_seek_runs (sk : Fin R → Λ)
    (hseek : ∀ o s, A.δ (sk o) s =
      if o = i then (s, false, .inl (bt s (prv o))) else (s, true, .inl (sk (nxt o))))
    (t : ℤ → Bool) : ∀ (d : ℕ) (p : ℤ), p = (i : ℤ) - d → 0 ≤ p →
    ∃ K, A.Runs (sk (offOf R p)) t p K (exb (t i)) t 0
  | 0, p, hp, _ => by
    simp only [Nat.cast_zero, sub_zero] at hp
    subst hp
    have ho : offOf R (i : ℤ) = i := by
      have := offOf_block (R := R) 0 i; simpa using this
    refine ⟨(i : ℕ) + 1 + 1, Runs.cons' (by rw [hseek, ite_eq_left ho]) ?_⟩
    rw [show prv (offOf R (i : ℤ)) = offOf R ((i : ℤ) - 1) by rw [offOf_pred]]
    exact test_back_runs A i exb bt hbt (t i) t i ((i : ℤ) - 1) (by ring) (by omega)
  | d + 1, p, hp, h0 => by
    have hiR := i.isLt
    have ho : offOf R p ≠ i := by
      intro ho
      have := offOf_small (R := R) (p := p) h0 (by push_cast at hp; omega)
      rw [ho] at this; push_cast at hp; omega
    obtain ⟨K, hK⟩ := test_seek_runs sk hseek t d (p + 1) (by push_cast at hp; omega) (by omega)
    refine ⟨K + 1, Runs.cons' (by rw [hseek, ite_eq_right ho]) ?_⟩
    show A.Runs (sk (nxt (offOf R p))) t (p + 1) K _ t 0
    rw [← offOf_succ]; exact hK

end test

/-! ## Concrete fragments -/

theorem offOf_zero : offOf R 0 = 0 := by apply Fin.ext; simp [offOf]

abbrev IncSt (R : ℕ) := Fin R ⊕ Fin R ⊕ Fin R
abbrev DecSt (R : ℕ) := Fin R ⊕ Fin R ⊕ Fin R ⊕ Fin R
abbrev TestSt (R : ℕ) := Fin R ⊕ (Bool × Fin R)

def incF (i : Fin R) : Frag (IncSt R) Unit where
  δ
    | .inl o, s => if o = i ∧ s = false then (true, false, .inl (.inr (.inl (prv o))))
        else (s, true, .inl (.inl (nxt o)))
    | .inr (.inl o), s => if o = i ∧ s = false then hRule (fun o => .inr (.inr o)) () o s
        else (s, false, .inl (.inr (.inl (prv o))))
    | .inr (.inr o), s => hRule (fun o => .inr (.inr o)) () o s
  start := .inl 0

def decF (i : Fin R) : Frag (DecSt R) Unit where
  δ
    | .inl o, s => if o = i ∧ s = false then (false, false, .inl (.inr (.inl (prv o))))
        else (s, true, .inl (.inl (nxt o)))
    | .inr (.inl o), s => if o = i then
          (if s = true then (false, false, .inl (.inr (.inr (.inl (prv o)))))
           else hRule (fun o => .inr (.inr (.inr o))) () o s)
        else (s, false, .inl (.inr (.inl (prv o))))
    | .inr (.inr (.inl o)), s => if o = i ∧ s = false then hRule (fun o => .inr (.inr (.inr o))) () o s
        else (s, false, .inl (.inr (.inr (.inl (prv o)))))
    | .inr (.inr (.inr o)), s => hRule (fun o => .inr (.inr (.inr o))) () o s
  start := .inl 0

def testF (i : Fin R) : Frag (TestSt R) Bool where
  δ
    | .inl o, s => if o = i then (s, false, .inl (.inr (s, prv o))) else (s, true, .inl (.inl (nxt o)))
    | .inr (b, o), s => if o.val + 1 = R then (s, true, .inr b) else (s, false, .inl (.inr (b, prv o)))
  start := .inl 0

theorem incF_runs (i : Fin R) (regs : Fin R → ℕ) :
    ∃ K, (incF i).Runs (incF i).start (tapeOf R regs) 0 K ()
      (tapeOf R (Function.update regs i (regs i + 1))) 0 := by
  have := inc_seek_runs (incF i) (fun o => .inr (.inr o)) () (fun _ _ => rfl) i
    (fun o => .inr (.inl o)) (fun _ _ => rfl) (fun o => .inl o) (fun _ _ => rfl) regs
    (regs i * R + i) 0 (by push_cast; ring) le_rfl
  rwa [offOf_zero] at this

theorem decF_runs (i : Fin R) (regs : Fin R → ℕ) :
    ∃ K, (decF i).Runs (decF i).start (tapeOf R regs) 0 K ()
      (tapeOf R (Function.update regs i (regs i - 1))) 0 := by
  have := dec_seek_runs (decF i) (fun o => .inr (.inr (.inr o))) () (fun _ _ => rfl) i
    (fun o => .inr (.inr (.inl o))) (fun _ _ => rfl) (fun o => .inl o) (fun o => .inr (.inl o))
    (fun _ _ => rfl) (fun _ _ => rfl) regs (regs i * R + i) 0 (by push_cast; ring) le_rfl
  rwa [offOf_zero] at this

theorem testF_runs (i : Fin R) (regs : Fin R → ℕ) :
    ∃ K, (testF i).Runs (testF i).start (tapeOf R regs) 0 K (decide (0 < regs i))
      (tapeOf R regs) 0 := by
  have := test_seek_runs (testF i) i id (fun b o => .inr (b, o)) (fun _ _ _ => rfl)
    (fun o => .inl o) (fun _ _ => rfl) (tapeOf R regs) i 0 (by ring) le_rfl
  rw [offOf_zero] at this
  have hv : tapeOf R regs (i : ℤ) = decide (0 < regs i) := by
    have := tapeOf_block regs 0 i; simpa using this
  rwa [hv] at this

/-! ## Relabelling exits -/

namespace Frag
variable {Λ E F : Type}

def mapExit (A : Frag Λ E) (f : E → F) : Frag Λ F where
  δ q s := let a := A.δ q s; (a.1, a.2.1, a.2.2.map id f)
  start := A.start

theorem Runs.mapExit {A : Frag Λ E} (f : E → F) {q t h k e t' h'}
    (hr : A.Runs q t h k e t' h') : (A.mapExit f).Runs q t h k (f e) t' h' := by
  let L : FCfg Λ E → FCfg Λ F := fun c => ⟨c.state.map id f, c.tape, c.head⟩
  have hc : ∀ c, (A.mapExit f).step (L c) = L (A.step c) := by
    intro c; rcases c with ⟨_ | _, t, h⟩ <;> rfl
  have hit : ∀ j, (A.mapExit f).step^[j] ⟨.inl q, t, h⟩ = L (A.step^[j] ⟨.inl q, t, h⟩) :=
    fun j => iterate_comm _ _ L (fun _ => True) (fun c _ => hc c) j ⟨.inl q, t, h⟩ (fun _ _ => trivial)
  refine ⟨by rw [hit, hr.1]; rfl, fun j hj => ?_⟩
  rw [hit]
  have := hr.2 j hj
  revert this
  simp only [L]
  cases (A.step^[j] _).state <;> simp

end Frag

/-! ## Counter programs and their compilation -/

inductive Prog (R : ℕ) where
  | inc (i : Fin R)
  | dec (i : Fin R)
  | seq (p q : Prog R)
  | loop (i : Fin R) (body : Prog R)   -- while reg i ≠ 0 do body

namespace Prog

/-- Big-step semantics (`dec` is saturating). -/
inductive Eval : Prog R → (Fin R → ℕ) → (Fin R → ℕ) → Prop
  | inc (i r) : Eval (.inc i) r (Function.update r i (r i + 1))
  | dec (i r) : Eval (.dec i) r (Function.update r i (r i - 1))
  | seq {p q r r1 r2} : Eval p r r1 → Eval q r1 r2 → Eval (.seq p q) r r2
  | loopZ {i b r} : r i = 0 → Eval (.loop i b) r r
  | loopS {i b r r1 r2} : r i ≠ 0 → Eval b r r1 → Eval (.loop i b) r1 r2 →
      Eval (.loop i b) r r2

def St : Prog R → Type
  | .inc _ => IncSt R
  | .dec _ => DecSt R
  | .seq p q => p.St ⊕ q.St
  | .loop _ b => TestSt R ⊕ b.St

def fin : (p : Prog R) → Fintype p.St
  | .inc _ => (inferInstance : Fintype (IncSt R))
  | .dec _ => (inferInstance : Fintype (DecSt R))
  | .seq p q => letI := p.fin; letI := q.fin; (inferInstance : Fintype (p.St ⊕ q.St))
  | .loop _ b => letI := b.fin; (inferInstance : Fintype (TestSt R ⊕ b.St))

def deq : (p : Prog R) → DecidableEq p.St
  | .inc _ => (inferInstance : DecidableEq (IncSt R))
  | .dec _ => (inferInstance : DecidableEq (DecSt R))
  | .seq p q => letI := p.deq; letI := q.deq; (inferInstance : DecidableEq (p.St ⊕ q.St))
  | .loop _ b => letI := b.deq; (inferInstance : DecidableEq (TestSt R ⊕ b.St))

instance (p : Prog R) : Fintype p.St := p.fin
instance (p : Prog R) : DecidableEq p.St := p.deq

/-- Compile a counter program to a fragment with one exit. -/
def compile : (p : Prog R) → Frag p.St Unit
  | .inc i => incF i
  | .dec i => decF i
  | .seq p q => Frag.wire p.compile q.compile fun _ => .inl q.compile.start
  | .loop i b => Frag.loop (Frag.wire (testF i) (b.compile.mapExit fun _ => (.inl () : Unit ⊕ Unit))
      fun s => if s then .inl b.compile.start else .inr (.inr ()))

/-- **Compiler correctness**: every terminating program run is realised by the
fragment on the column-encoded tape, head starting and ending at 0. -/
theorem compile_correct {p : Prog R} {r r' : Fin R → ℕ} (he : Eval p r r') :
    ∃ K, p.compile.Runs p.compile.start (tapeOf R r) 0 K () (tapeOf R r') 0 := by
  induction he with
  | inc i r => exact incF_runs i r
  | dec i r => exact decF_runs i r
  | seq _ _ ih1 ih2 =>
    obtain ⟨K1, h1⟩ := ih1
    obtain ⟨K2, h2⟩ := ih2
    exact ⟨K1 + K2, Frag.Runs.wire_through _ _ _ h1 rfl h2⟩
  | @loopZ i b r hz =>
    obtain ⟨K, hK⟩ := testF_runs i r
    rw [hz] at hK
    exact ⟨K, Frag.Runs.loop_exit _ (Frag.Runs.wire_out _ _ _ hK rfl)⟩
  | @loopS i b r r1 r2 hnz _ _ ihb ihl =>
    obtain ⟨K, hK⟩ := testF_runs i r
    rw [show decide (0 < r i) = true by simp; omega] at hK
    obtain ⟨Kb, hb⟩ := ihb
    obtain ⟨Kl, hl⟩ := ihl
    exact ⟨K + Kb + Kl, Frag.Runs.loop_again _
      (Frag.Runs.wire_through _ _ _ hK rfl (hb.mapExit _)) hl⟩

end Prog

end BBB
