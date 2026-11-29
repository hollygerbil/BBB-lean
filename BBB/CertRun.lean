import BBB.CertTM
import BBB.Run

/-!
# Certified codes for the round function of `B`

A `CPOM` is a `POM` whose step data come with explicit certified codes. From it we
build explicit codes `initCode` and `roundCode` satisfying the hypotheses of
`BBB_ge_of_codes`.
-/

namespace BBB

open Cert

structure CPOM extends POM where
  ckind : Cert kind
  cnxt : Cert nxt
  cqk : Cert qk
  ccont : Cert fun p => cont p.unpair.1 p.unpair.2

namespace CPOM

variable (S : CPOM)

/-! ## Encodings -/

def encL : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: L => Nat.pair (Nat.pair p.1 p.2) (encL L) + 1

theorem encL_inj : ∀ {L L' : List (ℕ × ℕ)}, encL L = encL L' → L = L'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encL] at h
  | _ :: _, [], h => by simp [encL] at h
  | (a, b) :: L, (a', b') :: L', h => by
    simp only [encL, Nat.add_right_cancel_iff] at h
    have h1 := congrArg Nat.unpair h
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
    have h2 := congrArg Nat.unpair h1.1
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
    rw [h2.1, h2.2, encL_inj h1.2]

def encIS (x : POM.IS) : ℕ := Nat.pair x.1 (Nat.pair x.2.1 (Nat.pair (encL x.2.2.1) x.2.2.2))

/-- Numeric `itStep` with the approximate oracle of round `t`. -/
def stepN (t x : ℕ) : ℕ :=
  if x.unpair.2.unpair.2.unpair.2 ≠ 0 then x
  else if S.kind x.unpair.1 = 0 then
    Nat.pair x.unpair.1 (Nat.pair x.unpair.2.unpair.1 (Nat.pair x.unpair.2.unpair.2.unpair.1 1))
  else if S.kind x.unpair.1 = 1 then
    Nat.pair (S.nxt x.unpair.1) (Nat.pair (x.unpair.2.unpair.1 + 1)
      (Nat.pair x.unpair.2.unpair.2.unpair.1 0))
  else if optN (approxN t (S.qk x.unpair.1)) = 0 then
    Nat.pair x.unpair.1 (Nat.pair x.unpair.2.unpair.1 (Nat.pair x.unpair.2.unpair.2.unpair.1 2))
  else Nat.pair (S.cont x.unpair.1 (optN (approxN t (S.qk x.unpair.1)) - 1))
    (Nat.pair (x.unpair.2.unpair.1 + 1)
      (Nat.pair (Nat.pair (Nat.pair (S.qk x.unpair.1) (optN (approxN t (S.qk x.unpair.1)) - 1))
        x.unpair.2.unpair.2.unpair.1 + 1) 0))

theorem encIS_step (t : ℕ) (x : POM.IS) :
    encIS (S.itStep (approxN t) x) = S.stepN t (encIS x) := by
  rcases x with ⟨c, s, acc, st⟩
  simp only [encIS, POM.itStep, stepN, Nat.unpair_pair]
  by_cases h0 : st = 0
  · simp only [h0, ne_eq, not_true_eq_false, ite_false]
    by_cases hk : S.kind c = 0
    · simp [hk, encIS]
    · by_cases hk1 : S.kind c = 1
      · simp [hk1, encIS]
      · simp only [hk, hk1, ite_false]
        cases ha : approxN t (S.qk c) with
        | none => simp [optN, encIS]
        | some a => simp [optN, encIS, encL]
  · simp [h0, encIS]

theorem encIS_iter (t : ℕ) : ∀ j (x : POM.IS),
    encIS ((S.itStep (approxN t))^[j] x) = (S.stepN t)^[j] (encIS x)
  | 0, _ => rfl
  | j + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', encIS_step, encIS_iter t j]

/-- Result encoding: `none ↦ 0`, `some (s, L) ↦ pair s (encL L.reverse) + 1`. -/
def encR : POM.Res → ℕ
  | none => 0
  | some r => Nat.pair r.1 (encL r.2.reverse) + 1

theorem encR_inj {a b : POM.Res} (h : encR a = encR b) : a = b := by
  rcases a with _ | ⟨s, L⟩ <;> rcases b with _ | ⟨s', L'⟩ <;> simp [encR] at h ⊢
  exact ⟨h.1, List.reverse_injective (encL_inj h.2)⟩

/-- Numeric finalisation. -/
def finN (x : ℕ) : ℕ :=
  if x.unpair.2.unpair.2.unpair.2 = 1 ∨
      (x.unpair.2.unpair.2.unpair.2 = 0 ∧ S.kind x.unpair.1 = 0)
  then Nat.pair x.unpair.2.unpair.1 x.unpair.2.unpair.2.unpair.1 + 1 else 0

theorem finN_enc (x : POM.IS) : S.finN (encIS x) = encR (S.finalize x) := by
  rcases x with ⟨c, s, acc, st⟩
  simp only [finN, encIS, POM.finalize, Nat.unpair_pair]
  by_cases h1 : st = 1
  · simp [h1, encR]
  · by_cases h0 : st = 0
    · by_cases hk : S.kind c = 0 <;> simp [h0, hk, encR]
    · simp [h1, h0, encR]

variable (inp : ℕ → ℕ)

/-- `curN n t = encR (cur n t)`. -/
def curN (n t : ℕ) : ℕ := S.finN ((S.stepN t)^[t] (Nat.pair (inp n) 0))

theorem curN_eq (n t : ℕ) : S.curN inp n t = encR (S.toPOM.cur inp n t) := by
  rw [POM.cur, POM.run_eq, ← finN_enc, encIS_iter]
  rfl

/-! ## Round function -/

def prevN (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => S.curN inp n t

def stN (n t : ℕ) : ℕ := Nat.pair n (Nat.pair t (S.prevN inp n t))

def roundN (x : ℕ) : ℕ :=
  Nat.pair
    (if S.curN inp x.unpair.1 x.unpair.2.unpair.1 ≠ 0 ∧
        (x.unpair.2.unpair.1 = 0 ∨ S.curN inp x.unpair.1 x.unpair.2.unpair.1 ≠ x.unpair.2.unpair.2)
      then 1 else 0)
    (Nat.pair x.unpair.1 (Nat.pair (x.unpair.2.unpair.1 + 1)
      (S.curN inp x.unpair.1 x.unpair.2.unpair.1)))

theorem roundN_st (n t : ℕ) :
    S.roundN inp (S.stN inp n t) =
      Nat.pair (if beepB S.toPOM.toOM (inp n) t then 1 else 0) (S.stN inp n (t + 1)) := by
  simp only [roundN, stN, Nat.unpair_pair, prevN]
  congr 1
  unfold beepB
  rw [← POM.cur_eq]
  have hcur : ∀ t, S.curN inp n t ≠ 0 ↔ (S.toPOM.cur inp n t).isSome := fun t => by
    rw [curN_eq]; cases S.toPOM.cur inp n t <;> simp [encR]
  rcases t with _ | t
  · rcases h : S.toPOM.cur inp n 0 with _ | r
    · have := (hcur 0).not; simp [h] at this; simp [this]
    · have := hcur 0; simp [h] at this; simp [this]
  · simp only [prevN, Nat.add_sub_cancel, ← POM.cur_eq]
    rcases h : S.toPOM.cur inp n (t + 1) with _ | r
    · have := (hcur (t + 1)).not; simp [h] at this; simp [this]
    · have h0 := hcur (t + 1); simp [h] at h0
      have e : S.curN inp n (t + 1) ≠ S.curN inp n t ↔ S.toPOM.cur inp n t ≠ some r := by
        rw [curN_eq, curN_eq, h]
        exact ⟨fun h1 h2 => h1 (by rw [h2]), fun h1 h2 => h1 (encR_inj h2).symm⟩
      by_cases he : S.toPOM.cur inp n t = some r
      · have : ¬ S.curN inp n (t + 1) ≠ S.curN inp n t := fun h' => (e.mp h') he
        simp [h0, he, this]
      · have : S.curN inp n (t + 1) ≠ S.curN inp n t := e.mpr he
        simp [h0, he, this]

/-! ## Certificates -/

/-- `pair t x ↦ stepN t x`. -/
def stepC : Cert fun p => S.stepN p.unpair.1 p.unpair.2 :=
  have hx : Cert fun p => p.unpair.2 := right
  have hc : Cert fun p => p.unpair.2.unpair.1 := comp left hx
  have hs : Cert fun p => p.unpair.2.unpair.2.unpair.1 := comp left (comp right hx)
  have hacc : Cert fun p => p.unpair.2.unpair.2.unpair.2.unpair.1 :=
    comp left (comp right (comp right hx))
  have hst : Cert fun p => p.unpair.2.unpair.2.unpair.2.unpair.2 :=
    comp right (comp right (comp right hx))
  have hk : Cert fun p => S.kind p.unpair.2.unpair.1 := comp S.ckind hc
  have hq : Cert fun p => S.qk p.unpair.2.unpair.1 := comp S.cqk hc
  have ho : Cert fun p => optN (approxN p.unpair.1 (S.qk p.unpair.2.unpair.1)) :=
    (comp approxC' (pair left hq)).cast fun p => by simp
  have ha : Cert fun p => optN (approxN p.unpair.1 (S.qk p.unpair.2.unpair.1)) - 1 :=
    sub ho (const 1)
  -- computed once: `pair o k`; inside, the original input is `p.1`
  have hx' := comp hx left
  have hc' := comp hc left
  have hs' := comp hs left
  have hacc' := comp hacc left
  have hst' := comp hst left
  have hq' := comp hq left
  have ho' : Cert fun p => p.unpair.2.unpair.1 := comp left right
  have hk' : Cert fun p => p.unpair.2.unpair.2 := comp right right
  have ha' := sub ho' (const 1)
  (letC (pair ho hk)
    (ite (notP (isZero hst')) hx'
      (ite (isZero hk') (pair hc' (pair hs' (pair hacc' (const 1))))
        (ite (eqP hk' (const 1)) (pair (comp S.cnxt hc') (pair (comp succ hs') (pair hacc' (const 0))))
          (ite (isZero ho') (pair hc' (pair hs' (pair hacc' (const 2))))
            (pair (comp S.ccont (pair hc' ha'))
              (pair (comp succ hs') (pair (comp succ (pair (pair hq' ha') hacc')) (const 0))))))))).cast
    fun p => by simp only [stepN, Nat.unpair_pair, ne_eq]

def finC : Cert S.finN :=
  have hst : Cert fun x => x.unpair.2.unpair.2.unpair.2 := comp right (comp right right)
  (ite (orP (eqP hst (const 1)) (andP (isZero hst) (isZero (comp S.ckind left))))
    (comp succ (pair (comp left right) (comp left (comp right right)))) zero).cast
    fun x => by simp only [finN]

/-- `pair n t ↦ curN n t`. -/
def curC (cinp : Cert inp) : Cert fun p => S.curN inp p.unpair.1 p.unpair.2 :=
  (comp S.finC (iter (H := fun p x => S.stepN p.unpair.2 x)
    (pair (comp cinp left) zero)
    (ap2 (F := S.stepN) S.stepC (comp right left) right) right)).cast fun p => by
      simp only [curN]

def roundC (cinp : Cert inp) : Cert (S.roundN inp) :=
  have hn : Cert fun x => x.unpair.1 := left
  have ht : Cert fun x => x.unpair.2.unpair.1 := comp left right
  have hp : Cert fun x => x.unpair.2.unpair.2 := comp right right
  have hcur : Cert fun x => S.curN inp x.unpair.1 x.unpair.2.unpair.1 :=
    (comp (S.curC inp cinp) (pair hn ht)).cast fun x => by simp
  have hn' := comp hn left
  have ht' := comp ht left
  have hp' := comp hp left
  have hc' : Cert fun p => p.unpair.2 := right
  (letC hcur
    (pair (ite (andP (notP (isZero hc')) (orP (isZero ht') (notP (eqP hc' hp')))) (const 1) (const 0))
      (pair hn' (pair (comp succ ht') hc')))).cast fun x => by simp only [roundN, Nat.unpair_pair]

def initC : Cert fun n => S.stN inp n 0 :=
  (pair id (const 0)).cast fun n => by simp [stN, prevN, Nat.pair]

end CPOM

end BBB
