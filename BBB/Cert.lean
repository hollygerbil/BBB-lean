import Mathlib

/-!
# Certified codes

`Cert f` is a `Nat.Partrec.Code` *together with* a proof that it evaluates to the total
function `f`. Unlike `Nat.Partrec.Code.exists_code`, which only gives existence, every
`Cert` is explicit data, so the size of the code (and the size of anything compiled from
it) can be computed.

Conventions: tuples are nested `Nat.pair`s; predicates are certified through their
indicator (`Pred p := Cert fun n => if p n then 1 else 0`).
-/

namespace BBB

open Nat.Partrec

structure Cert (f : ℕ → ℕ) : Type where
  code : Code
  ev : ∀ n, code.eval n = Part.some (f n)

namespace Cert

variable {f g h k a b : ℕ → ℕ}

def cast (hf : Cert f) (e : ∀ n, f n = g n) : Cert g :=
  ⟨hf.code, fun n => by rw [hf.ev, e]⟩

def zero : Cert fun _ => 0 := ⟨.zero, fun _ => rfl⟩
def succ : Cert fun n => n + 1 := ⟨.succ, fun _ => rfl⟩
def left : Cert fun n => n.unpair.1 := ⟨.left, fun _ => rfl⟩
def right : Cert fun n => n.unpair.2 := ⟨.right, fun _ => rfl⟩
def id : Cert fun n => n := ⟨Code.id, Code.eval_id⟩
def const (c : ℕ) : Cert fun _ => c := ⟨Code.const c, Code.eval_const c⟩

def comp (hf : Cert f) (hg : Cert g) : Cert fun n => f (g n) :=
  ⟨.comp hf.code hg.code, fun n => by
    show hg.code.eval n >>= hf.code.eval = _
    rw [hg.ev]; exact (Part.bind_some _ _).trans (hf.ev _)⟩

def pair (hf : Cert f) (hg : Cert g) : Cert fun n => Nat.pair (f n) (g n) :=
  ⟨.pair hf.code hg.code, fun n => by simp [Code.eval, hf.ev, hg.ev, Seq.seq]⟩

/-- Raw primitive recursion on `pair a k`. -/
def prec (hf : Cert f) (hg : Cert g) :
    Cert fun n => Nat.rec (motive := fun _ => ℕ) (f n.unpair.1)
      (fun y ih => g (Nat.pair n.unpair.1 (Nat.pair y ih))) n.unpair.2 :=
  ⟨.prec hf.code hg.code, fun n => by
    rw [← Nat.pair_unpair n]
    simp only [Nat.unpair_pair]
    induction n.unpair.2 with
    | zero => rw [Code.eval_prec_zero, hf.ev]; rfl
    | succ y ih => rw [Code.eval_prec_succ, ih]; simp [hg.ev]⟩

theorem rec_eq_iterate (x : ℕ) (s : ℕ → ℕ) : ∀ j,
    Nat.rec (motive := fun _ => ℕ) x (fun _ ih => s ih) j = s^[j] x
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply', ← rec_eq_iterate x s j]

/-- Parametrised iteration: `n ↦ (h n ·)^[k n] (g n)`, where `hh` certifies
`pair n x ↦ h n x`. -/
def iter (hg : Cert g) {H : ℕ → ℕ → ℕ} (hh : Cert fun p => H p.unpair.1 p.unpair.2)
    (hk : Cert k) : Cert fun n => (H n)^[k n] (g n) :=
  (comp (prec hg (comp hh (pair left (comp right right)))) (pair id hk)).cast fun n => by
    simp only [Nat.unpair_pair]; exact rec_eq_iterate _ _ _

/-- Apply a certified binary function (on pairs) to two certified arguments. -/
def ap2 {F : ℕ → ℕ → ℕ} (hF : Cert fun p => F p.unpair.1 p.unpair.2) (ha : Cert a)
    (hb : Cert b) : Cert fun n => F (a n) (b n) :=
  (comp hF (pair ha hb)).cast fun n => by simp

/-! ## Arithmetic -/

def add2 : Cert fun p => p.unpair.1 + p.unpair.2 :=
  (iter (H := fun _ x => x + 1) left (comp succ right) right).cast fun n => by
    induction n.unpair.2 with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih]; omega

def add (ha : Cert a) (hb : Cert b) : Cert fun n => a n + b n := ap2 add2 ha hb

def pred : Cert fun n => n - 1 :=
  (comp (prec zero (comp left right)) (pair zero id)).cast fun n => by
    simp only [Nat.unpair_pair]; cases n <;> rfl

def sub2 : Cert fun p => p.unpair.1 - p.unpair.2 :=
  (iter (H := fun _ x => x - 1) left (comp pred right) right).cast fun n => by
    induction n.unpair.2 with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih]; omega

def sub (ha : Cert a) (hb : Cert b) : Cert fun n => a n - b n := ap2 sub2 ha hb

def mul2 : Cert fun p => p.unpair.1 * p.unpair.2 :=
  (iter (H := fun n x => x + n.unpair.1) zero (add right (comp left left)) right).cast fun n => by
    induction n.unpair.2 with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih]; ring

def mul (ha : Cert a) (hb : Cert b) : Cert fun n => a n * b n := ap2 mul2 ha hb

/-- `n ↦ if n = 0 then 1 else 0`. -/
def isZ : Cert fun n => if n = 0 then 1 else 0 :=
  (comp (prec (const 1) zero) (pair zero id)).cast fun n => by
    simp only [Nat.unpair_pair]; cases n <;> rfl

/-! ## Predicates and conditionals -/

abbrev Pred (p : ℕ → Prop) [DecidablePred p] := Cert fun n => if p n then 1 else 0

variable {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]

/-- `if x n = 0 then a n else b n`, evaluating each of `x`, `a`, `b` once (by `prec`). -/
def ifz {x : ℕ → ℕ} (hx : Cert x) (ha : Cert a) (hb : Cert b) :
    Cert fun n => if x n = 0 then a n else b n :=
  (comp (prec ha (comp hb left)) (pair id hx)).cast fun n => by
    simp only [Nat.unpair_pair]; cases x n <;> rfl

/-- Reuse a computed value: `n ↦ g (pair n (v n))`. -/
def letC {v : ℕ → ℕ} (hv : Cert v) (hg : Cert g) : Cert fun n => g (Nat.pair n (v n)) :=
  comp hg (pair id hv)

def ite (hp : Pred p) (ha : Cert a) (hb : Cert b) : Cert fun n => if p n then a n else b n :=
  (ifz hp hb ha).cast fun n => by by_cases h : p n <;> simp [h]

def isZero (ha : Cert a) : Pred fun n => a n = 0 := ifz ha (const 1) (const 0)

def eq2 : Pred fun p => p.unpair.1 = p.unpair.2 :=
  (isZero (add (sub left right) (sub right left))).cast fun n => by
    simp only []; split_ifs <;> omega

def eqP (ha : Cert a) (hb : Cert b) : Pred fun n => a n = b n :=
  ap2 (F := fun x y => if x = y then 1 else 0) eq2 ha hb

def lt2 : Pred fun p => p.unpair.1 < p.unpair.2 :=
  (ifz (sub right left) (const 0) (const 1)).cast fun n => by
    simp only []; split_ifs <;> omega

def ltP (ha : Cert a) (hb : Cert b) : Pred fun n => a n < b n :=
  ap2 (F := fun x y => if x < y then 1 else 0) lt2 ha hb

def notP (hp : Pred p) : Pred fun n => ¬ p n :=
  (ifz hp (const 1) (const 0)).cast fun n => by by_cases h : p n <;> simp [h]

def andP (hp : Pred p) (hq : Pred q) : Pred fun n => p n ∧ q n :=
  (ifz hp (const 0) hq).cast fun n => by by_cases h : p n <;> by_cases h' : q n <;> simp [h, h']

def orP (hp : Pred p) (hq : Pred q) : Pred fun n => p n ∨ q n :=
  (ifz hp hq (const 1)).cast fun n => by by_cases h : p n <;> by_cases h' : q n <;> simp [h, h']

def max2 : Cert fun p => Max.max p.unpair.1 p.unpair.2 :=
  (add left (sub right left)).cast fun n => by rw [Nat.max_def]; split_ifs <;> omega

def max (ha : Cert a) (hb : Cert b) : Cert fun n => Max.max (a n) (b n) :=
  ap2 (F := fun x y => Max.max x y) max2 ha hb

/-! ## Division, modulus, powers -/

/-- One step of the division counter `(q, r) ↦ (q, r) + 1` modulo `d`. -/
def dmStep (d s : ℕ) : ℕ :=
  if s.unpair.2 + 1 = d then Nat.pair (s.unpair.1 + 1) 0 else Nat.pair s.unpair.1 (s.unpair.2 + 1)

theorem dmStep_spec (d i : ℕ) :
    dmStep d (Nat.pair (i / d) (i % d)) = Nat.pair ((i + 1) / d) ((i + 1) % d) := by
  unfold dmStep
  simp only [Nat.unpair_pair]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have h1 := Nat.div_add_mod i d
    have h2 := Nat.mod_lt i hd
    split_ifs with h
    · have := (Nat.div_mod_unique hd).mpr (show 0 + d * (i / d + 1) = i + 1 ∧ 0 < d by
        constructor <;> nlinarith)
      rw [this.1, this.2]
    · have := (Nat.div_mod_unique hd).mpr (show (i % d + 1) + d * (i / d) = i + 1 ∧ i % d + 1 < d by
        constructor <;> omega)
      rw [this.1, this.2]

theorem dm_iter (d : ℕ) : ∀ i, (dmStep d)^[i] 0 = Nat.pair (i / d) (i % d)
  | 0 => by simp [Nat.pair]
  | i + 1 => by rw [Function.iterate_succ_apply', dm_iter d i, dmStep_spec]

def dmStepC : Cert fun p => dmStep p.unpair.1 p.unpair.2 :=
  (ite (eqP (comp succ (comp right right)) left)
    (pair (comp succ (comp left right)) zero)
    (pair (comp left right) (comp succ (comp right right)))).cast fun n => by
      simp only [dmStep]

/-- On `pair i d`: `pair (i / d) (i % d)`. -/
def divmod2 : Cert fun p => Nat.pair (p.unpair.1 / p.unpair.2) (p.unpair.1 % p.unpair.2) :=
  (iter (k := fun p => p.unpair.1) (H := fun p s => dmStep p.unpair.2 s) zero
    (ap2 (F := dmStep) dmStepC (comp right left) right) left).cast
    fun n => by rw [dm_iter]

/-- Halving step `(q, r) ↦ (q, r) + 1` modulo 2. -/
def h2Step (s : ℕ) : ℕ :=
  if s.unpair.2 = 0 then Nat.pair s.unpair.1 1 else Nat.pair (s.unpair.1 + 1) 0

theorem h2_iter : ∀ i, h2Step^[i] 0 = Nat.pair (i / 2) (i % 2)
  | 0 => by simp [Nat.pair]
  | i + 1 => by
    rw [Function.iterate_succ_apply', h2_iter i, ← dmStep_spec]
    simp only [h2Step, dmStep, Nat.unpair_pair]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

/-- `n ↦ pair (n / 2) (n % 2)`. -/
def half : Cert fun n => Nat.pair (n / 2) (n % 2) :=
  (iter (H := fun _ s => h2Step s) zero
    ((ifz (comp right right) (pair (comp left right) (const 1))
      (pair (comp succ (comp left right)) zero)).cast fun p => by simp only [h2Step]) id).cast
    fun n => h2_iter n

def div (ha : Cert a) (hb : Cert b) : Cert fun n => a n / b n :=
  (comp left (ap2 (F := fun i d => Nat.pair (i / d) (i % d)) divmod2 ha hb)).cast fun n => by simp

def mod (ha : Cert a) (hb : Cert b) : Cert fun n => a n % b n :=
  (comp right (ap2 (F := fun i d => Nat.pair (i / d) (i % d)) divmod2 ha hb)).cast fun n => by simp

def pow2 : Cert fun p => p.unpair.1 ^ p.unpair.2 :=
  (iter (H := fun n x => x * n.unpair.1) (const 1) (mul right (comp left left)) right).cast fun n => by
    induction n.unpair.2 with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ]

def pow (ha : Cert a) (hb : Cert b) : Cert fun n => a n ^ b n := ap2 pow2 ha hb


/-! ## Loops over a range -/

/-- `foldR F n j acc`: apply `F n i` for `i = 0, …, j-1` starting from `acc`. -/
def foldR (F : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc => F n j (foldR F n j acc)

theorem rec_eq_foldR (F : ℕ → ℕ → ℕ → ℕ) (n acc : ℕ) : ∀ j,
    Nat.rec (motive := fun _ => ℕ) acc (fun y ih => F n y ih) j = foldR F n j acc
  | 0 => rfl
  | j + 1 => by
    show F n j (Nat.rec (motive := fun _ => ℕ) acc (fun y ih => F n y ih) j) = _
    rw [rec_eq_foldR F n acc j]; rfl

/-- `n ↦ foldR F n (N n) (g n)`, where `hF` certifies `pair n (pair i acc) ↦ F n i acc`. -/
def loopR (hg : Cert g) {F : ℕ → ℕ → ℕ → ℕ}
    (hF : Cert fun p => F p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2)
    {N : ℕ → ℕ} (hN : Cert N) : Cert fun n => foldR F n (N n) (g n) :=
  (comp (prec hg (hF.cast fun p => rfl)) (pair id hN)).cast fun n => by
    simp only [Nat.unpair_pair]
    exact rec_eq_foldR (fun n y ih => F n y ih) n (g n) (N n) |>.trans rfl

theorem foldR_bex {P : ℕ → ℕ → Prop} [∀ n, DecidablePred (P n)] (n : ℕ) : ∀ j,
    foldR (fun n i acc => if P n i then 1 else acc) n j 0 = if ∃ i < j, P n i then 1 else 0
  | 0 => by simp [foldR]
  | j + 1 => by
    simp only [foldR, foldR_bex n j]
    by_cases h : P n j
    · simp only [h, ite_true]; rw [ite_eq_left ⟨j, by omega, h⟩]
    · simp only [h, ite_false]
      congr 1
      apply propext
      constructor
      · rintro ⟨i, hi, hp⟩; exact ⟨i, by omega, hp⟩
      · rintro ⟨i, hi, hp⟩
        refine ⟨i, ?_, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
        · exact h'
        · subst h'; exact absurd hp h

/-- Bounded existential: `n ↦ [∃ i < N n, P n i]`. -/
def bex {P : ℕ → ℕ → Prop} [∀ n, DecidablePred (P n)]
    (hP : Cert fun p => if P p.unpair.1 p.unpair.2 then 1 else 0) {N : ℕ → ℕ} (hN : Cert N) :
    Pred fun n => ∃ i < N n, P n i :=
  (loopR (F := fun n i acc => if P n i then 1 else acc) zero
    (ite (p := fun p => P p.unpair.1 p.unpair.2.unpair.1)
      ((comp hP (pair left (comp left right))).cast fun p => by simp)
      (const 1) (comp right right)) hN).cast fun n => foldR_bex n (N n)

end Cert

end BBB
