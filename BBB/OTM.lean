import BBB.Run

/-!
# Literal oracle Turing machines (work tape + query tape)

An `OTM q` has `q` states, a binary work tape and a binary query tape (both two-way
infinite, blank = `false`, represented as zippers `(left, head, right)` with the left
list read outward from the head). The transition `δ state workSymbol querySymbol` is
one of
* `halt`;
* `step ww dw wq dq s'`: write `ww` on the work tape and move its head (`dw = true` is
  right), write `wq` on the query tape and move its head, go to state `s'`;
* `query r`: if the query tape holds `k` ones, then after this step the query tape
  holds exactly `BB k` ones with the head on the first of them (blank tape if
  `BB k = 0`), the work tape is unchanged, and the state is `r`. This costs one step.

The input `n` is written in unary on the work tape (head on the first `1`), the query
tape starts blank.

`BBB_ge_OTM`: for every such machine there is `c` with
`BBB (n + c) ≥` (number of steps of the machine with the true `BB` oracle on input `n`).
The proof transports the machine to a `POM` through `Primcodable` configurations.
-/

set_option linter.unusedSectionVars false

namespace BBB

open Primrec Encodable

/-! ## Transport: primitive recursive step data on any `Primcodable` type -/

structure PrimData (C : Type) [Primcodable C] where
  kind : C → ℕ
  nxt : C → C
  qk : C → ℕ
  cont : C → ℕ → C
  hkind : Primrec kind
  hnxt : Primrec nxt
  hqk : Primrec qk
  hcont : Primrec₂ cont

namespace PrimData

variable {C : Type} [Primcodable C] (D : PrimData C)

def toOM : OracleMachine where
  Cfg := C
  step c := if D.kind c = 0 then .halt else if D.kind c = 1 then .next (D.nxt c)
    else .query (D.qk c) (D.cont c)

def toPOM : POM where
  kind n := (decode (α := C) n).elim 0 D.kind
  nxt n := (decode (α := C) n).elim 0 fun x => encode (D.nxt x)
  qk n := (decode (α := C) n).elim 0 D.qk
  cont n a := (decode (α := C) n).elim 0 fun x => encode (D.cont x a)
  hkind := (Primrec.option_casesOn Primrec.decode (Primrec.const 0)
    (D.hkind.comp snd).to₂).of_eq fun n => by cases decode (α := C) n <;> rfl
  hnxt := (Primrec.option_casesOn Primrec.decode (Primrec.const 0)
    (Primrec.encode.comp (D.hnxt.comp snd)).to₂).of_eq fun n => by cases decode (α := C) n <;> rfl
  hqk := (Primrec.option_casesOn Primrec.decode (Primrec.const 0)
    (D.hqk.comp snd).to₂).of_eq fun n => by cases decode (α := C) n <;> rfl
  hcont := (Primrec.option_casesOn (Primrec.decode.comp fst) (Primrec.const 0)
    (Primrec.encode.comp (D.hcont.comp snd (snd.comp fst))).to₂).of_eq fun p => by
      dsimp only; cases decode (α := C) p.1 <;> rfl

theorem step_toPOM (x : C) : D.toPOM.toOM.step (encode x) =
    if D.kind x = 0 then .halt else if D.kind x = 1 then .next (encode (D.nxt x))
      else .query (D.qk x) fun a => encode (D.cont x a) := by
  simp only [POM.toOM, toPOM, encodek, Option.elim]

theorem step_toOM (x : C) : D.toOM.step x =
    if D.kind x = 0 then .halt else if D.kind x = 1 then .next (D.nxt x)
      else .query (D.qk x) (D.cont x) := rfl

theorem run_toPOM (g : ℕ → Option ℕ) : ∀ (f : ℕ) (x : C),
    run D.toPOM.toOM g f (encode x) = run D.toOM g f x
  | 0, x => by
    erw [run.eq_1, run.eq_1, step_toPOM, step_toOM]
    split_ifs <;> rfl
  | f + 1, x => by
    erw [run.eq_2, run.eq_2, step_toPOM, step_toOM]
    by_cases h0 : D.kind x = 0
    · simp only [h0, ↓reduceIte]
    · by_cases h1 : D.kind x = 1
      · simp only [h1, ↓reduceIte, one_ne_zero]
        erw [run_toPOM g f]
      · simp only [h0, h1, ↓reduceIte]
        cases g (D.qk x) with
        | none => rfl
        | some a => dsimp only; erw [run_toPOM g f]

end PrimData

/-! ## Tapes -/

/-- A binary tape as a zipper: (cells left of the head, nearest first; head; right). -/
abbrev Tape := List Bool × Bool × List Bool

namespace Tape

def blank : Tape := ([], false, [])

/-- Write `w` under the head, then move right (`d = true`) or left. -/
def move (d w : Bool) (z : Tape) : Tape :=
  if d then (w :: z.1, z.2.2.headI, z.2.2.tail) else (z.1.tail, z.1.headI, w :: z.2.2)

/-- Number of ones on the tape. -/
def ones (z : Tape) : ℕ := z.1.count true + z.2.1.toNat + z.2.2.count true

/-- `a` ones, head on the first one (blank tape if `a = 0`). -/
def unary : ℕ → Tape
  | 0 => blank
  | a + 1 => ([], true, List.replicate a true)

theorem ones_unary (a : ℕ) : (unary a).ones = a := by
  cases a <;> simp [unary, ones, blank]; omega

theorem count_eq_sum (L : List Bool) : L.count true = (L.map Bool.toNat).sum := by
  induction L with
  | nil => rfl
  | cons b L ih => cases b <;> simp [ih]; omega

theorem move_primrec : Primrec fun p : Bool × Bool × Tape => move p.1 p.2.1 p.2.2 := by
  have hz : Primrec fun p : Bool × Bool × Tape => p.2.2 := snd.comp snd
  have hw : Primrec fun p : Bool × Bool × Tape => p.2.1 := fst.comp snd
  have hl := fst.comp hz
  have hr := snd.comp (snd.comp hz)
  refine (Primrec.cond fst
    (Primrec.pair (Primrec.list_cons.comp hw hl)
      (Primrec.pair (Primrec.list_headI.comp hr) (Primrec.list_tail.comp hr)))
    (Primrec.pair (Primrec.list_tail.comp hl)
      (Primrec.pair (Primrec.list_headI.comp hl) (Primrec.list_cons.comp hw hr)))).of_eq
    fun p => by cases p.1 <;> rfl

theorem toNat_primrec' : Primrec Bool.toNat :=
  (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b => by cases b <;> rfl

theorem count_primrec : Primrec fun L : List Bool => L.count true :=
  (Primrec.list_sum (Primrec.list_map Primrec.id (toNat_primrec'.comp snd).to₂)).of_eq
    fun L => (count_eq_sum L).symm

theorem ones_primrec : Primrec ones :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (count_primrec.comp fst)
    (toNat_primrec'.comp (fst.comp snd))) (count_primrec.comp (snd.comp snd))

theorem unary_primrec : Primrec unary := by
  have hrep : Primrec fun a : ℕ => (List.range (a - 1)).map fun _ => true :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
      (Primrec.const true)
  refine (Primrec.cond (Primrec.beq.comp Primrec.id (Primrec.const 0)) (Primrec.const blank)
    (Primrec.pair (Primrec.const []) (Primrec.pair (Primrec.const true) hrep))).of_eq fun a => ?_
  cases a with
  | zero => rfl
  | succ a => simp [unary, List.map_const']

end Tape

/-! ## Oracle Turing machines -/

inductive Act (q : ℕ) where
  | halt : Act q
  | step (ww dw wq dq : Bool) (nxt : Fin q) : Act q
  | query (ret : Fin q) : Act q

structure OTM (q : ℕ) where
  δ : Fin q → Bool → Bool → Act q
  start : Fin q

namespace OTM

variable {q : ℕ} (M : OTM q)

/-- Configuration: (state, work tape, query tape). -/
abbrev Cfg (q : ℕ) := Fin q × Tape × Tape

/-- The machine as an oracle machine (one step per transition, queries included). -/
def toOM : OracleMachine where
  Cfg := Cfg q
  step x :=
    match M.δ x.1 x.2.1.2.1 x.2.2.2.1 with
    | .halt => .halt
    | .step ww dw wq dq s => .next (s, Tape.move dw ww x.2.1, Tape.move dq wq x.2.2)
    | .query r => .query x.2.2.ones fun a => (r, x.2.1, Tape.unary a)

/-- Input `n` in unary on the work tape, blank query tape. -/
def init (n : ℕ) : Cfg q := (M.start, Tape.unary n, Tape.blank)

/-! ### Step data as finite tables -/

abbrev Key (q : ℕ) := Fin q × Bool × Bool

def key (x : Cfg q) : Key q := (x.1, x.2.1.2.1, x.2.2.2.1)

def act (k : Key q) : Act q := M.δ k.1 k.2.1 k.2.2

def kindT (k : Key q) : ℕ :=
  match M.act k with | .halt => 0 | .step .. => 1 | .query _ => 2

def stT (k : Key q) : Fin q :=
  match M.act k with | .halt => k.1 | .step _ _ _ _ s => s | .query r => r

def wwT (k : Key q) : Bool := match M.act k with | .step ww _ _ _ _ => ww | _ => false
def dwT (k : Key q) : Bool := match M.act k with | .step _ dw _ _ _ => dw | _ => false
def wqT (k : Key q) : Bool := match M.act k with | .step _ _ wq _ _ => wq | _ => false
def dqT (k : Key q) : Bool := match M.act k with | .step _ _ _ dq _ => dq | _ => false

theorem key_primrec : Primrec (key (q := q)) :=
  Primrec.pair fst (Primrec.pair (fst.comp (snd.comp (fst.comp snd)))
    (fst.comp (snd.comp (snd.comp snd))))

def data : PrimData (Cfg q) where
  kind x := M.kindT (key x)
  nxt x := (M.stT (key x), Tape.move (M.dwT (key x)) (M.wwT (key x)) x.2.1,
    Tape.move (M.dqT (key x)) (M.wqT (key x)) x.2.2)
  qk x := x.2.2.ones
  cont x a := (M.stT (key x), x.2.1, Tape.unary a)
  hkind := (Primrec.dom_finite M.kindT).comp key_primrec
  hnxt := Primrec.pair ((Primrec.dom_finite M.stT).comp key_primrec)
    (Primrec.pair (Tape.move_primrec.comp (Primrec.pair ((Primrec.dom_finite M.dwT).comp key_primrec)
        (Primrec.pair ((Primrec.dom_finite M.wwT).comp key_primrec) (fst.comp snd))))
      (Tape.move_primrec.comp (Primrec.pair ((Primrec.dom_finite M.dqT).comp key_primrec)
        (Primrec.pair ((Primrec.dom_finite M.wqT).comp key_primrec) (snd.comp snd)))))
  hqk := Tape.ones_primrec.comp (snd.comp snd)
  hcont := Primrec.pair ((Primrec.dom_finite M.stT).comp (key_primrec.comp fst))
    (Primrec.pair (fst.comp (snd.comp fst)) (Tape.unary_primrec.comp snd))

theorem step_eq (x : Cfg q) : M.toOM.step x = M.data.toOM.step x := by
  unfold toOM PrimData.toOM
  dsimp only
  split <;> rename_i h <;> simp [data, kindT, stT, wwT, dwT, wqT, dqT, act, key, h]

theorem run_eq_data (g : ℕ → Option ℕ) : ∀ (f : ℕ) (x : Cfg q),
    run M.toOM g f x = run M.data.toOM g f x
  | 0, x => by
    erw [run.eq_1, run.eq_1, ← M.step_eq]; cases M.toOM.step x <;> rfl
  | f + 1, x => by
    erw [run.eq_2, run.eq_2, ← M.step_eq]
    cases M.toOM.step x with
    | halt => rfl
    | next c => dsimp only; exact congrArg _ (run_eq_data g f c)
    | query k κ =>
      dsimp only
      cases g k with
      | none => rfl
      | some a => dsimp only; exact congrArg _ (run_eq_data g f (κ a))

end OTM

/-- **Main theorem for literal oracle Turing machines.** For every oracle TM `M`
(binary work tape, binary query tape, `BB` oracle) there is a constant `c` such that
whenever `M` halts on unary input `n` after `res.1` steps, `res.1 < BBB (n + c)` (and every oracle answer is `< BBB (n + c)`). -/
theorem BBB_ge_OTM {q : ℕ} (M : OTM q) :
    ∃ c, ∀ n F res, run M.toOM (fun k => some (BB k)) F (M.init n) = some res →
      Below res (BBB (n + c)) := by
  have hinp : Primrec fun n => encode (M.init n) :=
    Primrec.encode.comp (Primrec.pair (Primrec.const M.start)
      (Primrec.pair Tape.unary_primrec (Primrec.const Tape.blank)))
  obtain ⟨c, hc⟩ := BBB_ge_POM M.data.toPOM (fun n => encode (M.init n)) hinp
  refine ⟨c, fun n F res h => hc n F res ?_⟩
  rw [PrimData.run_toPOM, ← OTM.run_eq_data]
  exact h

end BBB
