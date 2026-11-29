import BBB.Prim
import BBB.Final

/-!
# Layer 4c: primitive recursive oracle machines, and the final theorem

A `POM` is an oracle machine whose configurations are natural numbers and whose
step data (`kind`, `nxt`, `qk`, `cont`) are primitive recursive. Every oracle
Turing machine can be presented this way (configurations coded as numbers).

`BBB_ge_POM`: for every `POM` `S` and primitive recursive input map `inp`, there is a
constant `c` with `BBB (n + c) ≥` (runtime of `S^BB` on `inp n`) for all `n`.
-/

set_option linter.unusedSectionVars false

namespace BBB

open Primrec

structure POM where
  kind : ℕ → ℕ
  nxt : ℕ → ℕ
  qk : ℕ → ℕ
  cont : ℕ → ℕ → ℕ
  hkind : Primrec kind
  hnxt : Primrec nxt
  hqk : Primrec qk
  hcont : Primrec₂ cont

namespace POM

variable (S : POM)

def toOM : OracleMachine where
  Cfg := ℕ
  step c := if S.kind c = 0 then .halt else if S.kind c = 1 then .next (S.nxt c)
    else .query (S.qk c) (S.cont c)

/-- Iteration state: (configuration, steps, answers reversed, status 0/1/2). -/
abbrev IS := ℕ × ℕ × List (ℕ × ℕ) × ℕ

def itStep (g : ℕ → Option ℕ) (x : IS) : IS :=
  if x.2.2.2 ≠ 0 then x
  else if S.kind x.1 = 0 then (x.1, x.2.1, x.2.2.1, 1)
  else if S.kind x.1 = 1 then (S.nxt x.1, x.2.1 + 1, x.2.2.1, 0)
  else match g (S.qk x.1) with
    | none => (x.1, x.2.1, x.2.2.1, 2)
    | some a => (S.cont x.1 a, x.2.1 + 1, (S.qk x.1, a) :: x.2.2.1, 0)

def finalize (x : IS) : Option (ℕ × List (ℕ × ℕ)) :=
  if x.2.2.2 = 1 then some (x.2.1, x.2.2.1.reverse)
  else if x.2.2.2 = 0 ∧ S.kind x.1 = 0 then some (x.2.1, x.2.2.1.reverse) else none

theorem itStep_fixed (g : ℕ → Option ℕ) (x : IS) (hx : x.2.2.2 ≠ 0) :
    ∀ f, (S.itStep g)^[f] x = x
  | 0 => rfl
  | f + 1 => by
    rw [Function.iterate_succ_apply, show S.itStep g x = x by simp [itStep, hx]]
    exact itStep_fixed g x hx f

theorem finalize_iter (g : ℕ → Option ℕ) : ∀ (f c s : ℕ) (acc : List (ℕ × ℕ)),
    S.finalize ((S.itStep g)^[f] (c, s, acc, 0)) =
      (run S.toOM g f c).map fun r => (r.1 + s, acc.reverse ++ r.2)
  | 0, c, s, acc => by
    simp only [Function.iterate_zero, id, finalize, run]
    by_cases hk : S.kind c = 0
    · simp [toOM, hk]
    · by_cases hk1 : S.kind c = 1 <;> simp [toOM, hk, hk1]
  | f + 1, c, s, acc => by
    rw [Function.iterate_succ_apply]
    by_cases hk : S.kind c = 0
    · rw [show S.itStep g (c, s, acc, 0) = (c, s, acc, 1) by simp [itStep, hk],
        itStep_fixed S g _ (by simp)]
      simp [finalize, run, toOM, hk]
    · by_cases hk1 : S.kind c = 1
      · rw [show S.itStep g (c, s, acc, 0) = (S.nxt c, s + 1, acc, 0) by simp [itStep, hk, hk1],
          finalize_iter g f]
        have hs : run S.toOM g (f + 1) c = (run S.toOM g f (S.nxt c)).map
            (fun r => (r.1 + 1, r.2)) := by simp [run, toOM, hk, hk1]
        rw [hs, Option.map_map]; congr 1; funext r
        simp only [Function.comp, Prod.mk.injEq, and_true]; ring
      · cases hg : g (S.qk c) with
        | none =>
          rw [show S.itStep g (c, s, acc, 0) = (c, s, acc, 2) by simp [itStep, hk, hk1, hg],
            itStep_fixed S g _ (by simp)]
          simp [finalize, run, toOM, hk, hk1, hg]
        | some a =>
          rw [show S.itStep g (c, s, acc, 0) = (S.cont c a, s + 1, (S.qk c, a) :: acc, 0) by
              simp [itStep, hk, hk1, hg], finalize_iter g f]
          have hs : run S.toOM g (f + 1) c = (run S.toOM g f (S.cont c a)).map
              (fun r => (r.1 + 1, (S.qk c, a) :: r.2)) := by simp [run, toOM, hk, hk1, hg]
          rw [hs, Option.map_map]; congr 1; funext r
          simp only [Function.comp, Prod.mk.injEq, List.reverse_cons, List.append_assoc,
            List.singleton_append]; exact ⟨by ring, trivial⟩

theorem run_eq (g : ℕ → Option ℕ) (f c : ℕ) :
    run S.toOM g f c = S.finalize ((S.itStep g)^[f] (c, 0, [], 0)) := by
  rw [finalize_iter]; simp

/-! ## Primitive recursiveness of `run` with the approximate oracle -/

def itStepB (t : ℕ) (x : IS) : IS :=
  cond (!(x.2.2.2 == 0)) x
    (cond (S.kind x.1 == 0) (x.1, x.2.1, x.2.2.1, 1)
      (cond (S.kind x.1 == 1) (S.nxt x.1, x.2.1 + 1, x.2.2.1, 0)
        (Option.casesOn (approxN t (S.qk x.1)) (x.1, x.2.1, x.2.2.1, 2)
          fun a => (S.cont x.1 a, x.2.1 + 1, (S.qk x.1, a) :: x.2.2.1, 0))))

theorem itStepB_eq (t : ℕ) (x : IS) : S.itStepB t x = S.itStep (approxN t) x := by
  unfold itStepB itStep
  by_cases h0 : x.2.2.2 = 0
  · simp only [h0, beq_self_eq_true, Bool.not_true, Bool.cond_false, ne_eq, not_true_eq_false, ite_false]
    by_cases hk : S.kind x.1 = 0
    · simp [hk]
    · by_cases hk1 : S.kind x.1 = 1
      · simp [hk1]
      · simp only [hk, hk1, beq_iff_eq, ite_false, Bool.false_eq_true, Bool.cond_false,
          show (S.kind x.1 == 0) = false by simpa using hk,
          show (S.kind x.1 == 1) = false by simpa using hk1]
        cases approxN t (S.qk x.1) <;> rfl
  · simp [h0]

theorem itStep_primrec : Primrec₂ fun (t : ℕ) (x : IS) => S.itStep (approxN t) x := by
  have hx1 : Primrec fun a : ℕ × IS => a.2.1 := fst.comp snd
  have hs : Primrec fun a : ℕ × IS => a.2.2.1 := fst.comp (snd.comp snd)
  have hacc : Primrec fun a : ℕ × IS => a.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have hst : Primrec fun a : ℕ × IS => a.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have hk : Primrec fun a : ℕ × IS => S.kind a.2.1 := S.hkind.comp hx1
  have hq : Primrec fun a : ℕ × IS => S.qk a.2.1 := S.hqk.comp hx1
  have hg : Primrec fun a : ℕ × IS => approxN a.1 (S.qk a.2.1) := approxN_primrec.comp fst hq
  have hsome : Primrec₂ fun (a : ℕ × IS) (v : ℕ) =>
      ((S.cont a.2.1 v, a.2.2.1 + 1, (S.qk a.2.1, v) :: a.2.2.2.1, 0) : IS) :=
    Primrec.pair (S.hcont.comp (hx1.comp fst) snd) (Primrec.pair (Primrec.succ.comp (hs.comp fst))
      (Primrec.pair (Primrec.list_cons.comp (Primrec.pair (hq.comp fst) snd) (hacc.comp fst))
        (Primrec.const 0)))
  have h2 : Primrec fun a : ℕ × IS => ((a.2.1, a.2.2.1, a.2.2.2.1, 2) : IS) :=
    Primrec.pair hx1 (Primrec.pair hs (Primrec.pair hacc (Primrec.const 2)))
  have h1 : Primrec fun a : ℕ × IS => ((a.2.1, a.2.2.1, a.2.2.2.1, 1) : IS) :=
    Primrec.pair hx1 (Primrec.pair hs (Primrec.pair hacc (Primrec.const 1)))
  have hn : Primrec fun a : ℕ × IS => ((S.nxt a.2.1, a.2.2.1 + 1, a.2.2.2.1, 0) : IS) :=
    Primrec.pair (S.hnxt.comp hx1) (Primrec.pair (Primrec.succ.comp hs)
      (Primrec.pair hacc (Primrec.const 0)))
  refine (Primrec.cond (Primrec.not.comp (Primrec.beq.comp hst (Primrec.const 0))) snd
    (Primrec.cond (Primrec.beq.comp hk (Primrec.const 0)) h1
      (Primrec.cond (Primrec.beq.comp hk (Primrec.const 1)) hn
        (Primrec.option_casesOn hg h2 hsome)))).of_eq fun a => ?_
  show _ = S.itStep (approxN a.1) a.2
  rw [← itStepB_eq]; rfl

theorem finalize_primrec : Primrec S.finalize := by
  have hst : Primrec fun x : IS => x.2.2.2 := snd.comp (snd.comp snd)
  have hres : Primrec fun x : IS => some (x.2.1, x.2.2.1.reverse) :=
    Primrec.option_some.comp (Primrec.pair (fst.comp snd)
      (Primrec.list_reverse.comp (fst.comp (snd.comp snd))))
  refine (Primrec.cond (Primrec.beq.comp hst (Primrec.const 1)) hres
    (Primrec.cond (Primrec.and.comp (Primrec.beq.comp hst (Primrec.const 0))
      (Primrec.beq.comp (S.hkind.comp fst) (Primrec.const 0))) hres
      (Primrec.const none))).of_eq fun x => ?_
  unfold finalize
  by_cases h1 : x.2.2.2 = 1
  · simp [h1]
  · by_cases h0 : x.2.2.2 = 0
    · by_cases hk : S.kind x.1 = 0 <;> simp [h0, hk]
    · simp [h1, h0]

/-- The round-`t` simulation is primitive recursive in `(n, t)`. -/
theorem runApprox_primrec (inp : ℕ → ℕ) (hinp : Primrec inp) :
    Primrec fun p : ℕ × ℕ => run S.toOM (approxN p.2) p.2 (inp p.1) := by
  have hit : Primrec fun p : ℕ × ℕ => (S.itStep (approxN p.2))^[p.2] ((inp p.1, 0, [], 0) : IS) :=
    Primrec.nat_iterate snd (Primrec.pair (hinp.comp fst) (Primrec.const _))
      ((S.itStep_primrec).comp (snd.comp fst) snd)
  exact (S.finalize_primrec.comp hit).of_eq fun p => (S.run_eq _ _ _).symm

end POM

/-! ## Codes for primitive recursive functions -/

theorem code_of_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ c : Nat.Partrec.Code, ∀ v, f v ∈ c.eval v := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hf))
  exact ⟨c, fun v => by rw [hc]; simp⟩

/-! ## The round function -/

namespace POM
variable (S : POM) (inp : ℕ → ℕ)

abbrev Res := Option (ℕ × List (ℕ × ℕ))

def cur (n t : ℕ) : Res := run S.toOM (approxN t) t (inp n)

def roundF (x : ℕ) : ℕ :=
  Nat.pair
    (cond ((S.cur inp x.unpair.1 x.unpair.2.unpair.1).isSome &&
      (x.unpair.2.unpair.1 == 0 ||
        !(x.unpair.2.unpair.2 == Encodable.encode (S.cur inp x.unpair.1 x.unpair.2.unpair.1))))
      1 0)
    (Nat.pair x.unpair.1 (Nat.pair (x.unpair.2.unpair.1 + 1)
      (Encodable.encode (S.cur inp x.unpair.1 x.unpair.2.unpair.1))))

theorem roundF_primrec (hinp : Primrec inp) : Primrec (S.roundF inp) := by
  have hn : Primrec fun x : ℕ => x.unpair.1 := fst.comp Primrec.unpair
  have ht : Primrec fun x : ℕ => x.unpair.2.unpair.1 := fst.comp (Primrec.unpair.comp (snd.comp Primrec.unpair))
  have hp : Primrec fun x : ℕ => x.unpair.2.unpair.2 := snd.comp (Primrec.unpair.comp (snd.comp Primrec.unpair))
  have hc : Primrec fun x : ℕ => S.cur inp x.unpair.1 x.unpair.2.unpair.1 :=
    (S.runApprox_primrec inp hinp).comp (Primrec.pair hn ht)
  have he : Primrec fun x : ℕ => Encodable.encode (S.cur inp x.unpair.1 x.unpair.2.unpair.1) :=
    Primrec.encode.comp hc
  have hb := Primrec.and.comp (Primrec.option_isSome.comp hc)
    (Primrec.or.comp (Primrec.beq.comp ht (Primrec.const 0))
      (Primrec.not.comp (Primrec.beq.comp hp he)))
  exact Primrec₂.natPair.comp (Primrec.cond hb (Primrec.const 1) (Primrec.const 0))
    (Primrec₂.natPair.comp hn (Primrec₂.natPair.comp (Primrec.succ.comp ht) he))

/-- Run result of the previous round (none before round 0). -/
def prevRun (n : ℕ) : ℕ → Res
  | 0 => none
  | t + 1 => S.cur inp n t

def st (n t : ℕ) : ℕ := Nat.pair n (Nat.pair t (Encodable.encode (S.prevRun inp n t)))

theorem cur_eq (n t : ℕ) : S.cur inp n t = run S.toOM (approxC t) t (inp n) := by
  unfold cur; congr 1; funext k; exact approxN_eq t k

theorem roundF_st (n t : ℕ) :
    S.roundF inp (S.st inp n t) =
      Nat.pair (if beepB S.toOM (inp n) t then 1 else 0) (S.st inp n (t + 1)) := by
  simp only [roundF, st, Nat.unpair_pair, prevRun]
  congr 1
  unfold beepB
  rw [← cur_eq]
  rcases t with _ | t
  · cases S.cur inp n 0 <;> simp
  · simp only [prevRun, Nat.add_sub_cancel, ← cur_eq]
    cases h : S.cur inp n (t + 1) with
    | none => simp
    | some r =>
      simp only [Option.isSome_some, Bool.true_and, Nat.add_one_ne_zero, beq_iff_eq,
        decide_false, Bool.false_or]
      by_cases he : S.cur inp n t = some r
      · simp [he]
      · have : Encodable.encode (S.cur inp n t) ≠ Encodable.encode (some r) :=
          fun h' => he (Encodable.encode_injective h')
        simp [he]; simpa using this

end POM

/-- **Main theorem.** For every primitive recursive oracle machine `S` (configurations
coded as naturals) and primitive recursive input map `inp`, there is a constant `c`
such that `BBB (n + c)` is at least the running time of `S^BB` on input `inp n`. -/
theorem BBB_ge_POM (S : POM) (inp : ℕ → ℕ) (hinp : Primrec inp) :
    ∃ c, ∀ n F res, run S.toOM (fun k => some (BB k)) F (inp n) = some res →
      Below res (BBB (n + c)) := by
  obtain ⟨cR, hcR⟩ := code_of_primrec (S.roundF_primrec inp hinp)
  have hinit : Primrec fun n : ℕ => S.st inp n 0 :=
    Primrec₂.natPair.comp Primrec.id (Primrec.const _)
  obtain ⟨cI, hcI⟩ := code_of_primrec hinit
  refine ⟨_, BBB_ge_of_codes S.toOM inp cI cR (S.st inp) (fun n => hcI n) (fun n t => ?_)⟩
  have := hcR (S.st inp n t)
  rwa [POM.roundF_st] at this

end BBB
