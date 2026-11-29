import BBB.BLC
import BBB.SLMacro2

/-!
# Compiling the structured language `St` directly to block-layout fragments

`ifz x s t` becomes one non-destructive test of block `x`; `rep x b` a loop on the fused
test-and-decrement fragment `tdB`. Register `T` is the temporary used by `add`.
Correctness (`compileS_correct`) is stated against the total semantics `St.sem`.
-/

set_option linter.unusedSectionVars false

namespace BBB
namespace BL

open Frag

variable {lay : List ℕ}

/-! ## Register-level run lemmas for the basic fragments -/

section regs
variable (hnd : lay.Nodup)
include hnd

theorem inc_reg {x : ℕ} (hx : x ∈ lay) (r : ℕ → ℕ) :
    ∃ K, (incB (lay.idxOf x)).Runs (incB _).start (encT lay r) 0 K ()
      (encT lay (Function.update r x (r x + 1))) 0 := by
  obtain ⟨K, hK⟩ := incB_runs ((lay.take (lay.idxOf x)).map r) ((lay.drop (lay.idxOf x + 1)).map r)
    (r x)
  rw [pre_len hx] at hK
  refine ⟨K, ?_⟩
  simp only [encT]; rw [lay_split' hnd hx r, lay_split hnd hx r]; exact hK

theorem dec_reg {x : ℕ} (hx : x ∈ lay) (r : ℕ → ℕ) :
    ∃ K, (decB (lay.idxOf x)).Runs (decB _).start (encT lay r) 0 K ()
      (encT lay (Function.update r x (r x - 1))) 0 := by
  obtain ⟨K, hK⟩ := decB_runs ((lay.take (lay.idxOf x)).map r) ((lay.drop (lay.idxOf x + 1)).map r)
    (r x)
  rw [pre_len hx] at hK
  refine ⟨K, ?_⟩
  simp only [encT]; rw [lay_split' hnd hx r, lay_split hnd hx r]; exact hK

theorem test_reg {x : ℕ} (hx : x ∈ lay) (r : ℕ → ℕ) :
    ∃ K, (testB (lay.idxOf x)).Runs (testB _).start (encT lay r) 0 K (decide (0 < r x))
      (encT lay r) 0 := by
  obtain ⟨K, hK⟩ := testB_runs ((lay.take (lay.idxOf x)).map r)
    ((lay.drop (lay.idxOf x + 1)).map r) (r x)
  rw [pre_len hx, ← lay_split' hnd hx r] at hK
  exact ⟨K, hK⟩

theorem td_reg {x : ℕ} (hx : x ∈ lay) (r : ℕ → ℕ) :
    ∃ K, (tdB (lay.idxOf x)).Runs (tdB _).start (encT lay r) 0 K (decide (0 < r x))
      (encT lay (Function.update r x (r x - 1))) 0 := by
  obtain ⟨K, hK⟩ := tdB_runs ((lay.take (lay.idxOf x)).map r) ((lay.drop (lay.idxOf x + 1)).map r)
    (r x)
  rw [pre_len hx] at hK
  refine ⟨K, ?_⟩
  simp only [encT]; rw [lay_split' hnd hx r, lay_split hnd hx r]; exact hK

end regs

/-! ## Combinators -/

variable {Λ Λa Λb : Type}

def seqF (A : Frag Λa Unit) (B : Frag Λb Unit) : Frag (Λa ⊕ Λb) Unit :=
  Frag.wire A B fun _ => .inl B.start

def repF (p : ℕ) (B : Frag Λ Unit) : Frag (TDS p ⊕ Λ) Unit :=
  Frag.loop (Frag.wire (tdB p) (B.mapExit fun _ => (.inl () : Unit ⊕ Unit))
    fun b => if b then .inl B.start else .inr (.inr ()))

def clrF (p : ℕ) : Frag (TDS p) Unit :=
  Frag.loop ((tdB p).mapExit fun b => if b then (.inl () : Unit ⊕ Unit) else .inr ())

/-- `if reg ≠ 0 then A else B`. -/
def ifF (p : ℕ) (A : Frag Λa Unit) (B : Frag Λb Unit) : Frag (TestS p ⊕ (Λa ⊕ Λb)) Unit :=
  Frag.wire (testB p) (Frag.wire A B fun _ => .inr ())
    fun b => if b then .inl (.inl A.start) else .inl (.inr B.start)

theorem runs_seqF {A : Frag Λa Unit} {B : Frag Λb Unit} {t1 t2 t3 : ℤ → Bool}
    (h1 : ∃ K, A.Runs A.start t1 0 K () t2 0) (h2 : ∃ K, B.Runs B.start t2 0 K () t3 0) :
    ∃ K, (seqF A B).Runs (seqF A B).start t1 0 K () t3 0 := by
  obtain ⟨K1, h1⟩ := h1; obtain ⟨K2, h2⟩ := h2
  exact ⟨K1 + K2, Frag.Runs.wire_through _ _ _ h1 rfl h2⟩

theorem runs_ifF {p : ℕ} {A : Frag Λa Unit} {B : Frag Λb Unit} {t t' : ℤ → Bool} {b : Bool}
    (ht : ∃ K, (testB p).Runs (testB p).start t 0 K b t 0)
    (hA : b = true → ∃ K, A.Runs A.start t 0 K () t' 0)
    (hB : b = false → ∃ K, B.Runs B.start t 0 K () t' 0) :
    ∃ K, (ifF p A B).Runs (ifF p A B).start t 0 K () t' 0 := by
  obtain ⟨K, hK⟩ := ht
  cases b
  · obtain ⟨K2, h2⟩ := hB rfl
    exact ⟨K + K2, Frag.Runs.wire_through _ _ _ hK rfl (Frag.Runs.wire_right _ _ _ h2)⟩
  · obtain ⟨K2, h2⟩ := hA rfl
    exact ⟨K + K2, Frag.Runs.wire_through _ _ _ hK rfl (Frag.Runs.wire_out _ _ _ h2 rfl)⟩

theorem runs_repF (hnd : lay.Nodup) {x : ℕ} (hx : x ∈ lay) (B : Frag Λ Unit)
    (P : (ℕ → ℕ) → Prop) (G : (ℕ → ℕ) → (ℕ → ℕ))
    (hG : ∀ r, P r → r x ≠ 0 → G r x = r x - 1 ∧ P (G r))
    (hB : ∀ r, P r → r x ≠ 0 → ∃ K, B.Runs B.start (encT lay (Function.update r x (r x - 1))) 0 K ()
      (encT lay (G r)) 0) :
    ∀ r, P r → ∃ K, (repF (lay.idxOf x) B).Runs (repF (lay.idxOf x) B).start (encT lay r) 0 K ()
      (encT lay (G^[r x] r)) 0 := by
  intro r hP
  generalize hn : r x = n
  induction n generalizing r with
  | zero =>
    obtain ⟨K, hK⟩ := td_reg hnd hx r
    rw [hn] at hK
    simp only [Nat.lt_irrefl, decide_false, Nat.zero_sub] at hK
    rw [show Function.update r x 0 = r by rw [← hn]; exact Function.update_eq_self _ _] at hK
    exact ⟨K, Frag.Runs.loop_exit _ (Frag.Runs.wire_out _ _ _ hK rfl)⟩
  | succ n ih =>
    obtain ⟨K, hK⟩ := td_reg hnd hx r
    rw [hn, show decide (0 < n + 1) = true by simp] at hK
    obtain ⟨Kb, hb⟩ := hB r hP (by omega)
    rw [hn] at hb
    obtain ⟨hGx, hPG⟩ := hG r hP (by omega)
    obtain ⟨Kl, hl⟩ := ih (G r) hPG (by rw [hGx, hn]; rfl)
    refine ⟨K + Kb + Kl, ?_⟩
    rw [Function.iterate_succ_apply]
    exact Frag.Runs.loop_again _ (Frag.Runs.wire_through _ _ _ hK rfl (hb.mapExit _)) hl

theorem runs_clrF (hnd : lay.Nodup) {x : ℕ} (hx : x ∈ lay) :
    ∀ r : ℕ → ℕ, ∃ K, (clrF (lay.idxOf x)).Runs (clrF _).start (encT lay r) 0 K ()
      (encT lay (Function.update r x 0)) 0 := by
  intro r
  generalize hn : r x = n
  induction n generalizing r with
  | zero =>
    obtain ⟨K, hK⟩ := td_reg hnd hx r
    rw [hn] at hK
    simp only [Nat.lt_irrefl, decide_false, Nat.zero_sub] at hK
    exact ⟨K, Frag.Runs.loop_exit _ (hK.mapExit _)⟩
  | succ n ih =>
    obtain ⟨K, hK⟩ := td_reg hnd hx r
    rw [hn, show decide (0 < n + 1) = true by simp, show n + 1 - 1 = n by omega] at hK
    obtain ⟨Kl, hl⟩ := ih (Function.update r x n) (by simp)
    rw [Function.update_idem] at hl
    exact ⟨K + Kl, Frag.Runs.loop_again _ (hK.mapExit _) hl⟩

/-! ## Semantics of the desugared primitives -/

namespace Des
open BBB.St Function

theorem iter_add (c : ℕ) : ∀ n v, (fun v : ℕ => v + c)^[n] v = v + c * n
  | 0, v => by simp
  | n + 1, v => by rw [Function.iterate_succ_apply', iter_add c n]; ring

theorem sem_mvD {x y : ℕ} (h : x ≠ y) (r : ℕ → ℕ) :
    sem (.rep y (.inc x)) r = sem (.mv x y) r := by
  have e : r = (fun n v => update (update r y n) x v) (r y) (r x) := by regs
  have h1 := BBB.St.sem_rep_eq (x := y) (b := .inc x) (fun n v => update (update r y n) x v)
    (fun v => v + 1) (fun n a => by simp [update_of_ne (Ne.symm h)])
    (fun n v => by simp only [sem_inc]; regs) (r y) (r x)
  calc sem (.rep y (.inc x)) r
      = sem (.rep y (.inc x)) ((fun n v => update (update r y n) x v) (r y) (r x)) := by rw [← e]
    _ = _ := h1
    _ = sem (.mv x y) r := by
        have := iter_add 1 (r y) (r x)
        simp only [one_mul] at this
        rw [this]; simp only [sem_mv]; try regs

theorem sem_mv2D {x y : ℕ} (h : x ≠ y) (r : ℕ → ℕ) :
    sem (.rep y (.seq (.inc x) (.inc x))) r = sem (.mv2 x y) r := by
  have e : r = (fun n v => update (update r y n) x v) (r y) (r x) := by regs
  have h1 := BBB.St.sem_rep_eq (x := y) (b := .seq (.inc x) (.inc x))
    (fun n v => update (update r y n) x v) (fun v => v + 2)
    (fun n a => by simp [update_of_ne (Ne.symm h)])
    (fun n v => by simp only [sem_seq, sem_inc]; regs) (r y) (r x)
  calc sem (.rep y (.seq (.inc x) (.inc x))) r
      = sem (.rep y (.seq (.inc x) (.inc x)))
          ((fun n v => update (update r y n) x v) (r y) (r x)) := by rw [← e]
    _ = _ := h1
    _ = sem (.mv2 x y) r := by
        rw [iter_add 2 (r y) (r x)]; simp only [sem_mv2]; try regs

theorem sem_addD {x y T : ℕ} (hxy : x ≠ y) (hxT : x ≠ T) (hyT : y ≠ T) (r : ℕ → ℕ)
    (hT : r T = 0) :
    sem (.seq (.rep y (.seq (.inc x) (.inc T))) (.rep T (.inc y))) r = sem (.add x y) r := by
  let E1 : ℕ → ℕ × ℕ → (ℕ → ℕ) := fun n p => update (update (update r y n) x p.1) T p.2
  let E2 : ℕ → ℕ → (ℕ → ℕ) := fun n v => update (update (update r x (r x + r y)) T n) y v
  have e1 : r = E1 (r y) (r x, 0) := by simp only [E1]; regs
  have h1 := BBB.St.sem_rep_eq (x := y) (b := .seq (.inc x) (.inc T)) E1
    (fun p => (p.1 + 1, p.2 + 1))
    (fun n a => by simp [E1, update_of_ne (Ne.symm hxy), update_of_ne hyT])
    (fun n p => by simp only [E1, sem_seq, sem_inc]; regs) (r y) (r x, 0)
  have hit : ∀ n (p : ℕ × ℕ), (fun p : ℕ × ℕ => (p.1 + 1, p.2 + 1))^[n] p = (p.1 + n, p.2 + n) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => intro p; rw [Function.iterate_succ_apply', ih]; ext <;> simp <;> ring
  have h2 := BBB.St.sem_rep_eq (x := T) (b := .inc y) E2 (fun v => v + 1)
    (fun n a => by simp [E2, Function.update_apply, hyT, Ne.symm hyT]) (fun n v => by simp only [E2, sem_inc]; regs)
    (r y) 0
  calc sem (.seq (.rep y (.seq (.inc x) (.inc T))) (.rep T (.inc y))) r
      = sem (.rep T (.inc y)) (sem (.rep y (.seq (.inc x) (.inc T))) (E1 (r y) (r x, 0))) := by
        rw [sem_seq, ← e1]
    _ = sem (.rep T (.inc y)) (E1 0 ((fun p : ℕ × ℕ => (p.1 + 1, p.2 + 1))^[r y] (r x, 0))) := by
        rw [h1]
    _ = sem (.rep T (.inc y)) (E2 (r y) 0) := by
        rw [hit]; congr 1; simp only [E1, E2]; regs
    _ = _ := h2
    _ = sem (.add x y) r := by
        have := iter_add 1 (r y) 0
        simp only [one_mul] at this
        rw [this]; simp only [E2, sem_add]; regs

end Des

/-! ## The direct compiler -/

/-- A two-step no-op (right, then left). -/
def nopF : Frag (Fin 2) Unit where
  δ
    | 0, s => (s, true, .inl 1)
    | 1, s => (s, false, .inr ())
  start := 0

theorem nopF_runs (t : ℤ → Bool) : ∃ K, nopF.Runs nopF.start t 0 K () t 0 := by
  have r1 := Reach.step1 (A := nopF) (q := 0) (t := t) (h := 0) (w := t 0) (d := true) (q' := 1) rfl
  rw [Function.update_eq_self, moveHead_true] at r1
  have r2 := runs_one (A := nopF) (q := 1) (t := t) (h := 0 + 1) (w := t (0 + 1)) (d := false)
    (e := ()) rfl
  rw [Function.update_eq_self, moveHead_false] at r2
  exact ⟨_, r1.runs (by simpa using r2)⟩


def SS (lay : List ℕ) (T : ℕ) : BBB.St → Type
  | .inc x => IncS (lay.idxOf x)
  | .nop => Fin 2
  | .dec x => DecS (lay.idxOf x)
  | .clr x => TDS (lay.idxOf x)
  | .add x y => (TDS (lay.idxOf y) ⊕ (IncS (lay.idxOf x) ⊕ IncS (lay.idxOf T))) ⊕
      (TDS (lay.idxOf T) ⊕ IncS (lay.idxOf y))
  | .mv x y => TDS (lay.idxOf y) ⊕ IncS (lay.idxOf x)
  | .mv2 x y => TDS (lay.idxOf y) ⊕ (IncS (lay.idxOf x) ⊕ IncS (lay.idxOf x))
  | .seq s t => SS lay T s ⊕ SS lay T t
  | .rep x b => TDS (lay.idxOf x) ⊕ SS lay T b
  | .ifz x s t => TestS (lay.idxOf x) ⊕ (SS lay T t ⊕ SS lay T s)
  | .ifzD x s t => TestS (lay.idxOf x) ⊕ ((TDS (lay.idxOf x) ⊕ SS lay T t) ⊕ SS lay T s)

def finS (lay : List ℕ) (T : ℕ) : (s : BBB.St) → Fintype (SS lay T s)
  | .inc _ => (inferInstance : Fintype (IncS _))
  | .nop => (inferInstance : Fintype (Fin 2))
  | .dec _ => (inferInstance : Fintype (DecS _))
  | .clr _ => (inferInstance : Fintype (TDS _))
  | .add _ _ => (inferInstance : Fintype ((TDS _ ⊕ (IncS _ ⊕ IncS _)) ⊕ (TDS _ ⊕ IncS _)))
  | .mv _ _ => (inferInstance : Fintype (TDS _ ⊕ IncS _))
  | .mv2 _ _ => (inferInstance : Fintype (TDS _ ⊕ (IncS _ ⊕ IncS _)))
  | .seq s t => letI := finS lay T s; letI := finS lay T t;
      (inferInstance : Fintype (SS lay T s ⊕ SS lay T t))
  | .rep _ b => letI := finS lay T b; (inferInstance : Fintype (TDS _ ⊕ SS lay T b))
  | .ifz _ s t => letI := finS lay T s; letI := finS lay T t;
      (inferInstance : Fintype (TestS _ ⊕ (SS lay T t ⊕ SS lay T s)))
  | .ifzD _ s t => letI := finS lay T s; letI := finS lay T t;
      (inferInstance : Fintype (TestS _ ⊕ ((TDS _ ⊕ SS lay T t) ⊕ SS lay T s)))

def deqS (lay : List ℕ) (T : ℕ) : (s : BBB.St) → DecidableEq (SS lay T s)
  | .inc _ => (inferInstance : DecidableEq (IncS _))
  | .nop => (inferInstance : DecidableEq (Fin 2))
  | .dec _ => (inferInstance : DecidableEq (DecS _))
  | .clr _ => (inferInstance : DecidableEq (TDS _))
  | .add _ _ => (inferInstance : DecidableEq ((TDS _ ⊕ (IncS _ ⊕ IncS _)) ⊕ (TDS _ ⊕ IncS _)))
  | .mv _ _ => (inferInstance : DecidableEq (TDS _ ⊕ IncS _))
  | .mv2 _ _ => (inferInstance : DecidableEq (TDS _ ⊕ (IncS _ ⊕ IncS _)))
  | .seq s t => letI := deqS lay T s; letI := deqS lay T t;
      (inferInstance : DecidableEq (SS lay T s ⊕ SS lay T t))
  | .rep _ b => letI := deqS lay T b; (inferInstance : DecidableEq (TDS _ ⊕ SS lay T b))
  | .ifz _ s t => letI := deqS lay T s; letI := deqS lay T t;
      (inferInstance : DecidableEq (TestS _ ⊕ (SS lay T t ⊕ SS lay T s)))
  | .ifzD _ s t => letI := deqS lay T s; letI := deqS lay T t;
      (inferInstance : DecidableEq (TestS _ ⊕ ((TDS _ ⊕ SS lay T t) ⊕ SS lay T s)))

instance (lay : List ℕ) (T : ℕ) (s : BBB.St) : Fintype (SS lay T s) := finS lay T s
instance (lay : List ℕ) (T : ℕ) (s : BBB.St) : DecidableEq (SS lay T s) := deqS lay T s

def compileS (lay : List ℕ) (T : ℕ) : (s : BBB.St) → Frag (SS lay T s) Unit
  | .inc x => incB _
  | .nop => nopF
  | .dec x => decB _
  | .clr x => clrF _
  | .add x y => seqF (repF (lay.idxOf y) (seqF (incB (lay.idxOf x)) (incB (lay.idxOf T))))
      (repF (lay.idxOf T) (incB (lay.idxOf y)))
  | .mv x y => repF (lay.idxOf y) (incB (lay.idxOf x))
  | .mv2 x y => repF (lay.idxOf y) (seqF (incB (lay.idxOf x)) (incB (lay.idxOf x)))
  | .seq s t => seqF (compileS lay T s) (compileS lay T t)
  | .rep x b => repF (lay.idxOf x) (compileS lay T b)
  | .ifz x s t => ifF (lay.idxOf x) (compileS lay T t) (compileS lay T s)
  | .ifzD x s t => ifF (lay.idxOf x) (seqF (clrF (lay.idxOf x)) (compileS lay T t)) (compileS lay T s)

open BBB.St in
theorem compileS_correct (hnd : lay.Nodup) {S : ℕ} (hlay : ∀ i < S + 1, i ∈ lay) :
    ∀ (s : BBB.St) (r : ℕ → ℕ), s.Ok S → r S = 0 →
      ∃ K, (compileS lay S s).Runs (compileS lay S s).start (encT lay r) 0 K ()
        (encT lay (sem s r)) 0
  | .inc x, r, h, _ => inc_reg hnd (hlay x (by have : x < S := h; omega)) r
  | .nop, r, _, _ => nopF_runs _
  | .dec x, r, h, _ => dec_reg hnd (hlay x (by have : x < S := h; omega)) r
  | .clr x, r, h, _ => runs_clrF hnd (hlay x (by have : x < S := h; omega)) r
  | .add x y, r, h, hT => by
    obtain ⟨hx, hy, hxy⟩ := h
    have hxl := hlay x (by omega); have hyl := hlay y (by omega); have hTl := hlay S (by omega)
    rw [← Des.sem_addD hxy (by omega) (by omega) r hT]
    simp only [sem_seq]
    refine runs_seqF (t2 := encT lay (sem (.rep y (.seq (.inc x) (.inc S))) r)) ?_ ?_
    · exact runs_repF hnd hyl _ (fun _ => True)
        (fun r' => sem (.seq (.inc x) (.inc S)) (Function.update r' y (r' y - 1)))
        (fun r' _ _ => ⟨by simp [Function.update_apply, Ne.symm hxy, show y ≠ S by omega], trivial⟩)
        (fun r' _ _ => runs_seqF (inc_reg hnd hxl _) (inc_reg hnd hTl _)) r trivial
    · exact runs_repF hnd hTl _ (fun _ => True)
        (fun r' => sem (.inc y) (Function.update r' S (r' S - 1)))
        (fun r' _ _ => ⟨by simp [Function.update_apply, show S ≠ y by omega], trivial⟩)
        (fun r' _ _ => inc_reg hnd hyl _) _ trivial
  | .mv x y, r, h, _ => by
    obtain ⟨hx, hy, hxy⟩ := h
    rw [← Des.sem_mvD hxy r]
    exact runs_repF hnd (hlay y (by omega)) _ (fun _ => True)
      (fun r' => sem (.inc x) (Function.update r' y (r' y - 1)))
      (fun r' _ _ => ⟨by simp [Function.update_apply, Ne.symm hxy], trivial⟩)
      (fun r' _ _ => inc_reg hnd (hlay x (by omega)) _) r trivial
  | .mv2 x y, r, h, _ => by
    obtain ⟨hx, hy, hxy⟩ := h
    rw [← Des.sem_mv2D hxy r]
    exact runs_repF hnd (hlay y (by omega)) _ (fun _ => True)
      (fun r' => sem (.seq (.inc x) (.inc x)) (Function.update r' y (r' y - 1)))
      (fun r' _ _ => ⟨by simp [Function.update_apply, Ne.symm hxy], trivial⟩)
      (fun r' _ _ => runs_seqF (inc_reg hnd (hlay x (by omega)) _)
        (inc_reg hnd (hlay x (by omega)) _)) r trivial
  | .seq s t, r, h, hT =>
    runs_seqF (compileS_correct hnd hlay s r h.1 hT)
      (compileS_correct hnd hlay t _ h.2 (by rw [sem_hi h.1 r le_rfl]; exact hT))
  | .rep x b, r, h, hT => by
    obtain ⟨hx, hb, hbx⟩ := h
    exact runs_repF hnd (hlay x (by omega)) _ (fun r => r S = 0)
      (fun r' => sem b (Function.update r' x (r' x - 1)))
      (fun r' hP _ => ⟨by rw [sem_frame b _ x hbx]; simp,
        by rw [sem_hi hb _ le_rfl, Function.update_of_ne (by omega)]; exact hP⟩)
      (fun r' hP _ => compileS_correct hnd hlay b _ hb
        (by rw [Function.update_of_ne (by omega)]; exact hP)) r hT
  | .ifz x s t, r, h, hT => by
    obtain ⟨hx, hs, ht⟩ := h
    refine runs_ifF (test_reg hnd (hlay x (by omega)) r) (fun hb => ?_) (fun hb => ?_)
    · rw [show sem (.ifz x s t) r = sem t r by simp at hb; simp [sem_ifz]; omega]
      exact compileS_correct hnd hlay t r ht hT
    · rw [show sem (.ifz x s t) r = sem s r by simp at hb; simp [sem_ifz, hb]]
      exact compileS_correct hnd hlay s r hs hT
  | .ifzD x s t, r, h, hT => by
    obtain ⟨hx, hs, ht, -⟩ := h
    refine runs_ifF (test_reg hnd (hlay x (by omega)) r) (fun hb => ?_) (fun hb => ?_)
    · rw [show sem (.ifzD x s t) r = sem t (Function.update r x 0) by
        simp at hb; simp [sem_ifzD]; omega]
      exact runs_seqF (runs_clrF hnd (hlay x (by omega)) r)
        (compileS_correct hnd hlay t _ ht (by rw [Function.update_of_ne (by omega)]; exact hT))
    · rw [show sem (.ifzD x s t) r = sem s r by simp at hb; simp [sem_ifzD, hb]]
      exact compileS_correct hnd hlay s r hs hT

/-! ## State count -/

def sizeS (lay : List ℕ) (T : ℕ) : BBB.St → ℕ
  | .inc x => lay.idxOf x + 6
  | .nop => 2
  | .dec x => lay.idxOf x + 12
  | .clr x => lay.idxOf x + 15
  | .add x y => ((lay.idxOf y + 15) + ((lay.idxOf x + 6) + (lay.idxOf T + 6))) +
      ((lay.idxOf T + 15) + (lay.idxOf y + 6))
  | .mv x y => (lay.idxOf y + 15) + (lay.idxOf x + 6)
  | .mv2 x y => (lay.idxOf y + 15) + ((lay.idxOf x + 6) + (lay.idxOf x + 6))
  | .seq s t => sizeS lay T s + sizeS lay T t
  | .rep x b => (lay.idxOf x + 15) + sizeS lay T b
  | .ifz x s t => (lay.idxOf x + 8) + (sizeS lay T t + sizeS lay T s)
  | .ifzD x s t => (lay.idxOf x + 8) + (((lay.idxOf x + 15) + sizeS lay T t) + sizeS lay T s)

theorem card_SS (lay : List ℕ) (T : ℕ) : ∀ s : BBB.St, Fintype.card (SS lay T s) = sizeS lay T s
  | .inc _ => by change Fintype.card (Fin _ ⊕ Fin 6) = _; simp [sizeS]
  | .nop => by change Fintype.card (Fin 2) = _; simp [sizeS]
  | .dec _ => by change Fintype.card (Fin _ ⊕ Fin 12) = _; simp [sizeS]
  | .clr _ => by change Fintype.card (Fin _ ⊕ Fin 15) = _; simp [sizeS]
  | .add _ _ => by
    change Fintype.card (((Fin _ ⊕ Fin 15) ⊕ ((Fin _ ⊕ Fin 6) ⊕ (Fin _ ⊕ Fin 6))) ⊕
      ((Fin _ ⊕ Fin 15) ⊕ (Fin _ ⊕ Fin 6))) = _
    simp [sizeS]
  | .mv _ _ => by change Fintype.card ((Fin _ ⊕ Fin 15) ⊕ (Fin _ ⊕ Fin 6)) = _; simp [sizeS]
  | .mv2 _ _ => by
    change Fintype.card ((Fin _ ⊕ Fin 15) ⊕ ((Fin _ ⊕ Fin 6) ⊕ (Fin _ ⊕ Fin 6))) = _
    simp [sizeS]
  | .seq s t => by
    change Fintype.card (SS lay T s ⊕ SS lay T t) = _
    rw [Fintype.card_sum, card_SS lay T s, card_SS lay T t]; rfl
  | .rep _ b => by
    change Fintype.card ((Fin _ ⊕ Fin 15) ⊕ SS lay T b) = _
    rw [Fintype.card_sum, card_SS lay T b]; simp [sizeS]
  | .ifz _ s t => by
    change Fintype.card ((Fin _ ⊕ Fin 8) ⊕ (SS lay T t ⊕ SS lay T s)) = _
    simp only [Fintype.card_sum, card_SS lay T s, card_SS lay T t]; simp [sizeS]
  | .ifzD _ s t => by
    change Fintype.card ((Fin _ ⊕ Fin 8) ⊕ (((Fin _ ⊕ Fin 15) ⊕ SS lay T t) ⊕ SS lay T s)) = _
    simp only [Fintype.card_sum, card_SS lay T s, card_SS lay T t]; simp [sizeS]

end BL
end BBB
