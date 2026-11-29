import BBB.SLMacro2

/-!
# Program trees with an instruction pointer (abstract machine)

This is the abstract layer of the instruction-pointer backend (`notes/ip-backend.md`).
It does not depend on the tape layout or on how registers are reached.

* A program is a binary tree `T`; leaves are register operations and control leaves.
* The **path** (instruction pointer) is a list of bits, root first; cells beyond the end
  of the list read as `false` (leftmost descent).
* One step: descend along the path to a leaf, execute it, update the path:
  * `brk k` (and "advance" = `brk 0`): finish the current leaf and `k` further enclosing
    left subtrees;
  * `cont k`: clear the path back over `k` right steps (restart a loop).
* `comp` compiles the core of the structured language `St` (after `desugar`), and
  `comp_spec` proves: started at the root of `comp s`, wherever it sits in a larger tree,
  the machine reaches "advance past it" with registers `sem s r`, without beeping.
-/

namespace BBB
namespace IPT

open Function St

/-! ## Syntax -/

inductive Lf where
  | inc (x : ℕ) | dnz (x : ℕ) | brk (k : ℕ) | cont (k : ℕ) | beep | halt
  deriving DecidableEq, Repr

inductive T where
  | nil | leaf (l : Lf) | cons (a b : T)
  deriving DecidableEq, Repr

/-- `cons` dropping empty parts. -/
def T.c (a b : T) : T := if a = .nil then b else if b = .nil then a else .cons a b

/-- `while x ≠ 0 do (x := x - 1; b)`. -/
def loopT (x : ℕ) (b : T) : T :=
  if b = .nil then .cons (.leaf (.dnz x)) (.leaf (.cont 1))
  else .cons (.leaf (.dnz x)) (.cons b (.leaf (.cont 2)))

/-- `dnz x`; if `x` was zero run `s`, else run `v` (which starts after the decrement). -/
def branchT (x : ℕ) (v s : T) : T :=
  if s = .nil then .cons (.leaf (.dnz x)) v
  else .cons (.cons (.leaf (.dnz x)) (.cons v (.leaf (.brk 1)))) s

/-- Compiler for the core of `St` (`inc nop dec seq rep ifz ifzD`); other constructors are
removed by `desugar` first. -/
def comp : St → T
  | .inc x => .leaf (.inc x)
  | .nop => .nil
  | .dec x => .cons (.leaf (.dnz x)) (.leaf (.brk 0))
  | .seq s t => T.c (comp s) (comp t)
  | .rep x b => loopT x (comp b)
  | .ifz x s t => branchT x (T.c (.leaf (.inc x)) (comp t)) (comp s)
  | .ifzD x s t => branchT x (T.c (loopT x .nil) (comp t)) (comp s)
  | _ => .nil

/-- Replace `clr add mv mv2` by loops (`S` = temporary register of `add`). -/
def desugar (S : ℕ) : St → St
  | .clr x => .rep x .nop
  | .add x y => .seq (.rep y (.seq (.inc x) (.inc S))) (.rep S (.inc y))
  | .mv x y => .rep y (.inc x)
  | .mv2 x y => .rep y (.seq (.inc x) (.inc x))
  | .seq s t => .seq (desugar S s) (desugar S t)
  | .rep x b => .rep x (desugar S b)
  | .ifz x s t => .ifz x (desugar S s) (desugar S t)
  | .ifzD x s t => .ifzD x (desugar S s) (desugar S t)
  | s => s

/-! ## Paths -/

/-- Descend along a path (root first, `false` beyond its end): the leaf and the bits used. -/
def descend : T → List Bool → Lf × List Bool
  | .nil, _ => (.halt, [])
  | .leaf l, _ => (l, [])
  | .cons a b, [] => ((descend a []).1, false :: (descend a []).2)
  | .cons a b, c :: p =>
      ((descend (if c then b else a) p).1, c :: (descend (if c then b else a) p).2)

/-- `brk` on the reversed path (deepest bit first). -/
def brkR : ℕ → List Bool → Option (List Bool)
  | k, true :: s => brkR k s
  | 0, false :: s => some (true :: s)
  | k + 1, false :: s => brkR k s
  | _, [] => none

def brk (k : ℕ) (p : List Bool) : Option (List Bool) := (brkR k p.reverse).map List.reverse

/-- `cont` on the reversed path. -/
def contR : ℕ → List Bool → List Bool
  | 0, s => s
  | k + 1, false :: s => contR (k + 1) s
  | 1, true :: s => s
  | k + 2, true :: s => contR (k + 1) s
  | _ + 1, [] => []

/-- Drop trailing `false`s (they read the same as the implicit ones). -/
def norm (p : List Bool) : List Bool := (p.reverse.dropWhile (· = false)).reverse

def cont (k : ℕ) (p : List Bool) : List Bool := norm (contR k p.reverse).reverse

theorem brk_true (k : ℕ) (q : List Bool) : brk k (q ++ [true]) = brk k q := by
  simp [brk, brkR]

theorem brk_false0 (q : List Bool) : brk 0 (q ++ [false]) = some (q ++ [true]) := by
  simp [brk, brkR]

theorem brk_false (k : ℕ) (q : List Bool) : brk (k + 1) (q ++ [false]) = brk k q := by
  simp [brk, brkR]

theorem cont_false (k : ℕ) (q : List Bool) : cont (k + 1) (q ++ [false]) = cont (k + 1) q := by
  simp [cont, contR]

theorem cont_true1 (q : List Bool) : cont 1 (q ++ [true]) = norm q := by
  simp [cont, contR, norm]

theorem cont_true (k : ℕ) (q : List Bool) : cont (k + 2) (q ++ [true]) = cont (k + 1) q := by
  simp [cont, contR]

theorem norm_true (q : List Bool) : norm (q ++ [true]) = q ++ [true] := by
  simp [norm]

theorem norm_false (q : List Bool) : norm (q ++ [false]) = norm q := by
  simp [norm]

theorem descend_false : ∀ (t : T) (p : List Bool), descend t (p ++ [false]) = descend t p
  | .nil, _ => by simp [descend]
  | .leaf _, _ => by simp [descend]
  | .cons a b, [] => by simp [descend]
  | .cons a b, c :: p => by
    simp only [List.cons_append, descend]
    rw [descend_false]

theorem norm_eq_append (p : List Bool) : ∃ j, p = norm p ++ List.replicate j false := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨0, rfl⟩
  | append_singleton q b ih =>
    obtain ⟨j, hj⟩ := ih
    cases b
    · refine ⟨j + 1, ?_⟩
      rw [norm_false, List.replicate_succ', ← List.append_assoc, ← hj]
    · exact ⟨0, by rw [norm_true]; simp⟩

theorem descend_rep (t : T) (p : List Bool) :
    ∀ j, descend t (p ++ List.replicate j false) = descend t p
  | 0 => by simp
  | j + 1 => by rw [List.replicate_succ', ← List.append_assoc, descend_false, descend_rep t p j]

theorem descend_norm (t : T) (p : List Bool) : descend t (norm p) = descend t p := by
  obtain ⟨j, hj⟩ := norm_eq_append p
  conv_rhs => rw [hj]
  rw [descend_rep]

/-! ## Subtrees -/

def sub : T → List Bool → Option T
  | t, [] => some t
  | .cons a b, c :: q => sub (if c then b else a) q
  | _, _ :: _ => none

theorem descend_sub : ∀ (t : T) (q p : List Bool) (u : T), sub t q = some u →
    descend t (q ++ p) = ((descend u p).1, q ++ (descend u p).2)
  | t, [], p, u, h => by simp only [sub, Option.some.injEq] at h; subst h; simp
  | .nil, _ :: _, _, _, h => by simp [sub] at h
  | .leaf _, _ :: _, _, _, h => by simp [sub] at h
  | .cons a b, c :: q, p, u, h => by
    simp only [sub] at h
    simp only [List.cons_append, descend, descend_sub _ q p u h]

theorem sub_left : ∀ (t : T) (q : List Bool) (a b : T), sub t q = some (.cons a b) →
    sub t (q ++ [false]) = some a
  | t, [], a, b, h => by simp only [sub, Option.some.injEq] at h; subst h; simp [sub]
  | .nil, _ :: _, _, _, h => by simp [sub] at h
  | .leaf _, _ :: _, _, _, h => by simp [sub] at h
  | .cons a' b', c :: q, a, b, h => by
    simp only [sub] at h; simp only [List.cons_append, sub]; exact sub_left _ q a b h

theorem sub_right : ∀ (t : T) (q : List Bool) (a b : T), sub t q = some (.cons a b) →
    sub t (q ++ [true]) = some b
  | t, [], a, b, h => by simp only [sub, Option.some.injEq] at h; subst h; simp [sub]
  | .nil, _ :: _, _, _, h => by simp [sub] at h
  | .leaf _, _ :: _, _, _, h => by simp [sub] at h
  | .cons a' b', c :: q, a, b, h => by
    simp only [sub] at h; simp only [List.cons_append, sub]; exact sub_right _ q a b h

/-- At a leaf the descent stops with exactly its path. -/
theorem descend_leaf {t : T} {q : List Bool} {l : Lf} (h : sub t q = some (.leaf l)) :
    descend t (norm q) = (l, q) := by
  rw [descend_norm, ← List.append_nil q, descend_sub t q [] _ h]; simp [descend]

/-! ## Steps -/

structure Cfg where
  p : List Bool
  r : Regs

/-- One step; the flag says whether the step was a beep. `none` = halt or stuck. -/
def step (t : T) (c : Cfg) : Option (Cfg × Bool) :=
  match descend t c.p with
  | (.inc x, p) => (brk 0 p).map fun p' => (⟨p', update c.r x (c.r x + 1)⟩, false)
  | (.dnz x, p) =>
    if c.r x = 0 then (brk 1 p).map fun p' => (⟨p', c.r⟩, false)
    else (brk 0 p).map fun p' => (⟨p', update c.r x (c.r x - 1)⟩, false)
  | (.brk k, p) => (brk k p).map fun p' => (⟨p', c.r⟩, false)
  | (.cont k, p) => some (⟨cont k p, c.r⟩, false)
  | (.beep, p) => (brk 0 p).map fun p' => (⟨p', c.r⟩, true)
  | (.halt, _) => none

/-- Reachability by quiet (non-beeping) steps. -/
inductive Reach (t : T) : Cfg → Cfg → Prop
  | refl (c : Cfg) : Reach t c c
  | tail {c c' c'' : Cfg} : IPT.step t c = some (c', false) → Reach t c' c'' → Reach t c c''

theorem Reach.trans {t : T} {a b c : Cfg} (h1 : Reach t a b) (h2 : Reach t b c) :
    Reach t a c := by
  induction h1 with
  | refl => exact h2
  | tail h _ ih => exact .tail h (ih h2)

theorem Reach.single {t : T} {a b : Cfg} (h : step t a = some (b, false)) : Reach t a b :=
  .tail h (.refl b)

/-! ## Correctness of the compiler -/

/-- `u`, placed anywhere, computes `f`: started at its root it reaches "advance past it". -/
def SpecF (f : Regs → Regs) (u : T) : Prop :=
  ∀ (t : T) (q : List Bool) (r : Regs) (q' : List Bool), sub t q = some u → brk 0 q = some q' →
    Reach t ⟨norm q, r⟩ ⟨q', f r⟩

/-- Either empty and the identity, or nonempty and correct. -/
def CS (s : St) (u : T) : Prop :=
  (u = .nil ∧ ∀ r, sem s r = r) ∨ (u ≠ .nil ∧ SpecF (sem s) u)

theorem T.c_nil_left (b : T) : T.c .nil b = b := by simp [T.c]
theorem T.c_nil_right (a : T) : T.c a .nil = a := by unfold T.c; split_ifs <;> simp_all
theorem T.c_cons {a b : T} (ha : a ≠ .nil) (hb : b ≠ .nil) : T.c a b = .cons a b := by
  simp [T.c, ha, hb]

theorem spec_cons {f g : Regs → Regs} {a b : T} (ha : SpecF f a) (hb : SpecF g b) :
    SpecF (g ∘ f) (.cons a b) := by
  intro t q r q' hs hq
  have h1 := ha t (q ++ [false]) r (q ++ [true]) (sub_left t q a b hs) (brk_false0 q)
  have h2 := hb t (q ++ [true]) (f r) q' (sub_right t q a b hs) (by rw [brk_true]; exact hq)
  rw [norm_false] at h1
  rw [norm_true] at h2
  exact h1.trans h2

theorem cs_seq {s s' : St} {a b : T} (ha : CS s a) (hb : CS s' b) :
    CS (.seq s s') (T.c a b) := by
  rcases ha with ⟨rfl, hs⟩ | ⟨ha0, ha⟩
  · rw [T.c_nil_left]
    rcases hb with ⟨rfl, hs'⟩ | ⟨hb0, hb⟩
    · exact .inl ⟨rfl, fun r => by simp [sem_seq, hs, hs']⟩
    · refine .inr ⟨hb0, fun t q r q' h1 h2 => ?_⟩
      simpa [sem_seq, hs] using hb t q r q' h1 h2
  · rcases hb with ⟨rfl, hs'⟩ | ⟨hb0, hb⟩
    · rw [T.c_nil_right]
      refine .inr ⟨ha0, fun t q r q' h1 h2 => ?_⟩
      simpa [sem_seq, hs'] using ha t q r q' h1 h2
    · rw [T.c_cons ha0 hb0]
      exact .inr ⟨by simp, spec_cons ha hb⟩

theorem spec_inc (x : ℕ) : SpecF (sem (.inc x)) (.leaf (.inc x)) := by
  intro t q r q' hs hq
  refine .single ?_
  simp [step, descend_leaf hs, hq, sem]

/-- Step at a `dnz` leaf. -/
theorem step_dnz {t : T} {q : List Bool} {x : ℕ} (hs : sub t q = some (.leaf (.dnz x)))
    (r : Regs) : step t ⟨norm q, r⟩ =
      if r x = 0 then (brk 1 q).map fun p' => (⟨p', r⟩, false)
      else (brk 0 q).map fun p' => (⟨p', update r x (r x - 1)⟩, false) := by
  simp only [step, descend_leaf hs]

theorem spec_dec (x : ℕ) : SpecF (sem (.dec x)) (.cons (.leaf (.dnz x)) (.leaf (.brk 0))) := by
  intro t q r q' hs hq
  have hl := sub_left t q _ _ hs
  have hr := sub_right t q _ _ hs
  have hd := step_dnz hl r
  rw [norm_false] at hd
  by_cases h0 : r x = 0
  · rw [if_pos h0, brk_false, hq] at hd
    refine .single ?_
    rw [hd]; simp [sem, h0]
  · rw [if_neg h0, brk_false0, Option.map_some] at hd
    refine .tail hd (.single ?_)
    have hdl := descend_leaf hr
    rw [norm_true] at hdl
    simp [step, hdl, brk_true, hq, sem]

/-- Step at a `cont` leaf. -/
theorem step_cont {t : T} {q : List Bool} {k : ℕ} (hs : sub t q = some (.leaf (.cont k)))
    (r : Regs) : step t ⟨norm q, r⟩ = some (⟨cont k q, r⟩, false) := by
  simp only [step, descend_leaf hs]

theorem spec_loop {x : ℕ} {b : St} {u : T} (hb : CS b u) (hW : ¬ b.W x) :
    SpecF (sem (.rep x b)) (loopT x u) := by
  intro t q r q' hs hq
  -- the loop body as a function
  set F : Regs → Regs := fun r' => sem b (update r' x (r' x - 1)) with hF
  show Reach t ⟨norm q, r⟩ ⟨q', F^[r x] r⟩
  have hl : sub t (q ++ [false]) = some (.leaf (.dnz x)) := by
    unfold loopT at hs; split_ifs at hs <;> exact sub_left t q _ _ hs
  -- one turn of the loop: from the start with `x ≠ 0` back to the start
  have turn : ∀ r : Regs, r x ≠ 0 → Reach t ⟨norm q, r⟩ ⟨norm q, F r⟩ := by
    intro r h0
    have hd := step_dnz hl r
    rw [norm_false, if_neg h0, brk_false0, Option.map_some] at hd
    rcases hb with ⟨rfl, hid⟩ | ⟨hu0, hu⟩
    · have hr : sub t (q ++ [true]) = some (.leaf (.cont 1)) := by
        unfold loopT at hs; rw [if_pos rfl] at hs; exact sub_right t q _ _ hs
      have hc := step_cont hr (update r x (r x - 1))
      rw [norm_true, cont_true1] at hc
      refine .tail hd (.single ?_)
      rw [hc, hF]; simp only [hid]
    · have hs' : sub t q = some (.cons (.leaf (.dnz x)) (.cons u (.leaf (.cont 2)))) := by
        unfold loopT at hs; rwa [if_neg hu0] at hs
      have hr := sub_right t q _ _ hs'
      have hbody := hu t (q ++ [true] ++ [false]) (update r x (r x - 1)) (q ++ [true] ++ [true])
        (sub_left t _ _ _ hr) (brk_false0 _)
      rw [norm_false, norm_true] at hbody
      have hc := step_cont (sub_right t _ _ _ hr) (sem b (update r x (r x - 1)))
      rw [norm_true, show q ++ [true] ++ [true] = (q ++ [true]) ++ [true] from rfl, cont_true,
        cont_true1] at hc
      exact .tail hd (hbody.trans (.single hc))
  -- exit: `x = 0`
  have exit : ∀ r : Regs, r x = 0 → Reach t ⟨norm q, r⟩ ⟨q', r⟩ := by
    intro r h0
    have hd := step_dnz hl r
    rw [norm_false, if_pos h0, brk_false, hq, Option.map_some] at hd
    exact .single hd
  -- `F` lowers `x` by one
  have hFx : ∀ r : Regs, F r x = r x - 1 := by
    intro r
    rcases hb with ⟨_, hid⟩ | ⟨_, _⟩
    · simp [hF, hid]
    · simp [hF, sem_frame b _ x hW]
  suffices ∀ n (r : Regs), r x = n → Reach t ⟨norm q, r⟩ ⟨q', F^[n] r⟩ from this _ r rfl
  intro n
  induction n with
  | zero => intro r h; exact exit r h
  | succ n ih =>
    intro r h
    rw [Function.iterate_succ_apply]
    exact (turn r (by omega)).trans (ih (F r) (by rw [hFx, h]; rfl))

end IPT
end BBB
