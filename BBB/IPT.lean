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
  /-- End of a round: the machine leaves the body with this bit (see `IPTM`). -/
  | exit (b : Bool)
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
  | .cons a _, [] => ((descend a []).1, false :: (descend a []).2)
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

/-- `contR` drops a prefix of the reversed path. -/
theorem contR_drop : ∀ (k : ℕ) (l : List Bool), ∃ m, contR k l = l.drop m
  | 0, l => ⟨0, by simp [contR]⟩
  | _ + 1, [] => ⟨0, by simp [contR]⟩
  | k + 1, false :: s => by
    obtain ⟨m, hm⟩ := contR_drop (k + 1) s; exact ⟨m + 1, by simp [contR, hm]⟩
  | 0 + 1, true :: s => ⟨1, by simp [contR]⟩
  | k + 1 + 1, true :: s => by
    obtain ⟨m, hm⟩ := contR_drop (k + 1) s; exact ⟨m + 1, by simp [contR, hm]⟩

/-- Drop trailing `false`s (they read the same as the implicit ones). -/
def norm (p : List Bool) : List Bool := (p.reverse.dropWhile (· = false)).reverse

def cont (k : ℕ) (p : List Bool) : List Bool := norm (contR k p.reverse).reverse

theorem brk_true (k : ℕ) (q : List Bool) : brk k (q ++ [true]) = brk k q := by
  simp [brk, brkR]

theorem brk_false0 (q : List Bool) : brk 0 (q ++ [false]) = some (q ++ [true]) := by
  simp [brk, brkR]

theorem brk_false (k : ℕ) (q : List Bool) : brk (k + 1) (q ++ [false]) = brk k q := by
  simp [brk, brkR]

/-- `brk` only shortens the path (and ends it with a `1`). -/
theorem brk_length : ∀ (k : ℕ) (p p' : List Bool), brk k p = some p' →
    ∃ j, p.length = p'.length + j := by
  intro k p
  induction p using List.reverseRecOn generalizing k with
  | nil => intro p' h; simp [brk, brkR] at h
  | append_singleton p0 b ih =>
    intro p' h
    cases b with
    | true =>
      rw [brk_true] at h; obtain ⟨j, hj⟩ := ih k p' h; exact ⟨j + 1, by simp; omega⟩
    | false =>
      cases k with
      | zero => rw [brk_false0, Option.some.injEq] at h; subst h; exact ⟨0, by simp⟩
      | succ k => rw [brk_false] at h; obtain ⟨j, hj⟩ := ih k p' h; exact ⟨j + 1, by simp; omega⟩

theorem brk_ones (k : ℕ) (q : List Bool) : ∀ c, brk k (q ++ List.replicate c true) = brk k q
  | 0 => by simp
  | c + 1 => by rw [List.replicate_succ', ← List.append_assoc, brk_true, brk_ones k q c]

/-- `brk` keeps a prefix and appends a `1`. -/
theorem brk_shape : ∀ (k : ℕ) (p p' : List Bool), brk k p = some p' →
    ∃ m, p' = p.take m ++ [true] := by
  intro k p
  induction p using List.reverseRecOn generalizing k with
  | nil => intro p' h; simp [brk, brkR] at h
  | append_singleton p0 b ih =>
    intro p' h
    cases b with
    | true =>
      rw [brk_true] at h
      obtain ⟨m, hm⟩ := ih k p' h
      refine ⟨min m p0.length, ?_⟩
      rw [hm, List.take_append_of_le_length (by omega)]
      simp [List.take_take]
    | false =>
      cases k with
      | zero =>
        rw [brk_false0, Option.some.injEq] at h
        exact ⟨p0.length, by rw [← h]; simp⟩
      | succ k =>
        rw [brk_false] at h
        obtain ⟨m, hm⟩ := ih k p' h
        refine ⟨min m p0.length, ?_⟩
        rw [hm, List.take_append_of_le_length (by omega)]
        simp [List.take_take]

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

/-- Descending along a descent path reproduces it. -/
theorem descend_idem : ∀ (t : T) (p : List Bool), descend t (descend t p).2 = descend t p
  | .nil, _ => by simp [descend]
  | .leaf _, _ => by simp [descend]
  | .cons a b, [] => by simp only [descend]; simp [descend_idem a []]
  | .cons a b, c :: p => by
    simp only [descend]
    cases c <;> simp [descend_idem]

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
  | (.exit _, _) => none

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
  · rw [ite_eq_left h0, brk_false, hq] at hd
    refine .single ?_
    rw [hd]; simp [sem, h0]
  · rw [ite_eq_right h0, brk_false0, Option.map_some] at hd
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
    rw [norm_false, ite_eq_right h0, brk_false0, Option.map_some] at hd
    rcases hb with ⟨rfl, hid⟩ | ⟨hu0, hu⟩
    · have hr : sub t (q ++ [true]) = some (.leaf (.cont 1)) := by
        unfold loopT at hs; rw [ite_eq_left rfl] at hs; exact sub_right t q _ _ hs
      have hc := step_cont hr (update r x (r x - 1))
      rw [norm_true, cont_true1] at hc
      refine .tail hd (.single ?_)
      rw [hc, hF]; simp only [hid]
    · have hs' : sub t q = some (.cons (.leaf (.dnz x)) (.cons u (.leaf (.cont 2)))) := by
        unfold loopT at hs; rwa [ite_eq_right hu0] at hs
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
    rw [norm_false, ite_eq_left h0, brk_false, hq, Option.map_some] at hd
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

theorem SpecF.congr {f g : Regs → Regs} {u : T} (h : SpecF f u) (hfg : ∀ r, f r = g r) :
    SpecF g u := by
  intro t q r q' h1 h2; rw [← hfg]; exact h t q r q' h1 h2

/-- Step at a `brk` leaf. -/
theorem step_brk {t : T} {q : List Bool} {k : ℕ} (hs : sub t q = some (.leaf (.brk k)))
    (r : Regs) : step t ⟨norm q, r⟩ = (brk k q).map fun p' => (⟨p', r⟩, false) := by
  simp only [step, descend_leaf hs]

theorem loopT_ne (x : ℕ) (b : T) : loopT x b ≠ .nil := by
  unfold loopT; split_ifs <;> simp

theorem branchT_ne (x : ℕ) (v s : T) : branchT x v s ≠ .nil := by
  unfold branchT; split_ifs <;> simp

theorem T.c_ne_left {a : T} (b : T) (ha : a ≠ .nil) : T.c a b ≠ .nil := by
  unfold T.c; split_ifs <;> simp_all

theorem CS.spec {s : St} {u : T} (h : CS s u) (hu : u ≠ .nil) : SpecF (sem s) u := by
  rcases h with ⟨rfl, _⟩ | ⟨_, h⟩
  · exact absurd rfl hu
  · exact h

/-- Branch: `dnz x`; zero ⇒ `S`, nonzero ⇒ `V` (after the decrement). -/
theorem spec_branch {x : ℕ} {V S : Regs → Regs} {v su : T} (hv : SpecF V v)
    (hs : (su = .nil ∧ ∀ r, S r = r) ∨ (su ≠ .nil ∧ SpecF S su)) :
    SpecF (fun r => if r x = 0 then S r else V (update r x (r x - 1))) (branchT x v su) := by
  intro t q r q' hsub hq
  rcases hs with ⟨rfl, hid⟩ | ⟨hs0, hs⟩
  · rw [branchT, ite_eq_left rfl] at hsub
    have hd := step_dnz (sub_left t q _ _ hsub) r
    rw [norm_false] at hd
    by_cases h0 : r x = 0
    · rw [ite_eq_left h0, brk_false, hq, Option.map_some] at hd
      simp only [ite_eq_left h0, hid]
      exact .single hd
    · rw [ite_eq_right h0, brk_false0, Option.map_some] at hd
      simp only [ite_eq_right h0]
      have h2 := hv t (q ++ [true]) (update r x (r x - 1)) q' (sub_right t q _ _ hsub)
        (by rw [brk_true]; exact hq)
      rw [norm_true] at h2
      exact .tail hd h2
  · rw [branchT, ite_eq_right hs0] at hsub
    have hin := sub_left t q _ _ hsub
    have hd := step_dnz (sub_left t _ _ _ hin) r
    rw [norm_false, norm_false] at hd
    by_cases h0 : r x = 0
    · rw [ite_eq_left h0, brk_false, brk_false0, Option.map_some] at hd
      simp only [ite_eq_left h0]
      have h2 := hs t (q ++ [true]) r q' (sub_right t q _ _ hsub) (by rw [brk_true]; exact hq)
      rw [norm_true] at h2
      exact .tail hd h2
    · rw [ite_eq_right h0, brk_false0, Option.map_some] at hd
      simp only [ite_eq_right h0]
      have hU := sub_right t _ _ _ hin
      have h2 := hv t (q ++ [false] ++ [true] ++ [false]) (update r x (r x - 1))
        (q ++ [false] ++ [true] ++ [true]) (sub_left t _ _ _ hU) (brk_false0 _)
      rw [norm_false, norm_true] at h2
      have h3 := step_brk (sub_right t _ _ _ hU) (V (update r x (r x - 1)))
      rw [norm_true, brk_true, brk_true, brk_false, hq, Option.map_some] at h3
      exact .tail hd (h2.trans (.single h3))

/-- Clearing by the empty loop. -/
theorem sem_rep_nop (x : ℕ) (r : Regs) : sem (.rep x .nop) r = update r x 0 := by
  have key : ∀ n (r : Regs), r x = n →
      (fun r' : Regs => sem .nop (update r' x (r' x - 1)))^[n] r = update r x 0 := by
    intro n
    induction n with
    | zero => intro r h; funext z; by_cases hz : z = x <;> simp [hz, h]
    | succ n ih =>
      intro r h
      rw [Function.iterate_succ_apply, ih _ (by simp [h])]
      simp
  exact key _ r rfl

/-- Programs on which the compiler is correct: the core constructors, loops whose body does
not write the loop register. -/
def Good : St → Prop
  | .inc _ => True
  | .nop => True
  | .dec _ => True
  | .seq s t => Good s ∧ Good t
  | .rep x b => ¬ b.W x ∧ Good b
  | .ifz _ s t => Good s ∧ Good t
  | .ifzD _ s t => Good s ∧ Good t
  | _ => False

/-- **Correctness of the tree compiler.** -/
theorem comp_cs : ∀ s : St, Good s → CS s (comp s)
  | .inc x, _ => .inr ⟨by simp [comp], spec_inc x⟩
  | .nop, _ => .inl ⟨rfl, fun _ => rfl⟩
  | .dec x, _ => .inr ⟨by simp [comp], spec_dec x⟩
  | .seq s t, ⟨hs, ht⟩ => cs_seq (comp_cs s hs) (comp_cs t ht)
  | .rep x b, ⟨hW, hb⟩ => .inr ⟨loopT_ne _ _, spec_loop (comp_cs b hb) hW⟩
  | .ifz x s t, ⟨hs, ht⟩ => by
    have hv := (cs_seq (s := .inc x) (.inr ⟨by simp, spec_inc x⟩) (comp_cs t ht)).spec
      (T.c_ne_left _ (by simp))
    refine .inr ⟨branchT_ne _ _ _, (spec_branch hv (comp_cs s hs)).congr fun r => ?_⟩
    simp only [sem]
    split_ifs with h
    · rfl
    · congr 1; funext z; simp only [update_apply]; split_ifs <;> subst_vars <;> omega
  | .ifzD x s t, ⟨hs, ht⟩ => by
    have hl : CS (.rep x .nop) (loopT x .nil) :=
      .inr ⟨loopT_ne _ _, spec_loop (.inl ⟨rfl, fun _ => rfl⟩) (by simp [St.W])⟩
    have hv := (cs_seq hl (comp_cs t ht)).spec (T.c_ne_left _ (loopT_ne _ _))
    refine .inr ⟨branchT_ne _ _ _, (spec_branch hv (comp_cs s hs)).congr fun r => ?_⟩
    simp only [sem_seq, sem_rep_nop]
    simp only [sem]
    split_ifs with h
    · rfl
    · simp
  | .clr _, h => h.elim
  | .add _ _, h => h.elim
  | .mv _ _, h => h.elim
  | .mv2 _ _, h => h.elim

/-! ## Desugaring -/

theorem W_lt {S : ℕ} : ∀ {s : St} {z : ℕ}, s.Ok S → s.W z → z < S
  | .inc _, _, h, hw => by simp only [St.W, St.Ok] at *; omega
  | .nop, _, _, hw => hw.elim
  | .dec _, _, h, hw => by simp only [St.W, St.Ok] at *; omega
  | .clr _, _, h, hw => by simp only [St.W, St.Ok] at *; omega
  | .add _ _, _, h, hw => by simp only [St.W, St.Ok] at *; omega
  | .mv _ _, _, h, hw => by simp only [St.W, St.Ok] at *; omega
  | .mv2 _ _, _, h, hw => by simp only [St.W, St.Ok] at *; omega
  | .seq s t, _, ⟨hs, ht⟩, hw => hw.elim (W_lt hs) (W_lt ht)
  | .rep _ b, _, ⟨hx, hb, _⟩, hw => hw.elim (fun h => h ▸ hx) (W_lt hb)
  | .ifz _ s t, _, ⟨hx, hs, ht⟩, hw => hw.elim (fun h => h ▸ hx) fun h => h.elim (W_lt hs) (W_lt ht)
  | .ifzD _ s t, _, ⟨hx, hs, ht, _⟩, hw =>
    hw.elim (fun h => h ▸ hx) fun h => h.elim (W_lt hs) (W_lt ht)

theorem W_desugar (S : ℕ) : ∀ {s : St} {z : ℕ}, (desugar S s).W z → s.W z ∨ z = S
  | .inc _, _, hw => .inl hw
  | .nop, _, hw => .inl hw
  | .dec _, _, hw => .inl hw
  | .clr _, _, hw => by simp only [desugar, St.W] at hw; exact .inl (by simpa [St.W] using hw)
  | .add _ _, _, hw => by simp only [desugar, St.W] at hw ⊢; omega
  | .mv _ _, _, hw => by simp only [desugar, St.W] at hw ⊢; omega
  | .mv2 _ _, _, hw => by simp only [desugar, St.W] at hw ⊢; omega
  | .seq s t, _, hw => by
    simp only [desugar, St.W] at hw ⊢
    rcases hw with h | h
    · rcases W_desugar S h with h | h <;> simp [h]
    · rcases W_desugar S h with h | h <;> simp [h]
  | .rep _ b, _, hw => by
    simp only [desugar, St.W] at hw ⊢
    rcases hw with h | h
    · simp [h]
    · rcases W_desugar S h with h | h <;> simp [h]
  | .ifz _ s t, _, hw => by
    simp only [desugar, St.W] at hw ⊢
    rcases hw with h | h | h
    · simp [h]
    · rcases W_desugar S h with h | h <;> simp [h]
    · rcases W_desugar S h with h | h <;> simp [h]
  | .ifzD _ s t, _, hw => by
    simp only [desugar, St.W] at hw ⊢
    rcases hw with h | h | h
    · simp [h]
    · rcases W_desugar S h with h | h <;> simp [h]
    · rcases W_desugar S h with h | h <;> simp [h]

theorem good_desugar (S : ℕ) : ∀ s : St, s.Ok S → Good (desugar S s)
  | .inc _, _ => trivial
  | .nop, _ => trivial
  | .dec _, _ => trivial
  | .clr _, _ => ⟨by simp [St.W], trivial⟩
  | .add x y, ⟨_, hy, hxy⟩ => ⟨⟨by simp only [St.W]; omega, trivial, trivial⟩,
      ⟨by simp only [St.W]; omega, trivial⟩⟩
  | .mv x y, ⟨_, _, hxy⟩ => ⟨by simp only [St.W]; omega, trivial⟩
  | .mv2 x y, ⟨_, _, hxy⟩ => ⟨by simp only [St.W]; omega, trivial, trivial⟩
  | .seq s t, ⟨hs, ht⟩ => ⟨good_desugar S s hs, good_desugar S t ht⟩
  | .rep x b, ⟨hx, hb, hW⟩ => ⟨fun h => (W_desugar S h).elim hW (by omega), good_desugar S b hb⟩
  | .ifz _ s t, ⟨_, hs, ht⟩ => ⟨good_desugar S s hs, good_desugar S t ht⟩
  | .ifzD _ s t, ⟨_, hs, ht, _⟩ => ⟨good_desugar S s hs, good_desugar S t ht⟩

/-- `rep y (inc x; inc S)`: move `y` into both `x` and `S`. -/
theorem iter_add2 {x y S : ℕ} (hxy : x ≠ y) (hyS : y ≠ S) (hxS : x ≠ S) : ∀ n (r : Regs), r y = n →
    (fun r' : Regs => sem (.seq (.inc x) (.inc S)) (update r' y (r' y - 1)))^[n] r =
      update (update (update r y 0) x (r x + n)) S (r S + n) := by
  intro n
  induction n with
  | zero => intro r h; funext z; simp only [update_apply, Function.iterate_zero, id]; split_ifs <;> subst_vars <;> omega
  | succ n ih =>
    intro r h
    rw [Function.iterate_succ_apply, ih _ (by simp only [sem_seq, sem_inc, update_apply]; split_ifs <;> subst_vars <;> omega)]
    funext z; simp only [sem_seq, sem_inc, update_apply]; split_ifs <;> subst_vars <;> omega

/-- `rep y (inc x)` and `rep y (inc x; inc x)`. -/
theorem iter_mv {x y : ℕ} (c : ℕ) (b : St) (hb : ∀ r : Regs, sem b r = update r x (r x + c))
    (hxy : x ≠ y) : ∀ n (r : Regs), r y = n →
    (fun r' : Regs => sem b (update r' y (r' y - 1)))^[n] r = update (update r y 0) x (r x + c * n) := by
  intro n
  induction n with
  | zero => intro r h; funext z; simp only [update_apply, Function.iterate_zero, id]; split_ifs <;> subst_vars <;> simp_all
  | succ n ih =>
    intro r h
    rw [Function.iterate_succ_apply, ih _ (by rw [hb]; simp only [update_apply]; split_ifs <;> subst_vars <;> omega)]
    funext z; rw [hb]; simp only [update_apply]; split_ifs <;> subst_vars <;> first | omega | (rw [Nat.mul_succ]; omega)

theorem sem_desugar (S : ℕ) : ∀ s : St, s.Ok S → ∀ r : Regs, r S = 0 → sem (desugar S s) r = sem s r
  | .inc _, _, _, _ => rfl
  | .nop, _, _, _ => rfl
  | .dec _, _, _, _ => rfl
  | .clr x, _, r, _ => by simp only [desugar, sem_rep_nop, sem_clr]
  | .add x y, ⟨hx, hy, hxy⟩, r, h0 => by
    simp only [desugar, sem_seq]
    have h1 : sem (.rep y (.seq (.inc x) (.inc S))) r =
        update (update (update r y 0) x (r x + r y)) S (r S + r y) :=
      iter_add2 hxy (by omega) (by omega) _ r rfl
    have h2 := iter_mv 1 (.inc y) (fun r => rfl) (show y ≠ S by omega)
      (r S + r y) (update (update (update r y 0) x (r x + r y)) S (r S + r y)) (by simp)
    rw [h1]
    show (fun r' : Regs => sem (.inc y) (update r' S (r' S - 1)))^[_] _ = _
    rw [show (update (update (update r y 0) x (r x + r y)) S (r S + r y)) S = r S + r y by simp, h2]
    funext z; simp only [sem_add, update_apply]; split_ifs <;> subst_vars <;> omega
  | .mv x y, ⟨_, _, hxy⟩, r, _ => by
    simp only [desugar, sem_mv]
    rw [show sem (.rep y (.inc x)) r = _ from iter_mv 1 (.inc x) (fun r => rfl) hxy _ r rfl]
    simp
  | .mv2 x y, ⟨_, _, hxy⟩, r, _ => by
    simp only [desugar, sem_mv2]
    rw [show sem (.rep y (.seq (.inc x) (.inc x))) r = _ from
      iter_mv 2 (.seq (.inc x) (.inc x)) (fun r => by simp only [sem_seq, sem_inc]; simp) hxy _ r rfl]
  | .seq s t, ⟨hs, ht⟩, r, h0 => by
    simp only [desugar, sem_seq]
    rw [sem_desugar S s hs r h0, sem_desugar S t ht _ (by rw [sem_frame s r S (fun h => by have := W_lt hs h; omega), h0])]
  | .rep x b, ⟨hx, hb, hW⟩, r, h0 => by
    simp only [desugar, sem]
    generalize r x = n
    induction n generalizing r with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        sem_desugar S b hb _ (by rw [update_of_ne (by omega), h0])]
      exact ih _ (by rw [sem_frame b _ S (fun h => by have := W_lt hb h; omega),
        update_of_ne (by omega), h0])
  | .ifz x s t, ⟨_, hs, ht⟩, r, h0 => by
    simp only [desugar, sem]
    split_ifs
    · exact sem_desugar S s hs r h0
    · exact sem_desugar S t ht r h0
  | .ifzD x s t, ⟨hx, hs, ht, _⟩, r, h0 => by
    simp only [desugar, sem]
    split_ifs
    · exact sem_desugar S s hs r h0
    · exact sem_desugar S t ht _ (by rw [update_of_ne (by omega), h0])

/-- **The compiler on full `St`**: `comp (desugar S s)` placed anywhere computes `sem s`
(for well-formed `s` and a clear temporary register `S`). -/
theorem compile_correct {S : ℕ} {s : St} (hs : s.Ok S) :
    (comp (desugar S s) = .nil ∧ ∀ r, r S = 0 → sem s r = r) ∨
    (comp (desugar S s) ≠ .nil ∧ ∀ (t : T) (q : List Bool) (r : Regs) (q' : List Bool),
      sub t q = some (comp (desugar S s)) → brk 0 q = some q' → r S = 0 →
      Reach t ⟨norm q, r⟩ ⟨q', sem s r⟩) := by
  rcases comp_cs _ (good_desugar S s hs) with ⟨h, hid⟩ | ⟨h, hsp⟩
  · exact .inl ⟨h, fun r h0 => by rw [← sem_desugar S s hs r h0, hid]⟩
  · exact .inr ⟨h, fun t q r q' h1 h2 h0 => by
      rw [← sem_desugar S s hs r h0]; exact hsp t q r q' h1 h2⟩

/-! ## Right association of sequences (saves a state in the shared DAG) -/

/-- Append to a right-nested sequence. -/
def app : St → St → St
  | .seq a b, c => .seq a (app b c)
  | a, c => .seq a c

/-- Right-associate all sequences. -/
def rassoc : St → St
  | .seq s t => app (rassoc s) (rassoc t)
  | .rep x b => .rep x (rassoc b)
  | .ifz x s t => .ifz x (rassoc s) (rassoc t)
  | .ifzD x s t => .ifzD x (rassoc s) (rassoc t)
  | s => s

theorem W_app : ∀ (a c : St) (z : ℕ), (app a c).W z ↔ a.W z ∨ c.W z
  | .seq a b, c, z => by simp only [app, St.W, W_app b c z, or_assoc]
  | .inc _, _, _ => Iff.rfl
  | .nop, _, _ => Iff.rfl
  | .dec _, _, _ => Iff.rfl
  | .clr _, _, _ => Iff.rfl
  | .add _ _, _, _ => Iff.rfl
  | .mv _ _, _, _ => Iff.rfl
  | .mv2 _ _, _, _ => Iff.rfl
  | .rep _ _, _, _ => Iff.rfl
  | .ifz _ _ _, _, _ => Iff.rfl
  | .ifzD _ _ _, _, _ => Iff.rfl

theorem W_rassoc : ∀ (s : St) (z : ℕ), (rassoc s).W z ↔ s.W z
  | .seq s t, z => by simp only [rassoc, W_app, St.W, W_rassoc s z, W_rassoc t z]
  | .rep x b, z => by simp only [rassoc, St.W, W_rassoc b z]
  | .ifz x s t, z => by simp only [rassoc, St.W, W_rassoc s z, W_rassoc t z]
  | .ifzD x s t, z => by simp only [rassoc, St.W, W_rassoc s z, W_rassoc t z]
  | .inc _, _ => Iff.rfl
  | .nop, _ => Iff.rfl
  | .dec _, _ => Iff.rfl
  | .clr _, _ => Iff.rfl
  | .add _ _, _ => Iff.rfl
  | .mv _ _, _ => Iff.rfl
  | .mv2 _ _, _ => Iff.rfl

theorem Ok_app {S : ℕ} : ∀ {a c : St}, a.Ok S → c.Ok S → (app a c).Ok S
  | .seq a b, c, ⟨ha, hb⟩, hc => ⟨ha, Ok_app hb hc⟩
  | .inc _, _, ha, hc => ⟨ha, hc⟩
  | .nop, _, ha, hc => ⟨ha, hc⟩
  | .dec _, _, ha, hc => ⟨ha, hc⟩
  | .clr _, _, ha, hc => ⟨ha, hc⟩
  | .add _ _, _, ha, hc => ⟨ha, hc⟩
  | .mv _ _, _, ha, hc => ⟨ha, hc⟩
  | .mv2 _ _, _, ha, hc => ⟨ha, hc⟩
  | .rep _ _, _, ha, hc => ⟨ha, hc⟩
  | .ifz _ _ _, _, ha, hc => ⟨ha, hc⟩
  | .ifzD _ _ _, _, ha, hc => ⟨ha, hc⟩

theorem Ok_rassoc {S : ℕ} : ∀ {s : St}, s.Ok S → (rassoc s).Ok S
  | .seq s t, ⟨hs, ht⟩ => Ok_app (Ok_rassoc hs) (Ok_rassoc ht)
  | .rep x b, ⟨hx, hb, hW⟩ => ⟨hx, Ok_rassoc hb, by rwa [W_rassoc]⟩
  | .ifz x s t, ⟨hx, hs, ht⟩ => ⟨hx, Ok_rassoc hs, Ok_rassoc ht⟩
  | .ifzD x s t, ⟨hx, hs, ht, hW⟩ => ⟨hx, Ok_rassoc hs, Ok_rassoc ht, by rwa [W_rassoc]⟩
  | .inc _, h => h
  | .nop, h => h
  | .dec _, h => h
  | .clr _, h => h
  | .add _ _, h => h
  | .mv _ _, h => h
  | .mv2 _ _, h => h

theorem sem_app : ∀ (a c : St) (r : Regs), sem (app a c) r = sem c (sem a r)
  | .seq a b, c, r => by simp only [app, sem_seq, sem_app b c]
  | .inc _, _, _ => rfl
  | .nop, _, _ => rfl
  | .dec _, _, _ => rfl
  | .clr _, _, _ => rfl
  | .add _ _, _, _ => rfl
  | .mv _ _, _, _ => rfl
  | .mv2 _ _, _, _ => rfl
  | .rep _ _, _, _ => rfl
  | .ifz _ _ _, _, _ => rfl
  | .ifzD _ _ _, _, _ => rfl

theorem sem_rassoc : ∀ s : St, sem (rassoc s) = sem s
  | .seq s t => by funext r; simp only [rassoc, sem_app, sem_seq, sem_rassoc s, sem_rassoc t]
  | .rep x b => by funext r; simp only [rassoc, sem, sem_rassoc b]
  | .ifz x s t => by funext r; simp only [rassoc, sem, sem_rassoc s, sem_rassoc t]
  | .ifzD x s t => by funext r; simp only [rassoc, sem, sem_rassoc s, sem_rassoc t]
  | .inc _ => rfl
  | .nop => rfl
  | .dec _ => rfl
  | .clr _ => rfl
  | .add _ _ => rfl
  | .mv _ _ => rfl
  | .mv2 _ _ => rfl

/-- The pipeline used by the backend. -/
def compile (S : ℕ) (s : St) : T := comp (desugar S (rassoc s))

/-- **Correctness of `compile`.** -/
theorem compile_correct' {S : ℕ} {s : St} (hs : s.Ok S) :
    (compile S s = .nil ∧ ∀ r, r S = 0 → sem s r = r) ∨
    (compile S s ≠ .nil ∧ ∀ (t : T) (q : List Bool) (r : Regs) (q' : List Bool),
      sub t q = some (compile S s) → brk 0 q = some q' → r S = 0 →
      Reach t ⟨norm q, r⟩ ⟨q', sem s r⟩) := by
  have h := compile_correct (Ok_rassoc hs)
  rw [sem_rassoc] at h
  exact h

/-! ## Valid paths (positions of subtrees) -/

def Valid (t : T) (p : List Bool) : Prop := ∃ u, sub t p = some u

theorem Valid.prefix : ∀ {t : T} {q s : List Bool}, Valid t (q ++ s) → Valid t q
  | t, [], _, _ => ⟨t, rfl⟩
  | .nil, _ :: _, _, ⟨_, h⟩ => by simp [sub] at h
  | .leaf _, _ :: _, _, ⟨_, h⟩ => by simp [sub] at h
  | .cons a b, c :: q, s, ⟨u, h⟩ => by
    simp only [List.cons_append, sub] at h
    obtain ⟨v, hv⟩ := Valid.prefix (t := if c then b else a) ⟨u, h⟩
    exact ⟨v, by simp only [sub]; exact hv⟩

theorem descend_nil_zeros : ∀ u : T, ∃ m, (descend u []).2 = List.replicate m false
  | .nil => ⟨0, by simp [descend]⟩
  | .leaf _ => ⟨0, by simp [descend]⟩
  | .cons a _ => by
    obtain ⟨m, hm⟩ := descend_nil_zeros a
    exact ⟨m + 1, by simp [descend, hm, List.replicate_succ]⟩

theorem descend_valid {t : T} {p : List Bool} (h : Valid t p) :
    ∃ m, (descend t p).2 = p ++ List.replicate m false := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨m, hm⟩ := descend_nil_zeros u
  refine ⟨m, ?_⟩
  have := descend_sub t p [] u hu
  rw [List.append_nil] at this
  rw [this, hm]

/-- The descent path is the position of its leaf (or of an empty tree, read as `halt`). -/
theorem sub_descend : ∀ (t : T) (p : List Bool),
    sub t (descend t p).2 = some (.leaf (descend t p).1) ∨
      (sub t (descend t p).2 = some .nil ∧ (descend t p).1 = .halt)
  | .nil, _ => .inr ⟨by simp [descend, sub], by simp [descend]⟩
  | .leaf _, _ => .inl (by simp [descend, sub])
  | .cons a b, [] => by
    have := sub_descend a []
    simpa [descend, sub] using this
  | .cons a b, c :: p => by
    have := sub_descend (if c then b else a) p
    simpa [descend, sub] using this

theorem sub_snoc : ∀ (t : T) (q : List Bool) (c : Bool) (u : T), sub t (q ++ [c]) = some u →
    ∃ a b, sub t q = some (.cons a b) ∧ u = (if c then b else a)
  | .nil, [], _, _, h => by simp [sub] at h
  | .leaf _, [], _, _, h => by simp [sub] at h
  | .cons a b, [], c, u, h => by
    simp only [List.nil_append, sub, Option.some.injEq] at h
    exact ⟨a, b, rfl, h.symm⟩
  | .nil, _ :: _, _, _, h => by simp [sub] at h
  | .leaf _, _ :: _, _, _, h => by simp [sub] at h
  | .cons a b, d :: q, c, u, h => by
    simp only [List.cons_append, sub] at h
    obtain ⟨a', b', h1, h2⟩ := sub_snoc _ q c u h
    exact ⟨a', b', by simp only [sub]; exact h1, h2⟩

theorem brk_valid {t : T} : ∀ {k : ℕ} {q q' : List Bool}, Valid t q → brk k q = some q' →
    Valid t q' := by
  intro k q
  induction q using List.reverseRecOn generalizing k with
  | nil => intro q' _ h; simp [brk, brkR] at h
  | append_singleton q0 b ih =>
    intro q' hv h
    cases b with
    | true => rw [brk_true] at h; exact ih hv.prefix h
    | false =>
      cases k with
      | zero =>
        rw [brk_false0, Option.some.injEq] at h
        subst h
        obtain ⟨u, hu⟩ := hv
        obtain ⟨a, b, hab, -⟩ := sub_snoc t q0 false u hu
        exact ⟨b, sub_right t q0 a b hab⟩
      | succ k => rw [brk_false] at h; exact ih hv.prefix h

theorem cont_valid {t : T} {q : List Bool} (h : Valid t q) (k : ℕ) : Valid t (cont k q) := by
  obtain ⟨d, hd⟩ := contR_drop k q.reverse
  have hp : (contR k q.reverse).reverse = q.take (q.length - d) := by
    rw [hd, List.reverse_drop]; simp
  have h1 : Valid t (q.take (q.length - d)) :=
    Valid.prefix (s := q.drop (q.length - d)) (by rw [List.take_append_drop]; exact h)
  obtain ⟨z, hz⟩ := norm_eq_append (q.take (q.length - d))
  have h2 : Valid t (norm (q.take (q.length - d))) := Valid.prefix (s := List.replicate z false)
    (by rw [← hz]; exact h1)
  simpa [cont, hp] using h2

theorem descend_leaf_valid (t : T) (p : List Bool) : Valid t (descend t p).2 := by
  rcases sub_descend t p with h | ⟨h, _⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

/-- Steps keep the path a position of the tree. -/
theorem step_valid {t : T} {c c' : Cfg} {β : Bool} (h : step t c = some (c', β)) :
    Valid t c'.p := by
  have hv := descend_leaf_valid t c.p
  unfold step at h
  generalize hd : descend t c.p = d at h hv
  obtain ⟨l, q⟩ := d
  simp only at hv
  cases l with
  | inc x =>
    dsimp only at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨p', hp', he⟩ := h; cases he; exact brk_valid hv hp'
  | dnz x =>
    dsimp only at h
    split_ifs at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨p', hp', he⟩ := h; cases he; exact brk_valid hv hp'
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨p', hp', he⟩ := h; cases he; exact brk_valid hv hp'
  | brk k =>
    dsimp only at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨p', hp', he⟩ := h; cases he; exact brk_valid hv hp'
  | cont k => dsimp only at h; simp only [Option.some.injEq] at h; cases h; exact cont_valid hv k
  | beep =>
    dsimp only at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨p', hp', he⟩ := h; cases he; exact brk_valid hv hp'
  | halt => simp at h
  | exit _ => simp at h

theorem Reach.valid {t : T} {c c' : Cfg} (h : Reach t c c') (hv : Valid t c.p) : Valid t c'.p := by
  induction h with
  | refl => exact hv
  | tail hs _ ih => exact ih (step_valid hs)

end IPT
end BBB
