import BBB.CM

/-!
# Layer 3a: counter programs over ℕ-indexed registers, and a macro library

`NProg` is `Prog` with registers indexed by `ℕ`; `NProg.toProg R` turns a program
whose indices are `< R` into a `Prog R`, preserving semantics (`toProg_eval`).

Macros (each with an exact functional specification):
* `incs l`      — add `count x l` to every register `x`;
* `addTo i l`   — add register `i` to all registers of `l`, clearing `i` (`i ∉ l`);
* `clr i`       — clear register `i`.
-/

set_option linter.unusedSectionVars false

namespace BBB

inductive NProg where
  | inc (i : ℕ)
  | dec (i : ℕ)
  | seq (p q : NProg)
  | loop (i : ℕ) (body : NProg)

namespace NProg

abbrev Regs := ℕ → ℕ

inductive Eval : NProg → Regs → Regs → Prop
  | inc (i r) : Eval (.inc i) r (Function.update r i (r i + 1))
  | dec (i r) : Eval (.dec i) r (Function.update r i (r i - 1))
  | seq {p q r r1 r2} : Eval p r r1 → Eval q r1 r2 → Eval (.seq p q) r r2
  | loopZ {i b r} : r i = 0 → Eval (.loop i b) r r
  | loopS {i b r r1 r2} : r i ≠ 0 → Eval b r r1 → Eval (.loop i b) r1 r2 →
      Eval (.loop i b) r r2

/-- All register indices are `< R`. -/
def Bounded (R : ℕ) : NProg → Prop
  | .inc i => i < R
  | .dec i => i < R
  | .seq p q => p.Bounded R ∧ q.Bounded R
  | .loop i b => i < R ∧ b.Bounded R

variable {R : ℕ} [NeZero R]

def fidx (R : ℕ) [NeZero R] (i : ℕ) : Fin R := ⟨i % R, Nat.mod_lt _ (NeZero.pos R)⟩

def toProg (R : ℕ) [NeZero R] : NProg → Prog R
  | .inc i => .inc (fidx R i)
  | .dec i => .dec (fidx R i)
  | .seq p q => .seq (p.toProg R) (q.toProg R)
  | .loop i b => .loop (fidx R i) (b.toProg R)

/-- Restriction of a register file to the first `R` registers. -/
def restrict (R : ℕ) (r : Regs) : Fin R → ℕ := fun i => r i.val

theorem fidx_val {i : ℕ} (h : i < R) : (fidx R i).val = i := Nat.mod_eq_of_lt h

theorem restrict_update {i : ℕ} (h : i < R) (r : Regs) (v : ℕ) :
    restrict R (Function.update r i v) = Function.update (restrict R r) (fidx R i) v := by
  funext x
  simp only [restrict]
  by_cases hx : x = fidx R i
  · subst hx; simp [fidx_val h]
  · rw [Function.update_of_ne hx, Function.update_of_ne]
    · rfl
    · intro hc; apply hx; apply Fin.ext; rw [fidx_val h]; exact hc

theorem toProg_eval {p : NProg} {r r' : Regs} (he : p.Eval r r') (hb : p.Bounded R) :
    (p.toProg R).Eval (restrict R r) (restrict R r') := by
  induction he with
  | inc i r =>
    rw [restrict_update hb]
    have := Prog.Eval.inc (fidx R i) (restrict R r)
    show Prog.Eval (Prog.inc (fidx R i)) _ _
    simpa [restrict, fidx_val hb] using this
  | dec i r =>
    rw [restrict_update hb]
    have := Prog.Eval.dec (fidx R i) (restrict R r)
    show Prog.Eval (Prog.dec (fidx R i)) _ _
    simpa [restrict, fidx_val hb] using this
  | seq _ _ ih1 ih2 => exact .seq (ih1 hb.1) (ih2 hb.2)
  | loopZ hz =>
    exact .loopZ (by simp [restrict, fidx_val hb.1, hz])
  | loopS hnz _ _ ih1 ih2 =>
    exact .loopS (by simp [restrict, fidx_val hb.1, hnz]) (ih1 hb.2) (ih2 hb)

/-! ## Macros -/

/-- Increment each register of a nonempty list. -/
def incs : (j : ℕ) → List ℕ → NProg
  | j, [] => .inc j
  | j, k :: l => .seq (.inc j) (incs k l)

theorem incs_eval (j : ℕ) (l : List ℕ) (r : Regs) :
    (incs j l).Eval r (fun x => r x + (j :: l).count x) := by
  induction l generalizing j r with
  | nil =>
    have e : (fun x => r x + [j].count x) = Function.update r j (r j + 1) := by
      funext x; by_cases hx : x = j
      · subst hx; simp
      · simp [Function.update_of_ne hx, List.count_cons, Ne.symm hx, hx]
    rw [e]; exact Eval.inc j r
  | cons k l ih =>
    refine .seq (.inc j r) ?_
    have e : (fun x => r x + (j :: k :: l).count x) =
        (fun x => Function.update r j (r j + 1) x + (k :: l).count x) := by
      funext x; by_cases hx : x = j
      · subst hx; simp [List.count_cons]; ring
      · simp [Function.update_of_ne hx, List.count_cons, hx, Ne.symm hx]
    rw [e]; exact ih k _

/-- Add register `i` into `j :: l` (with multiplicity), clearing `i`. -/
def addTo (i j : ℕ) (l : List ℕ) : NProg := .loop i (.seq (.dec i) (incs j l))

def addToSpec (i : ℕ) (l : List ℕ) (r : Regs) : Regs :=
  fun x => if x = i then 0 else r x + l.count x * r i

theorem addTo_eval (i j : ℕ) (l : List ℕ) (hi : i ∉ j :: l) :
    ∀ (m : ℕ) (r : Regs), r i = m → (addTo i j l).Eval r (addToSpec i (j :: l) r)
  | 0, r, hm => by
    have : addToSpec i (j :: l) r = r := by
      funext x; simp only [addToSpec]; split_ifs with h <;> simp_all
    rw [this]; exact .loopZ hm
  | m + 1, r, hm => by
    have hb := Eval.seq (Eval.dec i r) (incs_eval j l (Function.update r i (r i - 1)))
    set r1 := fun x => Function.update r i (r i - 1) x + (j :: l).count x
    have hr1 : r1 i = m := by
      simp only [r1, Function.update_self, List.count_eq_zero_of_not_mem hi]; omega
    refine .loopS (by omega) hb ?_
    have e : addToSpec i (j :: l) r = addToSpec i (j :: l) r1 := by
      funext x
      simp only [addToSpec, r1]
      by_cases hx : x = i
      · simp [hx]
      · simp [hx, Function.update_of_ne hx, List.count_eq_zero_of_not_mem hi, hm]
        ring
    rw [e]; exact addTo_eval i j l hi m r1 hr1

/-- Clear register `i`. -/
def clr (i : ℕ) : NProg := .loop i (.dec i)

theorem clr_eval (i : ℕ) : ∀ (m : ℕ) (r : Regs), r i = m → (clr i).Eval r (Function.update r i 0)
  | 0, r, hm => by
    rw [show Function.update r i 0 = r by rw [← hm]; exact Function.update_eq_self i r]
    exact .loopZ hm
  | m + 1, r, hm => by
    refine .loopS (by omega) (Eval.dec i r) ?_
    have := clr_eval i m (Function.update r i (r i - 1)) (by simp; omega)
    rwa [Function.update_idem] at this

/-! ## Frame lemma -/

/-- Registers a program may modify. -/
def Writes : NProg → ℕ → Prop
  | .inc i, x => x = i
  | .dec i, x => x = i
  | .seq p q, x => p.Writes x ∨ q.Writes x
  | .loop _ b, x => b.Writes x

theorem frame {p : NProg} {a b : Regs} (he : p.Eval a b) {x : ℕ} (hx : ¬ p.Writes x) :
    b x = a x := by
  induction he with
  | inc i r => exact Function.update_of_ne hx _ _
  | dec i r => exact Function.update_of_ne hx _ _
  | seq _ _ ih1 ih2 => simp only [Writes, not_or] at hx; rw [ih2 hx.2, ih1 hx.1]
  | loopZ _ => rfl
  | loopS _ _ _ ih1 ih2 => rw [ih2 hx, ih1 hx]

theorem writes_incs {j : ℕ} {l : List ℕ} {x : ℕ} : (incs j l).Writes x ↔ x ∈ j :: l := by
  induction l generalizing j with
  | nil => simp [incs, Writes]
  | cons k l ih => simp [incs, Writes, ih]

/-! ## copy and if-then-else -/

/-- `j += i`, keeping `i`, using temporary `t` (must be 0). -/
def copy (i j t : ℕ) : NProg := .seq (addTo i j [t]) (addTo t i [])

theorem copy_eval {i j t : ℕ} (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (r : Regs)
    (ht : r t = 0) : (copy i j t).Eval r (Function.update r j (r j + r i)) := by
  refine .seq (addTo_eval i j [t] (by simp [hij, hit]) _ r rfl) ?_
  have := addTo_eval t i [] (by simp [Ne.symm hit]) _ (addToSpec i [j, t] r) rfl
  convert this using 1
  funext x
  simp only [addToSpec, List.count_cons, List.count_nil]
  by_cases hx : x = j
  · subst hx; simp [hij, hjt, Ne.symm hij, Ne.symm hjt]
  · rw [Function.update_of_ne hx]
    by_cases hx2 : x = t
    · subst hx2; simp [ht, hit, hjt]
    · by_cases hx3 : x = i
      · subst hx3; simp [hij, hit, Ne.symm hit, ht, Ne.symm hjt, hjt]
      · simp [hx, hx2, hx3, Ne.symm hx, Ne.symm hx2, Ne.symm hx3]

/-- `if reg f ≠ 0 then p else q`; clears `f`; uses temporary `g` (must be 0). -/
def ite (f g : ℕ) (p q : NProg) : NProg :=
  .seq (.inc g) (.seq (.loop f (.seq (clr f) (.seq (.dec g) p))) (.loop g (.seq (.dec g) q)))

theorem ite_eval_pos {f g : ℕ} {p q : NProg} (hfg : f ≠ g) (hpf : ¬ p.Writes f)
    (hpg : ¬ p.Writes g) {r r1 : Regs} (hrf : r f ≠ 0) (hrg : r g = 0)
    (hp : p.Eval (Function.update r f 0) r1) : (ite f g p q).Eval r r1 := by
  refine .seq (.inc g r) (.seq ?_ (.loopZ ?_))
  · refine .loopS (by rw [Function.update_of_ne hfg]; exact hrf) (.seq (clr_eval f _ _ rfl)
      (.seq (.dec g _) ?_)) (.loopZ ?_)
    · convert hp using 1
      funext x
      by_cases hx : x = g
      · subst hx; simp [hrg, Ne.symm hfg]
      · by_cases hx2 : x = f
        · subst hx2; simp [hfg]
        · simp [Function.update_of_ne hx, Function.update_of_ne hx2]
    · rw [frame hp hpf]; simp
  · rw [frame hp hpg]; simp [Ne.symm hfg, hrg]

theorem ite_eval_neg {f g : ℕ} {p q : NProg} (hfg : f ≠ g) (hqg : ¬ q.Writes g)
    {r r2 : Regs} (hrf : r f = 0) (hrg : r g = 0) (hq : q.Eval r r2) : (ite f g p q).Eval r r2 := by
  refine .seq (.inc g r) (.seq (.loopZ (by rw [Function.update_of_ne hfg]; exact hrf)) ?_)
  refine .loopS (by simp) (.seq (.dec g _) ?_) (.loopZ ?_)
  · convert hq using 1
    funext x; by_cases hx : x = g
    · subst hx; simp [hrg]
    · simp [Function.update_of_ne hx]
  · rw [frame hq hqg]; exact hrg

end NProg

end BBB
