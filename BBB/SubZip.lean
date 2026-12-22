import BBB.SubMach

/-!
# sub100: tapes of pairs, zipper configurations, runs, walks

Designed by Claude (Anthropic) under Alon Yuval's direction.

Pair `i` of a list `L` sits at cells `b + 2 i` (`f`) and `b + 2 i + 1` (`v`); all other cells are
blank. A zipper configuration `zc q b l r side` has the pairs left of the head pair in `l`
(nearest first) and the head pair first in `r`; the head is on its `f` (`side = false`) or `v`.
`RR c c' n e`: `n` steps of the merged machine lead from `c` to `c'`, and `e` says whether the
beep state was visited (at one of the times `0, ..., n - 1`).
-/

namespace BBB
namespace Sub

abbrev Pr := Bool × Bool

def blank : Pr := (false, false)

def pairAt (L : List Pr) (k : ℕ) : Pr := (L[k]?).getD blank

/-- The tape of a pair list with base cell `b`. -/
def tapeOf (b : ℤ) (L : List Pr) (z : ℤ) : Bool :=
  if b ≤ z then
    (if (z - b).toNat % 2 = 0 then (pairAt L ((z - b).toNat / 2)).1
      else (pairAt L ((z - b).toNat / 2)).2)
  else false

theorem tapeOf_nil (b : ℤ) : tapeOf b [] = fun _ => false := by
  funext z; simp only [tapeOf, pairAt, List.getElem?_nil, Option.getD_none, blank]
  split_ifs <;> rfl

theorem pairAt_blank (L : List Pr) (k : ℕ) : pairAt (L ++ [blank]) k = pairAt L k := by
  unfold pairAt
  rcases Nat.lt_or_ge k L.length with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right h, List.getElem?_eq_none h]
    rcases Nat.eq_zero_or_pos (k - L.length) with h0 | h0
    · rw [h0]; rfl
    · rw [List.getElem?_eq_none (by simp; omega)]

theorem tapeOf_blank (b : ℤ) (L : List Pr) : tapeOf b (L ++ [blank]) = tapeOf b L := by
  funext z; simp only [tapeOf, pairAt_blank]

theorem tapeOf_rebase (b : ℤ) (L : List Pr) : tapeOf (b - 2) (blank :: L) = tapeOf b L := by
  funext z
  unfold tapeOf
  by_cases h : b ≤ z
  · rw [if_pos (by omega), if_pos h]
    have e1 : (z - (b - 2)).toNat = (z - b).toNat + 2 := by omega
    rw [e1, show ((z - b).toNat + 2) / 2 = (z - b).toNat / 2 + 1 by omega,
      show ((z - b).toNat + 2) % 2 = (z - b).toNat % 2 by omega]
    simp [pairAt]
  · rw [if_neg h]
    by_cases h2 : b - 2 ≤ z
    · rw [if_pos h2]
      have : (z - (b - 2)).toNat / 2 = 0 := by omega
      rw [this]; simp [pairAt, blank]
    · rw [if_neg h2]

theorem pairAt_mid (l : List Pr) (p : Pr) (r : List Pr) :
    pairAt (l.reverse ++ p :: r) l.length = p := by
  unfold pairAt
  rw [List.getElem?_append_right (by simp)]
  simp

theorem pairAt_ne (l : List Pr) (a a' : Pr) (r : List Pr) {k : ℕ} (hk : k ≠ l.length) :
    pairAt (l.reverse ++ a :: r) k = pairAt (l.reverse ++ a' :: r) k := by
  unfold pairAt
  rcases Nat.lt_or_gt_of_ne hk with h | h
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_append_left (by simpa using h)]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
    obtain ⟨j, hj⟩ : ∃ j, k - l.reverse.length = j + 1 := ⟨k - l.length - 1, by simp; omega⟩
    rw [hj]; simp

theorem tapeOf_f (b : ℤ) (l : List Pr) (p : Pr) (r : List Pr) :
    tapeOf b (l.reverse ++ p :: r) (b + 2 * l.length) = p.1 := by
  unfold tapeOf
  rw [if_pos (by omega)]
  have e : (b + 2 * (l.length : ℤ) - b).toNat = 2 * l.length := by omega
  rw [e, show 2 * l.length / 2 = l.length by omega, if_pos (by omega), pairAt_mid]

theorem tapeOf_v (b : ℤ) (l : List Pr) (p : Pr) (r : List Pr) :
    tapeOf b (l.reverse ++ p :: r) (b + 2 * l.length + 1) = p.2 := by
  unfold tapeOf
  rw [if_pos (by omega)]
  have e : (b + 2 * (l.length : ℤ) + 1 - b).toNat = 2 * l.length + 1 := by omega
  rw [e, show (2 * l.length + 1) / 2 = l.length by omega, if_neg (by omega), pairAt_mid]

theorem upd_f (b : ℤ) (l : List Pr) (p : Pr) (r : List Pr) (w : Bool) :
    Function.update (tapeOf b (l.reverse ++ p :: r)) (b + 2 * l.length) w =
      tapeOf b (l.reverse ++ (w, p.2) :: r) := by
  funext z
  by_cases hz : z = b + 2 * l.length
  · subst hz; rw [Function.update_self, tapeOf_f]
  · rw [Function.update_of_ne hz]
    unfold tapeOf
    split_ifs with h h2
    · rw [pairAt_ne l p (w, p.2) r (k := (z - b).toNat / 2) (by omega)]
    · by_cases hk : (z - b).toNat / 2 = l.length
      · rw [hk, pairAt_mid, pairAt_mid]
      · rw [pairAt_ne l p (w, p.2) r hk]
    · rfl

theorem upd_v (b : ℤ) (l : List Pr) (p : Pr) (r : List Pr) (w : Bool) :
    Function.update (tapeOf b (l.reverse ++ p :: r)) (b + 2 * l.length + 1) w =
      tapeOf b (l.reverse ++ (p.1, w) :: r) := by
  funext z
  by_cases hz : z = b + 2 * l.length + 1
  · subst hz; rw [Function.update_self, tapeOf_v]
  · rw [Function.update_of_ne hz]
    unfold tapeOf
    split_ifs with h h2
    · by_cases hk : (z - b).toNat / 2 = l.length
      · rw [hk, pairAt_mid, pairAt_mid]
      · rw [pairAt_ne l p (p.1, w) r hk]
    · rw [pairAt_ne l p (p.1, w) r (k := (z - b).toNat / 2) (by omega)]
    · rfl

/-! ## Zipper configurations -/

def zc (q : Q) (b : ℤ) (l r : List Pr) (side : Bool) : GCfg (Fin 64) :=
  ⟨some (φ q), tapeOf b (l.reverse ++ r), b + 2 * l.length + (if side then 1 else 0)⟩

theorem zc_blank (q : Q) (b : ℤ) (l : List Pr) (side : Bool) :
    zc q b l [] side = zc q b l [blank] side := by
  simp only [zc, List.append_nil]
  rw [← tapeOf_blank]

theorem zc_rebase (q : Q) (b : ℤ) (r : List Pr) (side : Bool) :
    zc q b [] r side = zc q (b - 2) [blank] r side := by
  simp only [zc, List.reverse_nil, List.nil_append, List.length_nil, List.reverse_cons,
    List.length_cons, List.singleton_append]
  rw [tapeOf_rebase]; congr 1; push_cast; ring

theorem init_zc : Mm.init = zc .Ga1v 0 [] [] false := by
  simp only [GTM.init, zc, Mm, List.reverse_nil, List.append_nil, tapeOf_nil]
  rfl

/-! ## Runs -/

/-- `n` steps from `c` to `c'`; `e` = the beep state was visited at a time `< n`. -/
def RR (c c' : GCfg (Fin 64)) (n : ℕ) (e : Bool) : Prop :=
  Mm.step^[n] c = c' ∧ (e = true ↔ ∃ k < n, (Mm.step^[k] c).state = some qb)

theorem RR.refl (c : GCfg (Fin 64)) : RR c c 0 false := ⟨rfl, by simp⟩

theorem RR.trans {a b c : GCfg (Fin 64)} {n m : ℕ} {e e' : Bool} (h1 : RR a b n e)
    (h2 : RR b c m e') : RR a c (n + m) (e || e') := by
  refine ⟨by rw [add_comm, Function.iterate_add_apply, h1.1, h2.1], ?_⟩
  rw [Bool.or_eq_true, h1.2, h2.2]
  constructor
  · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    · exact ⟨k, by omega, h⟩
    · refine ⟨n + k, by omega, ?_⟩
      rw [add_comm, Function.iterate_add_apply, h1.1, h]
  · rintro ⟨k, hk, h⟩
    by_cases hkn : k < n
    · exact .inl ⟨k, hkn, h⟩
    · refine .inr ⟨k - n, by omega, ?_⟩
      rw [← h1.1, ← Function.iterate_add_apply, show k - n + n = k by omega, h]

theorem RR.trans' {a b c : GCfg (Fin 64)} {n m : ℕ} (h1 : RR a b n false)
    (h2 : RR b c m false) : RR a c (n + m) false := by
  simpa using h1.trans h2

/-- One step from a raw state. -/
theorem RR.one {q q' : Q} {c : GCfg (Fin 64)} {w d : Bool}
    (hs : c.state = some (φ q)) (h : δr q (c.tape c.head) = some (w, d, q')) :
    RR c ⟨some (φ q'), Function.update c.tape c.head w, if d then c.head + 1 else c.head - 1⟩ 1
      (decide (q = .Ff1)) := by
  refine ⟨?_, ?_⟩
  · simp only [Function.iterate_one, GTM.step, hs, compat h]
  · constructor
    · intro hq
      have : q = .Ff1 := of_decide_eq_true hq
      exact ⟨0, by omega, by simp [hs, this, qb]⟩
    · rintro ⟨k, hk, hk'⟩
      have : k = 0 := by omega
      subst this
      simp only [Function.iterate_zero, id, hs, Option.some.injEq] at hk'
      exact decide_eq_true (qb_only hk')

theorem bf {q : Q} (h : q ≠ .Ff1) : decide (q = .Ff1) = false := by simp [h]

/-! ## Single steps on zippers -/

theorem zc_f (q : Q) (b : ℤ) (l r : List Pr) :
    zc q b l r false = ⟨some (φ q), tapeOf b (l.reverse ++ r), b + 2 * l.length⟩ := by
  simp [zc]

theorem zc_t (q : Q) (b : ℤ) (l r : List Pr) :
    zc q b l r true = ⟨some (φ q), tapeOf b (l.reverse ++ r), b + 2 * l.length + 1⟩ := by
  simp [zc]

theorem sFR {q q' : Q} {b : ℤ} {l r : List Pr} {p : Pr} {w : Bool}
    (h : δr q p.1 = some (w, true, q')) :
    RR (zc q b l (p :: r) false) (zc q' b l ((w, p.2) :: r) true) 1 (decide (q = .Ff1)) := by
  have := RR.one (c := zc q b l (p :: r) false) (q' := q') (w := w) (d := true) rfl (by
    show δr q (tapeOf b (l.reverse ++ p :: r) (b + 2 * l.length + 0)) = _
    rw [add_zero, tapeOf_f]; exact h)
  have e : zc q' b l ((w, p.2) :: r) true = ⟨some (φ q'),
      Function.update (tapeOf b (l.reverse ++ p :: r)) (b + 2 * l.length + 0) w,
      b + 2 * l.length + 0 + 1⟩ := by
    rw [zc_t, add_zero, upd_f]
  rw [e]; exact this

theorem sFL {q q' : Q} {b : ℤ} {l r : List Pr} {p p' : Pr} {w : Bool}
    (h : δr q p.1 = some (w, false, q')) :
    RR (zc q b (p' :: l) (p :: r) false) (zc q' b l (p' :: (w, p.2) :: r) true) 1
      (decide (q = .Ff1)) := by
  have := RR.one (c := zc q b (p' :: l) (p :: r) false) (q' := q') (w := w) (d := false) rfl (by
    show δr q (tapeOf b ((p' :: l).reverse ++ p :: r) (b + 2 * (p' :: l).length + 0)) = _
    rw [add_zero, tapeOf_f]; exact h)
  have e : zc q' b l (p' :: (w, p.2) :: r) true = ⟨some (φ q'),
      Function.update (tapeOf b ((p' :: l).reverse ++ p :: r)) (b + 2 * (p' :: l).length + 0) w,
      b + 2 * (p' :: l).length + 0 - 1⟩ := by
    rw [zc_t, add_zero, upd_f]
    simp only [GCfg.mk.injEq, true_and]
    constructor
    · simp
    · simp only [List.length_cons]; push_cast; ring
  rw [e]; exact this

theorem sVR {q q' : Q} {b : ℤ} {l r : List Pr} {p : Pr} {w d' : Bool}
    (h : δr q p.2 = some (w, true, q')) (hd : d' = false) :
    RR (zc q b l (p :: r) true) (zc q' b ((p.1, w) :: l) r d') 1 (decide (q = .Ff1)) := by
  subst hd
  have := RR.one (c := zc q b l (p :: r) true) (q' := q') (w := w) (d := true) rfl (by
    show δr q (tapeOf b (l.reverse ++ p :: r) (b + 2 * l.length + 1)) = _
    rw [tapeOf_v]; exact h)
  have e : zc q' b ((p.1, w) :: l) r false = ⟨some (φ q'),
      Function.update (tapeOf b (l.reverse ++ p :: r)) (b + 2 * l.length + 1) w,
      b + 2 * l.length + 1 + 1⟩ := by
    rw [zc_f, upd_v]
    simp only [GCfg.mk.injEq, true_and]
    constructor
    · simp
    · simp only [List.length_cons]; push_cast; ring
  rw [e]; exact this

theorem sVL {q q' : Q} {b : ℤ} {l r : List Pr} {p : Pr} {w : Bool}
    (h : δr q p.2 = some (w, false, q')) :
    RR (zc q b l (p :: r) true) (zc q' b l ((p.1, w) :: r) false) 1 (decide (q = .Ff1)) := by
  have := RR.one (c := zc q b l (p :: r) true) (q' := q') (w := w) (d := false) rfl (by
    show δr q (tapeOf b (l.reverse ++ p :: r) (b + 2 * l.length + 1)) = _
    rw [tapeOf_v]; exact h)
  have e : zc q' b l ((p.1, w) :: r) false = ⟨some (φ q'),
      Function.update (tapeOf b (l.reverse ++ p :: r)) (b + 2 * l.length + 1) w,
      b + 2 * l.length + 1 - 1⟩ := by
    rw [zc_f, upd_v]; simp
  rw [e]; exact this

/-! ## Walks -/

/-- Walk right over `xs` (two states, test on `f`). -/
theorem walkR {X Xv : Q} {b : ℤ} (g : Pr → Pr) (hX : X ≠ .Ff1) (hXv : Xv ≠ .Ff1) :
    ∀ (xs l r : List Pr), (∀ p ∈ xs, δr X p.1 = some ((g p).1, true, Xv) ∧
      δr Xv p.2 = some ((g p).2, true, X)) →
    RR (zc X b l (xs ++ r) false) (zc X b ((xs.map g).reverse ++ l) r false) (2 * xs.length) false
  | [], l, r, _ => by simpa using RR.refl _
  | p :: xs, l, r, h => by
    obtain ⟨h1, h2⟩ := h p (by simp)
    have s1 := sFR (b := b) (l := l) (r := xs ++ r) h1
    have s2 := sVR (b := b) (l := l) (r := xs ++ r) (p := ((g p).1, p.2)) h2 rfl
    have s3 := walkR (b := b) g hX hXv xs ((g p) :: l) r (fun x hx => h x (by simp [hx]))
    rw [bf hX] at s1; rw [bf hXv] at s2
    have := (s1.trans' s2).trans' s3
    simp only [List.cons_append, List.map_cons, List.reverse_cons, List.append_assoc,
      List.length_cons] at this ⊢
    convert this using 2
    all_goals first | omega | simp

/-- Walk left over `xs` (two states, enter on `v`, test on `f`); ends on the `v` of `q`. -/
theorem walkL {X Xv : Q} {b : ℤ} (g : Pr → Pr) (hX : X ≠ .Ff1) (hXv : Xv ≠ .Ff1) :
    ∀ (xs : List Pr) (p q : Pr) (l r : List Pr),
    (∀ x ∈ p :: xs, δr Xv x.2 = some ((g x).2, false, X) ∧ δr X x.1 = some ((g x).1, false, Xv)) →
    RR (zc Xv b (xs ++ q :: l) (p :: r) true)
      (zc Xv b l (q :: ((p :: xs).map g).reverse ++ r) true) (2 * (xs.length + 1)) false
  | [], p, q, l, r, h => by
    obtain ⟨h1, h2⟩ := h p (by simp)
    have s1 := sVL (b := b) (l := q :: l) (r := r) h1
    have s2 := sFL (b := b) (l := l) (r := r) (p' := q) (p := (p.1, (g p).2)) h2
    rw [bf hXv] at s1; rw [bf hX] at s2
    simpa using s1.trans' s2
  | x :: xs, p, q, l, r, h => by
    obtain ⟨h1, h2⟩ := h p (by simp)
    have s1 := sVL (b := b) (l := x :: xs ++ q :: l) (r := r) h1
    have s2 := sFL (b := b) (l := xs ++ q :: l) (r := r) (p' := x) (p := (p.1, (g p).2)) h2
    rw [bf hXv] at s1; rw [bf hX] at s2
    have s3 := walkL (b := b) g hX hXv xs x q l ((g p) :: r) (fun y hy => h y (by
      simp only [List.mem_cons] at hy ⊢; tauto))
    have := (s1.trans' s2).trans' s3
    simp only [List.cons_append, List.map_cons, List.reverse_cons, List.append_assoc,
      List.length_cons] at this ⊢
    convert this using 2
    all_goals first | omega | simp

theorem zc_rebase2 (q : Q) (b : ℤ) (l r : List Pr) (side : Bool) :
    zc q b l r side = zc q (b - 2) (l ++ [blank]) r side := by
  simp only [zc, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.length_append, List.length_cons, List.length_nil, List.singleton_append, List.cons_append]
  rw [tapeOf_rebase]; congr 1; push_cast; ring

-- Unification must not look inside configurations (it would compute list lengths).
attribute [irreducible] zc

end Sub
end BBB
