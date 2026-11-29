import BBB.SL

/-!
# Macros for the structured counter language, with semantic lemmas

All lemmas describe `sem` as explicit register-file updates. Temporaries must be `0`
on entry and are `0` on exit.
-/

namespace BBB
namespace Stmt

open Function

@[simp] theorem sem_inc (x : ℕ) (r : Regs) : sem (.inc x) r = update r x (r x + 1) := rfl
@[simp] theorem sem_dec (x : ℕ) (r : Regs) : sem (.dec x) r = update r x (r x - 1) := rfl
@[simp] theorem sem_clr (x : ℕ) (r : Regs) : sem (.clr x) r = update r x 0 := rfl
@[simp] theorem sem_add (x y : ℕ) (r : Regs) : sem (.add x y) r = update r x (r x + r y) := rfl
@[simp] theorem sem_seq (s t : Stmt) (r : Regs) : sem (.seq s t) r = sem t (sem s r) := rfl
@[simp] theorem sem_ifz (x : ℕ) (s t : Stmt) (r : Regs) :
    sem (.ifz x s t) r = if r x = 0 then sem s r else sem t r := rfl
theorem sem_rep (x : ℕ) (b : Stmt) (r : Regs) :
    sem (.rep x b) r = (fun r' => sem b (update r' x (r' x - 1)))^[r x] r := rfl

/-- Close an equality of register files. -/
macro "regs" : tactic =>
  `(tactic| (funext z; simp only [update_apply, reduceIte, Nat.reduceEqDiff]; (repeat' split_ifs) <;> (try subst_vars) <;>
    first | omega | (simp_all [update_apply]; done) | (simp_all [update_apply]; omega)))

/-- Repetition with an abstract loop state: `E n a` is the register file with counter `n`
and abstract state `a`. -/
theorem sem_rep_eq {α : Type} {x : ℕ} {b : Stmt} (E : ℕ → α → Regs) (F : α → α)
    (hx : ∀ n a, E n a x = n)
    (hstep : ∀ n a, sem b (update (E (n + 1) a) x n) = E n (F a)) :
    ∀ n a, sem (.rep x b) (E n a) = E 0 (F^[n] a)
  | 0, a => by simp only [sem, hx]; rfl
  | n + 1, a => by
    simp only [sem, hx]
    rw [Function.iterate_succ_apply]
    have : sem b (update (E (n + 1) a) x (E (n + 1) a x - 1)) = E n (F a) := by
      rw [hx]; exact hstep n a
    rw [this]
    have h2 := sem_rep_eq E F hx hstep n (F a)
    simp only [sem, hx] at h2
    rw [h2, ← Function.iterate_succ_apply]

/-- `x := y`. -/
def mov (x y : ℕ) : Stmt := .seq (.clr x) (.add x y)

theorem sem_mov {x y : ℕ} (h : x ≠ y) (r : Regs) : sem (mov x y) r = update r x (r y) := by
  simp [mov, sem, update_of_ne (Ne.symm h)]

/-- `x := 2 x` (temporary `t`). -/
def dbl (x t : ℕ) : Stmt := .seq (mov t x) (.seq (.add x t) (.clr t))

theorem sem_dbl {x t : ℕ} (h : x ≠ t) (r : Regs) (ht : r t = 0) :
    sem (dbl x t) r = update r x (2 * r x) := by
  simp only [dbl, sem, sem_mov (Ne.symm h)]
  funext z
  simp only [update_apply]
  split_ifs <;> subst_vars <;> simp_all <;> omega

theorem iter_pred : ∀ n v, (fun v : ℕ => v - 1)^[n] v = v - n
  | 0, v => by simp
  | n + 1, v => by rw [Function.iterate_succ_apply, iter_pred n]; omega

/-- `x := x - y` (temporary `t`). -/
def sub (x y t : ℕ) : Stmt := .seq (mov t y) (.rep t (.dec x))

theorem sem_sub {x y t : ℕ} (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) (r : Regs)
    (ht : r t = 0) : sem (sub x y t) r = update r x (r x - r y) := by
  rw [show sem (sub x y t) r = sem (.rep t (.dec x)) (update r t (r y)) by
      simp [sub, sem_mov (Ne.symm hyt)],
    show update r t (r y) = (fun n v => update (update r x v) t n) (r y) (r x) by regs,
    sem_rep_eq (fun n v => update (update r x v) t n) (fun v => v - 1)
      (fun n a => by simp) (fun n a => by regs) (r y) (r x), iter_pred]
  regs

/-- `(h, b) := (u / 2, u % 2)`, `u := 0` (`h b` zero on entry). -/
def half (u h b : ℕ) : Stmt := .rep u (.ifz b (.inc b) (.seq (.dec b) (.inc h)))

def hstepF (p : ℕ × ℕ) : ℕ × ℕ := if p.2 = 0 then (p.1, 1) else (p.1 + 1, p.2 - 1)

theorem hstepF_iter : ∀ n, hstepF^[n] (0, 0) = (n / 2, n % 2)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', hstepF_iter n]
    simp only [hstepF]
    split_ifs <;> (ext <;> simp) <;> omega

theorem sem_half {u h b : ℕ} (huh : u ≠ h) (hub : u ≠ b) (hhb : h ≠ b) (r : Regs)
    (hh : r h = 0) (hb : r b = 0) :
    sem (half u h b) r = update (update (update r u 0) h (r u / 2)) b (r u % 2) := by
  unfold half
  rw [show r = (fun n (p : ℕ × ℕ) => update (update (update r u n) h p.1) b p.2) (r u) (0, 0) by
      regs,
    sem_rep_eq (fun n (p : ℕ × ℕ) => update (update (update r u n) h p.1) b p.2) hstepF
      (fun n a => by simp [update_of_ne huh, update_of_ne hub]) (fun n p => by
        simp only [sem_ifz, sem_inc, sem_seq, sem_dec, hstepF]
        by_cases hp : p.2 = 0 <;> simp only [hp, ite_true, ite_false] <;> regs) (r u) (0, 0),
    hstepF_iter]
  regs

/-- `(q, e)` loop for division by `B`: `e` counts down from `B`. -/
def dmF (B : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := if p.2 - 1 = 0 then (p.1 + 1, B) else (p.1, p.2 - 1)

theorem dmF_iter {B : ℕ} (hB : 0 < B) : ∀ n, (dmF B)^[n] (0, B) = (n / B, B - n % B)
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', dmF_iter hB n]
    have hlt := Nat.mod_lt n hB
    have hdm := Nat.mod_add_div n B
    simp only [dmF]
    rcases Nat.lt_or_ge (n % B + 1) B with h | h
    · obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hB (a := n + 1) (d := n / B) (c := n % B + 1)).mpr
        ⟨by omega, h⟩
      rw [ite_eq_right (by omega), h1, h2]; ext <;> simp <;> omega
    · obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hB (a := n + 1) (d := n / B + 1) (c := 0)).mpr
        ⟨by rw [Nat.mul_add]; omega, hB⟩
      rw [ite_eq_left (by omega), h1, h2]; ext <;> simp

/-- `skip` (using register `z`). -/
def skip (z : ℕ) : Stmt := .seq (.inc z) (.dec z)

@[simp] theorem sem_skip (z : ℕ) (r : Regs) : sem (skip z) r = r := by
  simp [skip]

/-- `q := u / B`, `rm := u % B`, `u := 0` (`q e rm t` zero on entry, `0 < B`; `z` for skip). -/
def divmod (u B q e rm t z : ℕ) : Stmt :=
  .seq (mov e B) (.seq (.rep u (.seq (.dec e) (.ifz e (.seq (.inc q) (mov e B)) (skip z))))
    (.seq (mov rm B) (.seq (sub rm e t) (.clr e))))

theorem sem_divmod {u B q e rm t z : ℕ} (h : [u, B, q, e, rm, t].Nodup) (r : Regs)
    (hB : 0 < r B) (hq : r q = 0) (he : r e = 0) (hrm : r rm = 0) (ht : r t = 0) :
    sem (divmod u B q e rm t z) r =
      update (update (update r u 0) q (r u / r B)) rm (r u % r B) := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at h
  obtain ⟨⟨huB, huq, hue, hurm, hut⟩, ⟨hBq, hBe, hBrm, hBt⟩, ⟨hqe, hqrm, hqt⟩, ⟨herm, het⟩, hrmt⟩ := h
  have e1 : sem (mov e B) r = (fun n (p : ℕ × ℕ) => update (update (update r u n) q p.1) e p.2)
      (r u) (0, r B) := by rw [sem_mov (Ne.symm hBe)]; regs
  have hloop := sem_rep_eq (x := u)
    (b := .seq (.dec e) (.ifz e (.seq (.inc q) (mov e B)) (skip z)))
    (fun n (p : ℕ × ℕ) => update (update (update r u n) q p.1) e p.2) (dmF (r B))
    (fun n a => by simp [update_of_ne hue, update_of_ne huq])
    (fun n p => by
      simp only [sem_seq, sem_dec, sem_ifz, sem_inc, sem_skip, dmF]
      by_cases hp : p.2 - 1 = 0
      · simp only [update_apply, ite_eq_left rfl, ite_true, hp, ite_eq_right (Ne.symm hqe)]
        rw [sem_mov (Ne.symm hBe)]; regs
      · simp only [update_apply, ite_eq_left rfl, hp, ite_false]; regs)
    (r u) (0, r B)
  show sem (.seq (.rep u _) _) (sem (mov e B) r) = _
  rw [sem_seq, e1, hloop, dmF_iter hB]
  simp only [sem_seq, sem_clr]
  rw [sem_mov (Ne.symm hBrm), sem_sub (Ne.symm herm) hrmt het _ (by simp [update_apply, *, Ne.symm hut, Ne.symm hqt, Ne.symm het, Ne.symm hrmt])]
  have := Nat.mod_lt (r u) hB
  regs

end Stmt
end BBB
