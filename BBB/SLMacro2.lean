import BBB.SL2
import BBB.SLMacro

/-!
# Macros for `St` (version 2), with semantic lemmas
-/

namespace BBB
namespace St

open Function

@[simp] theorem sem_inc (x : ℕ) (r : Regs) : sem (.inc x) r = update r x (r x + 1) := rfl
@[simp] theorem sem_nop (r : Regs) : sem .nop r = r := rfl
@[simp] theorem sem_dec (x : ℕ) (r : Regs) : sem (.dec x) r = update r x (r x - 1) := rfl
@[simp] theorem sem_clr (x : ℕ) (r : Regs) : sem (.clr x) r = update r x 0 := rfl
@[simp] theorem sem_add (x y : ℕ) (r : Regs) : sem (.add x y) r = update r x (r x + r y) := rfl
@[simp] theorem sem_mv (x y : ℕ) (r : Regs) :
    sem (.mv x y) r = update (update r y 0) x (r x + r y) := rfl
@[simp] theorem sem_mv2 (x y : ℕ) (r : Regs) :
    sem (.mv2 x y) r = update (update r y 0) x (r x + 2 * r y) := rfl
@[simp] theorem sem_seq (s t : St) (r : Regs) : sem (.seq s t) r = sem t (sem s r) := rfl
@[simp] theorem sem_ifz (x : ℕ) (s t : St) (r : Regs) :
    sem (.ifz x s t) r = if r x = 0 then sem s r else sem t r := rfl
@[simp] theorem sem_ifzD (x : ℕ) (s t : St) (r : Regs) :
    sem (.ifzD x s t) r = if r x = 0 then sem s r else sem t (update r x 0) := rfl

theorem sem_rep_eq {α : Type} {x : ℕ} {b : St} (E : ℕ → α → Regs) (F : α → α)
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

/-- `skip` (using register `z`). -/
def skip (z : ℕ) : St := .seq (.inc z) (.dec z)

@[simp] theorem sem_skip (z : ℕ) (r : Regs) : sem (skip z) r = r := by simp [skip]

/-- `x := y`. -/
def mov (x y : ℕ) : St := .seq (.clr x) (.add x y)

theorem sem_mov {x y : ℕ} (h : x ≠ y) (r : Regs) : sem (mov x y) r = update r x (r y) := by
  simp [mov, update_of_ne (Ne.symm h)]

/-- `x := 2 x` (temporary `t`, zero on entry). -/
def dbl (x t : ℕ) : St := .seq (.mv t x) (.mv2 x t)

theorem sem_dbl {x t : ℕ} (h : x ≠ t) (r : Regs) (ht : r t = 0) :
    sem (dbl x t) r = update r x (2 * r x) := by
  simp only [dbl, sem_seq, sem_mv, sem_mv2]; regs

/-- `x := x - y` (temporary `t`, zero on entry). -/
def sub (x y t : ℕ) : St := .seq (.add t y) (.rep t (.dec x))

theorem sem_sub {x y t : ℕ} (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) (r : Regs)
    (ht : r t = 0) : sem (sub x y t) r = update r x (r x - r y) := by
  rw [show sem (sub x y t) r = sem (.rep t (.dec x)) (update r t (r y)) by
      simp [sub, ht],
    show update r t (r y) = (fun n v => update (update r x v) t n) (r y) (r x) by regs,
    sem_rep_eq (fun n v => update (update r x v) t n) (fun v => v - 1)
      (fun n a => by simp) (fun n a => by simp only [sem_dec]; regs) (r y) (r x), Stmt.iter_pred]
  regs

/-- `(h, b) := (u / 2, u % 2)`, `u := 0` (`h b` zero on entry). -/
def half (u h b : ℕ) : St := .rep u (.ifzD b (.inc b) (.inc h))

def hstepF (p : ℕ × ℕ) : ℕ × ℕ := if p.2 = 0 then (p.1, 1) else (p.1 + 1, 0)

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
        simp only [sem_ifzD, sem_inc, hstepF]
        by_cases hp : p.2 = 0 <;> simp only [hp, ite_true, ite_false] <;> regs) (r u) (0, 0),
    hstepF_iter]
  regs

/-- Division loop state `(q, e, rm)`. -/
def dmF (B : ℕ) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if p.2.1 - 1 = 0 then (p.1 + 1, B, 0) else (p.1, p.2.1 - 1, p.2.2 + 1)

theorem dmF_iter {B : ℕ} (hB : 0 < B) : ∀ n, (dmF B)^[n] (0, B, 0) = (n / B, B - n % B, n % B)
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

/-- `q := u / B`, `rm := u % B`, `u := 0` (`q e rm` zero on entry, `0 < B`; `z` for skip). -/
def divmod (u B q e rm z : ℕ) : St :=
  .seq (.add e B) (.seq (.rep u (.seq (.dec e) (.seq (.inc rm)
    (.ifz e (.seq (.inc q) (.seq (.clr rm) (.add e B))) (skip z))))) (.clr e))

set_option maxHeartbeats 4000000 in
theorem sem_divmod {u B q e rm z : ℕ} (h : [u, B, q, e, rm].Nodup) (hz : z ≠ u) (r : Regs)
    (hB : 0 < r B) (hq : r q = 0) (he : r e = 0) (hrm : r rm = 0) :
    sem (divmod u B q e rm z) r =
      update (update (update r u 0) q (r u / r B)) rm (r u % r B) := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at h
  obtain ⟨⟨huB, huq, hue, hurm⟩, ⟨hBq, hBe, hBrm⟩, ⟨hqe, hqrm⟩, herm⟩ := h
  have e1 : sem (.add e B) r = (fun n (p : ℕ × ℕ × ℕ) =>
      update (update (update (update r u n) q p.1) e p.2.1) rm p.2.2) (r u) (0, r B, 0) := by
    simp only [sem_add]; regs
  have hloop := sem_rep_eq (x := u)
    (b := .seq (.dec e) (.seq (.inc rm)
      (.ifz e (.seq (.inc q) (.seq (.clr rm) (.add e B))) (skip z))))
    (fun n (p : ℕ × ℕ × ℕ) => update (update (update (update r u n) q p.1) e p.2.1) rm p.2.2)
    (dmF (r B))
    (fun n a => by simp [update_of_ne hue, update_of_ne huq, update_of_ne hurm])
    (fun n p => by
      simp only [sem_seq, sem_dec, sem_inc, sem_ifz, sem_skip, sem_clr, sem_add, dmF]
      by_cases hp : p.2.1 - 1 = 0
      · simp only [update_apply, ite_eq_left rfl, ite_true, hp, ite_eq_right (Ne.symm hqe), ite_eq_right hqrm,
          ite_eq_right (Ne.symm herm)]
        regs
      · simp only [update_apply, ite_eq_left rfl, hp, ite_false, ite_eq_right herm]; regs)
    (r u) (0, r B, 0)
  show sem (.clr e) (sem (.rep u _) (sem (.add e B) r)) = _
  rw [e1, hloop, dmF_iter hB]
  simp only [sem_clr]
  have := Nat.mod_lt (r u) hB
  regs

end St
end BBB
