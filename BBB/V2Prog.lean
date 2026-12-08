import BBB.SLMacro2
import BBB.IPTG

/-!
# V2: the round program of the 242-state machine (definitions and basic lemmas)

Designed by Claude (Anthropic) under Alon Yuval's direction; see `notes/paper-proof-v2.md`.

The program is variant Xa of `tools/Nodes.lean` (`X.ROUNDof X.GHa`), with every `add x y`
written out as `addh x y` (explicit loops through the temporary `h` = 16, zero at every use), so
the program contains no `add` and is compiled with an unused temporary (26).
It satisfies `IPT.OkG 26` (proved below): every loop body leaves its counter alone, except the loop
over the codes, whose body reads the code from the counter and restores it (`rep5_pres`).

Registers: `x 0, t 1, f 3, Mc 5, A 6, D 8, P 9, b 10, cnt 12, tc 15, h 16, r 17, c 20`.
-/

namespace BBB
namespace V2

open St Function IPT

/-- `x := x + y` through the temporary `16` (zero on entry and exit). -/
def addh (x y : ℕ) : St := .seq (.rep y (.seq (.inc x) (.inc 16))) (.rep 16 (.inc y))

theorem iter_succ_zero : ∀ n : ℕ, (fun v : ℕ => v + 1)^[n] 0 = n
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply', iter_succ_zero n]

theorem sem_addh {x y : ℕ} (hxy : x ≠ y) (hx : x ≠ 16) (hy : y ≠ 16) (r : Regs) (h0 : r 16 = 0) :
    sem (addh x y) r = update r x (r x + r y) := by
  have e1 : sem (.rep y (.seq (.inc x) (.inc 16))) r =
      update (update (update r y 0) x (r x + r y)) 16 (r y) := by
    rw [show r = (fun n (v : ℕ) => update (update (update r y n) x (r x + v)) 16 v) (r y) 0 by
        simp [h0],
      sem_rep_eq (fun n (v : ℕ) => update (update (update r y n) x (r x + v)) 16 v) (· + 1)
        (fun n a => by simp [Function.update_apply, hy, hxy.symm])
        (fun n v => by simp only [sem_seq, sem_inc]; regs) (r y) 0]
    rw [iter_succ_zero]
    regs
  have e2 : ∀ s : Regs, sem (.rep 16 (.inc y)) s = update (update s y (s y + s 16)) 16 0 := by
    intro s
    rw [show s = (fun n (v : ℕ) => update (update s y (s y + v)) 16 n) (s 16) 0 by simp,
      sem_rep_eq (fun n (v : ℕ) => update (update s y (s y + v)) 16 n) (· + 1)
        (fun n a => by simp) (fun n v => by simp only [sem_inc]; regs) (s 16) 0]
    rw [iter_succ_zero]
    regs
  simp only [addh, sem_seq]
  rw [e1, e2]
  regs

/-- `u := u / 2` with the remainder in `17` (`16`, `17` zero on entry; `16` zero on exit). -/
def half' (u : ℕ) : St := .seq (half u 16 17) (.mv u 16)

theorem sem_half' {u : ℕ} (hu16 : u ≠ 16) (hu17 : u ≠ 17) (r : Regs) (h16 : r 16 = 0)
    (h17 : r 17 = 0) : sem (half' u) r = update (update r u (r u / 2)) 17 (r u % 2) := by
  simp only [half', sem_seq]
  rw [sem_half hu16 hu17 (by decide) r h16 h17]
  simp only [sem_mv]
  regs

def SK : St := .nop

/-! ## The program (variant Xa) -/

def HALFA : St := .ifz 16 (half' 6) SK
def SYM : St := .seq HALFA (.ifz 10 (.clr 17) (.seq (.ifzD 17 SK (addh 8 9)) (dbl 9 16)))
/-- At a halt: `x := max x cnt` (consuming `cnt`), `A := 0`, `b := 0` (the guest then spins). -/
def HALT : St := .seq (.mv 16 0)
  (.seq (.rep 12 (.seq (.ifz 16 SK (.dec 16)) (.inc 0))) (.seq (.mv 0 16)
  (.seq (.clr 6) (.clr 10))))
/-- The tail of START: `D := D / 2` was just done; wrap `A := code` if `A = 0`. -/
def WRAP : St := .seq (.mv 8 16) (.ifz 6 (addh 6 5) SK)
def START : St := .seq (.dec 9) (.ifz 9 HALT
  (.seq (.inc 9) (.seq (.clr 10) (.seq (half 9 16 10) (.seq (.mv 9 16)
  (.seq (half 8 16 10) WRAP))))))
def STARTs : St := .ifz 16 START SK
def APP : St := .seq HALFA (.ifzD 17 SYM STARTs)
def RUN : St := .seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9) (.seq STARTs
  (.seq (addh 15 1) (.seq (.rep 15 (.seq (.inc 12) APP))
  (.seq (.ifz 12 (.ifz 3 (.inc 3) SK) SK)
  (.seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.seq (.clr 10) (.clr 12)))))))))))
/-- One query: codes `m < 2 ^ 2 ^ x`; result (max halting microstep) in `x`, flag in `3`. -/
def GH : St := .seq (.inc 5) (.seq (.mv 15 0) (.seq (.rep 15 (dbl 5 16)) (.seq (.mv 15 5)
  (.seq (.inc 5) (.seq (.rep 15 (dbl 5 16)) (.rep 5 RUN))))))
def PASS : St := .ifz 20 (.seq (addh 20 0) (.rep 20 GH)) SK
/-- The round: `x := 3`; two passes; `x := 0`; `t := t + 1`. -/
def ROUND : St := .seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1))))))

/-! ## `OkG 26 ROUND` -/

/-- Register `x` unchanged in every state. -/
def Pres (x : ℕ) (s : St) : Prop := ∀ r, sem s r x = r x

theorem pres_of_notW {x : ℕ} {s : St} (h : ¬ s.W x) : Pres x s := fun r => sem_frame s r x h

theorem pres_seq {x : ℕ} {s t : St} (hs : Pres x s) (ht : Pres x t) : Pres x (.seq s t) :=
  fun r => by simp only [sem_seq, ht _, hs r]

theorem pres_ifz {x y : ℕ} {s t : St} (hs : Pres x s) (ht : Pres x t) : Pres x (.ifz y s t) :=
  fun r => by simp only [sem_ifz]; split_ifs; exacts [hs r, ht r]

theorem pres_ifzD {x y : ℕ} {s t : St} (hxy : x ≠ y) (hs : Pres x s) (ht : Pres x t) :
    Pres x (.ifzD y s t) :=
  fun r => by simp only [sem_ifzD]; split_ifs; exacts [hs r, by rw [ht]; simp [hxy]]

theorem pres_rep {x y : ℕ} {b : St} (hxy : x ≠ y) (hb : Pres x b) : Pres x (.rep y b) := by
  intro r
  simp only [sem]
  generalize r y = n
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, hb]; simp [hxy]

theorem pres_WRAP : Pres 5 WRAP := by
  intro r
  simp only [WRAP, sem_seq, sem_mv, sem_ifz, SK]
  split_ifs
  · rw [sem_addh (by decide) (by decide) (by decide) _ (by simp)]; simp
  · simp

theorem pres_START : Pres 5 START := by
  unfold START
  refine pres_seq (pres_of_notW (by simp [St.W])) (pres_ifz (pres_of_notW (by simp [HALT, St.W, SK]))
    (pres_seq (pres_of_notW (by simp [St.W])) (pres_seq (pres_of_notW (by simp [St.W]))
    (pres_seq (pres_of_notW (by simp [half, St.W])) (pres_seq (pres_of_notW (by simp [St.W]))
    (pres_seq (pres_of_notW (by simp [half, St.W])) pres_WRAP))))))

theorem pres_STARTs : Pres 5 STARTs := pres_ifz pres_START (pres_of_notW (by simp [SK, St.W]))

theorem pres_APP : Pres 5 APP :=
  pres_seq (pres_of_notW (by simp [HALFA, half', half, SK, St.W]))
    (pres_ifzD (by decide) (pres_of_notW (by simp [SYM, HALFA, half', half, SK, addh, dbl, St.W]))
      pres_STARTs)

theorem pres_RUN : Pres 5 RUN := by
  unfold RUN
  refine pres_seq (pres_of_notW (by simp [St.W])) (pres_seq (pres_of_notW (by simp [St.W]))
    (pres_seq (pres_of_notW (by simp [St.W])) (pres_seq pres_STARTs
    (pres_seq (pres_of_notW (by simp [addh, St.W])) (pres_seq
      (pres_rep (by decide) (pres_seq (pres_of_notW (by simp [St.W])) pres_APP))
    (pres_of_notW (by simp [SK, St.W])))))))

/-- Bool checker for `OkG`, with `rep 5 RUN` as the one semantic exception. -/
def addFreeB : St → Bool
  | .add _ _ => false
  | .seq s t => addFreeB s && addFreeB t
  | .rep _ b => addFreeB b
  | .ifz _ s t => addFreeB s && addFreeB t
  | .ifzD _ s t => addFreeB s && addFreeB t
  | _ => true

theorem addFree_of {s : St} : addFreeB s = true → AddFree s := by
  induction s with
  | add _ _ => simp [addFreeB]
  | seq s t ihs iht => simp only [addFreeB, Bool.and_eq_true]; exact fun h => ⟨ihs h.1, iht h.2⟩
  | rep _ b ih => exact ih
  | ifz _ s t ihs iht => simp only [addFreeB, Bool.and_eq_true]; exact fun h => ⟨ihs h.1, iht h.2⟩
  | ifzD _ s t ihs iht => simp only [addFreeB, Bool.and_eq_true]; exact fun h => ⟨ihs h.1, iht h.2⟩
  | _ => intro _; trivial

def okGB (S : ℕ) : St → Bool
  | .inc x => decide (x < S)
  | .nop => true
  | .dec x => decide (x < S)
  | .clr x => decide (x < S)
  | .add x y => decide (x < S) && decide (y < S) && !(x == y)
  | .mv x y => decide (x < S) && decide (y < S) && !(x == y)
  | .mv2 x y => decide (x < S) && decide (y < S) && !(x == y)
  | .seq s t => okGB S s && okGB S t
  | .rep x b => decide (x < S) && okGB S b && (!(wB b x) || (decide (x = 5 ∧ b = RUN)))
  | .ifz x s t => decide (x < S) && okGB S s && okGB S t
  | .ifzD x s t => decide (x < S) && okGB S s && okGB S t && !(wB t x)

theorem OkG_of_okGB {S : ℕ} : ∀ {s : St}, okGB S s = true → OkG S s
  | .inc x, h => by simpa [okGB, OkG] using h
  | .nop, _ => trivial
  | .dec x, h => by simpa [okGB, OkG] using h
  | .clr x, h => by simpa [okGB, OkG] using h
  | .add x y, h => by simp [okGB, OkG] at h ⊢; omega
  | .mv x y, h => by simp [okGB, OkG] at h ⊢; omega
  | .mv2 x y, h => by simp [okGB, OkG] at h ⊢; omega
  | .seq s t, h => by
    simp only [okGB, Bool.and_eq_true] at h; exact ⟨OkG_of_okGB h.1, OkG_of_okGB h.2⟩
  | .rep x b, h => by
    simp only [okGB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    refine ⟨h.1.1, OkG_of_okGB h.1.2, ?_⟩
    rcases h.2 with hw | ⟨rfl, rfl⟩
    · exact .inl fun hW => by rw [W_of_wB hW] at hw; exact absurd hw (by simp)
    · exact .inr ⟨addFree_of (by decide), pres_RUN⟩
  | .ifz x s t, h => by
    simp only [okGB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, OkG_of_okGB h.1.2, OkG_of_okGB h.2⟩
  | .ifzD x s t, h => by
    simp only [okGB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact ⟨h.1.1.1, OkG_of_okGB h.1.1.2, OkG_of_okGB h.1.2⟩

theorem okG_ROUND : OkG 26 ROUND := OkG_of_okGB (by decide)

end V2
end BBB
