import BBB.V2Embed1

/-!
# V2, embedding layer 1b: a cyclic tag system as a G-machine (parity trick)

Designed by Claude (Anthropic) under Alon Yuval's direction.

CTS: appendants `apps` (`p ≥ 1` of them), data `D`, pointer `j`: pop `x`, append `apps[j]` if
`x`, `j := j + 1 mod p`; halted when the data is empty. G-machine: every bit doubled (`x 0`),
appendant list `encd w :: [encd a0, [], encd a1, [], ..., [], encd a_{p-1}]` (length `2p`).
Two G-steps per CTS step; the data appendant `encd w` is only ever decided by pad bits.
-/

namespace BBB
namespace V2

def encd (l : List Bool) : List Bool := l.flatMap (fun x => [x, false])

@[simp] theorem encd_nil : encd [] = [] := rfl
@[simp] theorem encd_cons (x : Bool) (l : List Bool) : encd (x :: l) = x :: false :: encd l := rfl
theorem encd_append (l l' : List Bool) : encd (l ++ l') = encd l ++ encd l' := by
  simp [encd]

def CTSstep (apps : List (List Bool)) (c : ℕ × List Bool) : Option (ℕ × List Bool) :=
  match c.2 with
  | [] => none
  | x :: D => some ((c.1 + 1) % apps.length, D ++ if x then apps.getD c.1 [] else [])

def CTSrun (apps : List (List Bool)) (w : List Bool) : ℕ → Option (ℕ × List Bool)
  | 0 => some (0, w)
  | k + 1 => (CTSrun apps w k).bind (CTSstep apps)

/-- The appendant list of the G-machine. -/
def βsOf (apps : List (List Bool)) (w : List Bool) : List (List Bool) :=
  encd w :: (List.range (2 * apps.length - 1)).map
    (fun j => if j % 2 = 0 then encd (apps.getD (j / 2) []) else [])

theorem βsOf_length {apps : List (List Bool)} (hp : 1 ≤ apps.length) (w : List Bool) :
    (βsOf apps w).length = 2 * apps.length := by
  simp [βsOf]; omega

theorem βsOf_odd {apps : List (List Bool)} (w : List Bool) {j : ℕ} (hj : j < apps.length) :
    (βsOf apps w).getD (2 * j + 1) [] = encd (apps.getD j []) := by
  have : 2 * j < 2 * apps.length - 1 := by omega
  simp [βsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this,
    Nat.mul_mod_right, Nat.mul_div_cancel_left]

theorem βsOf_even {apps : List (List Bool)} (w : List Bool) {j : ℕ} (hj : j + 1 < apps.length) :
    (βsOf apps w).getD (2 * j + 2) [] = [] := by
  have : 2 * j + 1 < 2 * apps.length - 1 := by omega
  have hodd : (2 * j + 1) % 2 = 1 := by omega
  simp [βsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this, hodd]

theorem βsOf_zero (apps : List (List Bool)) (w : List Bool) : (βsOf apps w).getD 0 [] = encd w := by
  simp [βsOf]

theorem Grun_succ (βs : List (List Bool)) (k : ℕ) :
    Grun βs (k + 1) = (Grun βs k).bind fun c => Gstep βs c.1 c.2.1 c.2.2 := rfl

section sim
variable {apps : List (List Bool)} (hp : 1 ≤ apps.length) (w : List Bool)
include hp

/-- From an aligned G-state (real bit `x` decided, pad next): the first G-step. -/
theorem G_first {j : ℕ} (hj : j < apps.length) (D : List Bool) (x : Bool) :
    Gstep (βsOf apps w) (2 * j + 1) (false :: encd D) x =
      some ((2 * j + 2) % (2 * apps.length), encd (D ++ if x then apps.getD j [] else []), false) := by
  unfold Gstep
  rw [βsOf_odd w hj, βsOf_length hp]
  cases x <;> simp [encd_append]

/-- The second G-step (pad bit `false`: nothing appended), then pop the next real bit. -/
theorem G_second {j : ℕ} (hj : j < apps.length) (E : List Bool) :
    Gstep (βsOf apps w) ((2 * j + 2) % (2 * apps.length)) (encd E) false =
      match E with
      | [] => none
      | y :: E' => some (2 * ((j + 1) % apps.length) + 1, false :: encd E', y) := by
  have e : ((2 * j + 2) % (2 * apps.length) + 1) % (2 * apps.length) =
      2 * ((j + 1) % apps.length) + 1 := by
    by_cases hl : j + 1 < apps.length
    · rw [Nat.mod_eq_of_lt (show 2 * j + 2 < 2 * apps.length by omega),
        Nat.mod_eq_of_lt (show 2 * j + 2 + 1 < 2 * apps.length by omega), Nat.mod_eq_of_lt hl]
      ring
    · have h1 : j + 1 = apps.length := by omega
      rw [show 2 * j + 2 = 2 * apps.length by omega, Nat.mod_self, h1, Nat.mod_self,
        Nat.mod_eq_of_lt (by omega)]
  unfold Gstep
  cases E with
  | nil => simp
  | cons y E' => simp [βsOf_length hp, e]

theorem Grun_aligned : ∀ k j x D, CTSrun apps w k = some (j, x :: D) →
    Grun (βsOf apps w) (2 * k + 1) = some (2 * j + 1, false :: encd D, x)
  | 0, j, x, D, h => by
    simp only [CTSrun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Grun, Option.bind_some]
    unfold Gstep
    rw [βsOf_zero, βsOf_length hp]
    simp [Nat.mod_eq_of_lt (show 1 < 2 * apps.length by omega)]
  | k + 1, j, x, D, h => by
    simp only [CTSrun, Option.bind_eq_some_iff] at h
    obtain ⟨⟨j0, D0⟩, h1, h2⟩ := h
    cases D0 with
    | nil => simp [CTSstep] at h2
    | cons x0 D0 =>
      have hG := Grun_aligned k j0 x0 D0 h1
      have hj0 : j0 < apps.length := by
        rcases k with _ | k
        · simp only [CTSrun, Option.some.injEq, Prod.mk.injEq] at h1; omega
        · simp only [CTSrun, Option.bind_eq_some_iff] at h1
          obtain ⟨c, _, hc⟩ := h1
          unfold CTSstep at hc
          split at hc
          · simp at hc
          · simp only [Option.some.injEq, Prod.mk.injEq] at hc
            rw [← hc.1]; exact Nat.mod_lt _ (by omega)
      simp only [CTSstep, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨hj, hD⟩ := h2
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Grun_succ, Grun_succ, hG,
        Option.bind_some]
      simp only
      rw [G_first hp w hj0, Option.bind_some]
      simp only
      rw [hD, G_second hp w hj0, hj]

end sim

/-- **Layer 1b.** If the CTS has empty data after `k` steps, the guest with code
`codeOf (βsOf apps w)` halts, with halting time at least `k`. -/
theorem guest_of_CTS {apps : List (List Bool)} (hp : 1 ≤ apps.length) (w : List Bool) {k j : ℕ}
    (h : CTSrun apps w k = some (j, [])) :
    (∃ i, HaltsBy (codeOf (βsOf apps w)) i) ∧ k ≤ ht (codeOf (βsOf apps w)) := by
  have hne : βsOf apps w ≠ [] := by simp [βsOf]
  rcases k with _ | k
  · simp only [CTSrun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    have := guest_halts hne (k := 0) (c := (0, [], true)) rfl (by
      unfold Gstep; rw [βsOf_zero]; simp)
    exact ⟨this.1, Nat.zero_le _⟩
  · simp only [CTSrun, Option.bind_eq_some_iff] at h
    obtain ⟨⟨j0, D0⟩, h1, h2⟩ := h
    cases D0 with
    | nil => simp [CTSstep] at h2
    | cons x0 D0 =>
      have hG := Grun_aligned hp w k j0 x0 D0 h1
      have hj0 : j0 < apps.length := by
        rcases k with _ | k
        · simp only [CTSrun, Option.some.injEq, Prod.mk.injEq] at h1; omega
        · simp only [CTSrun, Option.bind_eq_some_iff] at h1
          obtain ⟨c, _, hc⟩ := h1
          unfold CTSstep at hc
          split at hc
          · simp at hc
          · simp only [Option.some.injEq, Prod.mk.injEq] at hc
            rw [← hc.1]; exact Nat.mod_lt _ (by omega)
      simp only [CTSstep, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨_, hD⟩ := h2
      have hG2 : Grun (βsOf apps w) (2 * k + 1 + 1) =
          some ((2 * j0 + 2) % (2 * apps.length), encd [], false) := by
        rw [Grun_succ, hG, Option.bind_some]; simp only
        rw [G_first hp w hj0, hD]
      have := guest_halts hne hG2 (by simp only; rw [G_second hp w hj0])
      exact ⟨this.1, by omega⟩

end V2
end BBB
