import BBB.IPTM

/-!
# A checked prefix with a growing gap requirement

`compile_correctC` / `sim_reachC` need one static gap bound for all leaves of a program.
At the start of INIT the gap is small, but every nonzero `dnz` widens it by two cells. Here a
Boolean checker `chk` runs the first `k` abstract steps, checking for each step that its leaf
needs at most `F + 2 · (nonzero dnz so far)`; its soundness gives the machine run of the
prefix (`sim_chk`) and splits off the prefix of a counted run (`CR_chk`).

`d2` / `stepD` are structural copies of `IPT.descend` / `IPT.step` (which is defined by
well-founded recursion), so the checker reduces by `decide` / `rfl`.
-/

namespace BBB
namespace IPT

def d2 : T → List Bool → Lf × List Bool
  | .nil, _ => (.halt, [])
  | .leaf l, _ => (l, [])
  | .cons a _, [] => ((d2 a []).1, false :: (d2 a []).2)
  | .cons a _, false :: p => ((d2 a p).1, false :: (d2 a p).2)
  | .cons _ b, true :: p => ((d2 b p).1, true :: (d2 b p).2)

theorem d2_eq : ∀ (t : T) (p : List Bool), d2 t p = descend t p
  | .nil, _ => by simp [d2, descend]
  | .leaf _, _ => by simp [d2, descend]
  | .cons a _, [] => by simp [d2, descend, d2_eq a []]
  | .cons a _, false :: p => by simp [d2, descend, d2_eq a p]
  | .cons _ b, true :: p => by simp [d2, descend, d2_eq b p]

def stepD (t : T) (c : Cfg) : Option (Cfg × Bool) :=
  match d2 t c.p with
  | (.inc x, p) => (brk 0 p).map fun p' => (⟨p', Function.update c.r x (c.r x + 1)⟩, false)
  | (.dnz x, p) =>
    if c.r x = 0 then (brk 1 p).map fun p' => (⟨p', c.r⟩, false)
    else (brk 0 p).map fun p' => (⟨p', Function.update c.r x (c.r x - 1)⟩, false)
  | (.brk k, p) => (brk k p).map fun p' => (⟨p', c.r⟩, false)
  | (.cont k, p) => some (⟨cont k p, c.r⟩, false)
  | (.beep, p) => (brk 0 p).map fun p' => (⟨p', c.r⟩, true)
  | (.halt, _) => none
  | (.exit _, _) => none

theorem stepD_eq (t : T) (c : Cfg) : stepD t c = step t c := by
  unfold stepD step; rw [d2_eq]
  rcases descend t c.p with ⟨l, p⟩; cases l <;> rfl

def grD (t : T) (c : Cfg) : ℕ :=
  match d2 t c.p with
  | (.dnz x, _) => if c.r x = 0 then 0 else 1
  | _ => 0

theorem grD_eq (t : T) (c : Cfg) : grD t c = gr t c := by
  unfold grD gr; rw [d2_eq]
  rcases descend t c.p with ⟨l, p⟩; cases l <;> rfl

/-- Run `k` steps, checking each leaf against `ok F` (with `F` growing by two per nonzero
`dnz`) and that the path never starts with `true`. -/
def chk (ok : ℕ → List Bool → Lf → Bool) (t : T) : ℕ → ℕ → Cfg → Option (Cfg × ℕ)
  | _, 0, c => some (c, 0)
  | F, k + 1, c =>
    match stepD t c with
    | some (c1, false) =>
      if ok F (d2 t c.p).2 (d2 t c.p).1 && c.p.head? != some true then
        (chk ok t (F + 2 * grD t c) k c1).map fun x => (x.1, grD t c + x.2)
      else none
    | _ => none

/-- The checked prefix of a counted run that ends on a path starting with `true`. -/
theorem CR_chk {ok : ℕ → List Bool → Lf → Bool} {t : T} {q : List Bool} :
    ∀ (k F : ℕ) (c c' : Cfg) (N : ℕ), chk ok t F k c = some (c', N) →
    ∀ {cE : Cfg} {M : ℕ}, CR t q c cE M → cE.p.head? = some true →
    ∃ M', M = N + M' ∧ CR t q c' cE M'
  | 0, F, c, c', N, h, cE, M, hr, _ => by
    simp only [chk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨M, by simp, hr⟩
  | k + 1, F, c, c', N, h, cE, M, hr, hE => by
    simp only [chk] at h
    split at h
    · rename_i c1 hs
      split_ifs at h with hok
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
      obtain ⟨⟨c2, N2⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [stepD_eq] at hs
      cases hr with
      | refl => exact absurd hE hok.2
      | tail hs' _ hr' =>
        rw [hs] at hs'
        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, -⟩ := hs'
        obtain ⟨M', hM', hc⟩ := CR_chk k _ _ _ _ h2 hr' hE
        exact ⟨M', by rw [hM', grD_eq]; ring, hc⟩
    · simp at h

end IPT

namespace IPTM

open Function BL Frag
open IPT (chk stepD_eq d2_eq grD_eq)

variable {P : Prog}

/-- The machine realises a checked prefix. -/
theorem sim_chk {t : IPT.T} (hden : Den P (.node P.root) t) {lay : List ℕ} (hnd : lay.Nodup)
    {ok : ℕ → List Bool → IPT.Lf → Bool}
    (hokS : ∀ F q l, ok F q l = true → LeafOK P lay F q l) :
    ∀ (k F : ℕ) (c c' : IPT.Cfg) (N : ℕ), chk ok t F k c = some (c', N) → IPT.Valid t c.p →
    ∀ g, F ≤ c.p.length + g →
    ∃ n g', Reach (mach P) (.node P.root) (tpc c.p 0 g (lay.map c.r) lay.length) 1 n (.node P.root)
      (tpc c'.p 0 g' (lay.map c'.r) lay.length) 1 ∧ F + 2 * N ≤ c'.p.length + g' ∧
      IPT.Valid t c'.p
  | 0, F, c, c', N, h, hv, g, hF => by
    simp only [chk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, g, by simpa using Reach.refl (mach P) _ _ 1, by simpa using hF, hv⟩
  | k + 1, F, c, c', N, h, hv, g, hF => by
    simp only [chk] at h
    split at h
    · rename_i c1 hs
      split_ifs at h with hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨c2, N2⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [stepD_eq] at hs
      rw [d2_eq] at hok
      have hok' : ∀ q l, IPT.sub t q = some (.leaf l) → q = (IPT.descend t c.p).2 →
          LeafOK P lay F q l := by
        intro q l hsq hq
        subst hq
        rcases IPT.sub_descend t c.p with h0 | ⟨h0, -⟩
        · rw [h0] at hsq
          simp only [Option.some.injEq, IPT.T.leaf.injEq] at hsq
          rw [← hsq]
          exact hokS _ _ _ hok.1
        · rw [h0] at hsq; simp at hsq
      obtain ⟨n1, g1, r1, h1⟩ := sim_stepG hden hnd (Pq := fun q => q = (IPT.descend t c.p).2)
        hok' rfl hv hs hF
      obtain ⟨n2, g2, r2, h2, hv2⟩ := sim_chk hden hnd hokS k _ _ _ _ h2 (IPT.step_valid hs) g1
        (by rw [grD_eq]; omega)
      refine ⟨_, _, r1.trans r2, ?_, hv2⟩
      rw [grD_eq] at h2 ⊢
      omega
    · simp at h

end IPTM
end BBB
