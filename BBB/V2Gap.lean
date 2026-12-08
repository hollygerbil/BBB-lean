import BBB.IPGap

/-!
# A checked prefix that may leave its subtree

Designed by Claude (Anthropic) under Alon Yuval's direction.
`chk2` is `IPT.chk` without the condition that the path stays in the first subtree; a reach to
a stuck configuration can then be continued from the end of the prefix (`Reach_chk2`, by
determinism), and the machine realises the prefix (`sim_chk2`).
-/

namespace BBB
namespace IPT

def chk2 (ok : ℕ → List Bool → Lf → Bool) (t : T) : ℕ → ℕ → Cfg → Option (Cfg × ℕ)
  | _, 0, c => some (c, 0)
  | F, k + 1, c =>
    match stepD t c with
    | some (c1, false) =>
      if ok F (d2 t c.p).2 (d2 t c.p).1 then
        (chk2 ok t (F + 2 * grD t c) k c1).map fun x => (x.1, grD t c + x.2)
      else none
    | _ => none

theorem Reach_chk2 {ok : ℕ → List Bool → Lf → Bool} {t : T} :
    ∀ (k F : ℕ) (c c' : Cfg) (N : ℕ), chk2 ok t F k c = some (c', N) →
    ∀ {cE : Cfg}, Reach t c cE → step t cE = none → Reach t c' cE
  | 0, F, c, c', N, h, cE, hr, _ => by
    simp only [chk2, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hr
  | k + 1, F, c, c', N, h, cE, hr, hE => by
    simp only [chk2] at h
    split at h
    · rename_i c1 hs
      split_ifs at h with hok
      obtain ⟨⟨c2, N2⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [stepD_eq] at hs
      cases hr with
      | refl => rw [hs] at hE; simp at hE
      | tail hs' hr' =>
        rw [hs] at hs'
        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, -⟩ := hs'
        exact Reach_chk2 k _ _ _ _ h2 hr' hE
    · simp at h

end IPT

namespace IPTM

open Function BL Frag
open IPT (chk2 stepD_eq d2_eq grD_eq)

variable {P : Prog}

/-- The machine realises a checked prefix. -/
theorem sim_chk2 {t : IPT.T} (hden : Den P (.node P.root) t) {lay : List ℕ} (hnd : lay.Nodup)
    {ok : ℕ → List Bool → IPT.Lf → Bool}
    (hokS : ∀ F q l, ok F q l = true → LeafOK P lay F q l) :
    ∀ (k F : ℕ) (c c' : IPT.Cfg) (N : ℕ), chk2 ok t F k c = some (c', N) → IPT.Valid t c.p →
    ∀ g, F ≤ c.p.length + g →
    ∃ n g', Reach (mach P) (.node P.root) (tpc c.p 0 g (lay.map c.r) lay.length) 1 n (.node P.root)
      (tpc c'.p 0 g' (lay.map c'.r) lay.length) 1 ∧ F + 2 * N ≤ c'.p.length + g' ∧
      IPT.Valid t c'.p
  | 0, F, c, c', N, h, hv, g, hF => by
    simp only [chk2, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, g, by simpa using Reach.refl (mach P) _ _ 1, by simpa using hF, hv⟩
  | k + 1, F, c, c', N, h, hv, g, hF => by
    simp only [chk2] at h
    split at h
    · rename_i c1 hs
      split_ifs at h with hok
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
          exact hokS _ _ _ hok
        · rw [h0] at hsq; simp at hsq
      obtain ⟨n1, g1, r1, h1⟩ := sim_stepG hden hnd (Pq := fun q => q = (IPT.descend t c.p).2)
        hok' rfl hv hs hF
      obtain ⟨n2, g2, r2, h2, hv2⟩ := sim_chk2 hden hnd hokS k _ _ _ _ h2 (IPT.step_valid hs) g1
        (by rw [grD_eq]; omega)
      refine ⟨_, _, r1.trans r2, ?_, hv2⟩
      rw [grD_eq] at h2 ⊢
      omega
    · simp at h

end IPTM
end BBB
