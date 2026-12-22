import BBB.SubPh1

/-!
# A beep with a lower bound on its distance from an earlier mark
-/

namespace BBB.Sub

def Ring (n : ℕ) (a c : GCfg (Fin 47)) : Prop :=
  ∃ x, Ra a x ∧ x.state = some qb ∧
    (∃ z, x.tape z = true ∧ z + n ≤ x.head) ∧ Ra x c

theorem Ring.ra {n : ℕ} {a c : GCfg (Fin 47)} (h : Ring n a c) : Ra a c := by
  obtain ⟨_, h, -, -, k⟩ := h
  exact h.trans k

theorem Ring.before {n : ℕ} {a x c : GCfg (Fin 47)} (h : Ring n x c) (p : Ra a x) :
    Ring n a c := by
  obtain ⟨y, h, hq, hz, k⟩ := h
  exact ⟨y, p.trans h, hq, hz, k⟩

theorem Ring.after {n : ℕ} {a x c : GCfg (Fin 47)} (h : Ring n a x) (p : Ra x c) :
    Ring n a c := by
  obtain ⟨y, h, hq, hz, k⟩ := h
  exact ⟨y, h, hq, hz, k.trans p⟩

theorem failD (l : List Pr) (b : ℤ) (n : ℕ)
    (hl : ∃ ks q tl, l = ks ++ q :: tl ∧ q.2 = true ∧ n ≤ ks.length) :
    Ring n (zc .D b l [] true) (zc .D b l [fuelP] true) := by
  rw [zc_blank]
  obtain ⟨ks, q, tl, rfl, hv, hn⟩ := hl
  refine ⟨zc .y b (ks ++ q :: tl) [fuelP] false, ⟨1, _, sVL (by rfl)⟩,
    by rw [zc_f]; rfl, ⟨b + 2 * tl.length + 1, ?_, ?_⟩, ⟨1, _, sFR (by rfl)⟩⟩
  · simpa [zc, List.reverse_append, hv] using
      (tapeOf_v b tl q (ks.reverse ++ [fuelP])).trans hv
  · simp [zc]
    omega

end BBB.Sub
