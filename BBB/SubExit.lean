import BBB.SubFail

/-!
# Placement, including the short record on exhaustion

A beep returns to the normal placement path two cells to the left.
The last spent pair provides a new separator and the blank pair becomes
a zero seed. Keeping a lower bound on the distance from the left marker
to the beep will control the growth of a round after its first failure.
-/

namespace BBB.Sub

def Ring (n : ℕ) (a c : GCfg (Fin 48)) : Prop :=
  ∃ x, Ra a x ∧ x.state = some qb ∧
    (∃ z, x.tape z = true ∧ z + n ≤ x.head) ∧ Ra x c

theorem Ring.ra {n : ℕ} {a c : GCfg (Fin 48)} (h : Ring n a c) : Ra a c := by
  obtain ⟨_, h, -, -, k⟩ := h
  exact h.trans k

theorem Ring.before {n : ℕ} {a x c : GCfg (Fin 48)} (h : Ring n x c) (p : Ra a x) :
    Ring n a c := by
  obtain ⟨y, h, hq, hz, k⟩ := h
  exact ⟨y, p.trans h, hq, hz, k⟩

theorem Ring.after {n : ℕ} {a x c : GCfg (Fin 48)} (h : Ring n a x) (p : Ra x c) :
    Ring n a c := by
  obtain ⟨y, h, hq, hz, k⟩ := h
  exact ⟨y, h, hq, hz, k.trans p⟩

theorem failD (l : List Pr) (b : ℤ) (n : ℕ) (hn : n ≤ l.length)
    (hl : ∃ ks, l = ks ++ [fuelP]) :
    Ring n (zc .D b (fuelP :: l) [] true)
      (zc .D b l [fuelP, blank] true) := by
  rw [zc_blank]
  refine ⟨zc .y b (fuelP :: l) [blank] false, ⟨1, _, sVL (by rfl)⟩, by rw [zc_f]; rfl,
    ⟨b+1, ?_, ?_⟩, ⟨1, _, sFL (by rfl)⟩⟩
  · obtain ⟨ks, rfl⟩ := hl
    simpa [zc, List.reverse_append] using
      tapeOf_v b [] fuelP (ks.reverse ++ [fuelP, blank])
  · simp [zc]
    omega

/-- Reuse a committed record. The machine sets the spent prefix and
the boundary to 11, restores the command flags, and finds the left
delimiter. It enters state Z1 on its value. -/
private theorem toLeft (A : List Pr) (rd ur : List Bool) (v : Bool)
    (n : ℕ) (x : Bool) (r : List Pr) (b : ℤ) :
    Rq (zc .D b (List.replicate n fuelP ++ blank :: (rd.map rP ++
      uP v :: (ur.map uP ++ fuelP :: A))) (fuelP :: rP x :: r) true)
    (zc .Z1 b A (fuelP :: ((rd ++ v :: ur).reverse.map uP ++
      List.replicate (n+1) Sp ++ blank :: uP x :: r)) true) := by
  stp; stp; stp
  refine kL (Xv := .H) (X := fun _ => .HD) (fun _ => Sp) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp
  refine kL (Xv := .J) (X := fun _ => .K) (fun p => uP p.2) (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp
  refine kL (Xv := .L) (X := fun _ => .M) id (by decide)
    (fun _ => by decide) (by rfl) (by decide) (by fa) ?_
  stp; stp
  exact Rq.fin rfl (by
    simp [blank, List.map_reverse, Function.comp_def, List.replicate_succ',
      List.append_assoc, rep_cons])

theorem placed (flag : Bool) (c : ℕ) (P rd ur : List Bool) (v : Bool)
    (n : ℕ) (x : Bool) (F : ℕ) (b : ℤ)
    (hp : P.reverse.map Bool.not ++ [false] = rd ++ v :: ur) :
    Rq (zc .D b (List.replicate n fuelP ++ blank :: (rd.map rP ++
      uP v :: (ur.map uP ++ fuelP :: leftPart flag c)))
      (fuelP :: rP x :: List.replicate F fuelP) true)
      (ready flag c (P ++ List.replicate (n+1) false) x F b) := by
  refine (toLeft _ rd ur v n x _ b).trans ?_
  rw [← hp]
  simp only [List.reverse_append, List.reverse_singleton,
    List.map_reverse, List.reverse_reverse, List.map_cons, List.append_assoc, List.cons_append]
  stp; stp; stp
  unfold ready
  exact Rq.fin rfl (by simp [List.append_assoc])

end BBB.Sub
