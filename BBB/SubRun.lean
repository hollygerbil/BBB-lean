import BBB.SubPh3
import BBB.SubExh

/-!
# The machine runs the cyclic guest

The guest begins immediately after the first zero of the physical
program in reverse order. The logical and physical program counters
therefore wrap at different places. The invariant in `AtCommand` compares
the entire cyclic word starting at the current command.
-/

namespace BBB.Sub

private def cyclic (p : List Bool) (pc : ℕ) := p.drop pc ++ p.take pc

private theorem cycle_step {p : List Bool} {pc : ℕ} {x : Bool} {xs : List Bool}
    (h : pc < p.length) (hc : cyclic p pc = x :: xs) :
    p.getD pc false = x ∧ cyclic p (nx p (pc + 1)) = xs ++ [x] := by
  unfold cyclic at hc ⊢
  rw [List.drop_eq_getElem_cons h, List.cons_append] at hc
  obtain ⟨rfl, rfl⟩ := List.cons.inj hc
  refine ⟨List.getD_eq_getElem _ _ h, ?_⟩
  unfold nx
  split
  · rw [List.take_add_one, List.getElem?_eq_getElem h]
    simp
  · have he : pc + 1 = p.length := by omega
    simp [he]

private def AtCommand (A : List Pr) (P : List Bool) (b : ℤ) (start : GCfg (Fin 49))
    (w : List Bool) (Rt : List Pr) : Prop :=
  ∃ rd x ur, P.reverse.map Bool.not ++ [false] = rd ++ x :: ur ∧
    w = x :: (ur ++ rd) ∧ Rq start (CurC A rd (x :: ur) Rt b)

private theorem atNext {A : List Pr} {P : List Bool} {b : ℤ} {start : GCfg (Fin 49)}
    {w rd ur : List Bool} {Rt : List Pr}
    (hp : P.reverse.map Bool.not ++ [false] = rd ++ ur) (hw : w = ur ++ rd)
    (h : Rq start (Nx A rd ur Rt b)) : AtCommand A P b start w Rt := by
  cases ur with
  | nil =>
    cases rd with
    | nil => simp at hp
    | cons x rd => exact ⟨[], x, rd, by simpa using hp, by simpa using hw, h⟩
  | cons x ur => exact ⟨rd, x, ur, hp, hw, h⟩

private theorem first_zero (w : List Bool) :
    ∃ t v, w ++ [false] = List.replicate t true ++ false :: v := by
  induction w with
  | nil => exact ⟨0, [], rfl⟩
  | cons x w ih =>
    cases x with
    | false => exact ⟨0, _, rfl⟩
    | true =>
      obtain ⟨t, v, h⟩ := ih
      exact ⟨t+1, v, by rw [List.replicate_succ, List.cons_append, List.cons_append, h]⟩

private theorem firstCommand (A : List Pr) (P : List Bool) (x : Bool) (F : ℕ) (b : ℤ) :
    AtCommand A P b (Tstart A (P.map Bool.not) (uP x :: List.replicate F fuelP) b)
      (guest P) (Rr 0 [x] F) := by
  obtain ⟨j, v, hp⟩ := first_zero (P.reverse.map Bool.not)
  refine atNext (rd := List.replicate j true ++ [false]) (ur := v)
    (by simpa using hp) ?_ ?_
  · rw [guest, hp, guestWord_split, List.append_assoc]
  · exact startCycle A (P.map Bool.not) j v x _ b (by simpa using hp)

private def rightTape (F : ℕ) (s : BS) :=
  Rr (1 + s.app - s.D.length) s.D (F - s.app)

/-- One guest command, with enough fuel for its output. -/
private theorem micro (A : List Pr) (rd ur : List Bool) (x : Bool) (p : List Bool)
    (F : ℕ) (b : ℤ) {s s' : BS} (hi : BInv p s)
    (hx : p.getD s.pc false = x) (h : bstep p s = some s') (hF : s'.app ≤ F) :
    Rq (CurC A rd (x :: ur) (rightTape F s) b)
      (Nx A (rd ++ [x]) ur (rightTape F s') b) := by
  obtain ⟨pc, D, app⟩ := s
  obtain ⟨-, -, i3⟩ := hi
  simp only at hx i3
  unfold bstep at h
  simp only [hx] at h
  unfold rightTape
  cases x
  · rcases D with _ | ⟨a, _ | ⟨y, D⟩⟩ <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    simp only [List.length_cons] at i3 ⊢
    rw [show 1 + app - (D.length + 1) = (1 + app - (D.length + 1 + 1)) + 1 by omega]
    exact mDel A rd ur _ a y D (F - app) b
  · rcases D with _ | ⟨a, D⟩
    · simp at h
    cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at h <;>
      subst h
    · exact mSkip A rd ur _ D (F - app) b
    · simp only [List.length_cons, List.length_append, List.length_map, List.length_nil] at i3 hF ⊢
      rw [show F - app = (F - (app + 1)) + 1 by omega,
        show 1 + (app + 1) - (D.length + 1 + 1) = 1 + app - (D.length + 1) by omega]
      exact mApp A rd ur _ D (F - (app + 1)) b

private theorem program_ne (P : List Bool) : guest P ≠ [] := by
  simp [guest, guestWord]

private theorem run_to (A : List Pr) (P : List Bool) (F : ℕ) (b : ℤ) :
    ∀ n s, bN (guest P) n = some s → s.app ≤ F →
      AtCommand A P b (Tstart A (P.map Bool.not) (Sp :: List.replicate F fuelP) b)
        (cyclic (guest P) s.pc) (rightTape F s)
  | 0, s, h, _ => by
    simp only [bN, bRun, Option.some.injEq] at h
    subst s
    simpa [cyclic, bs0, rightTape] using firstCommand A P true F b
  | n + 1, s', h, hF => by
    rw [bN_succ] at h
    rcases hs : bN (guest P) n with _ | s
    · simp [hs] at h
    simp only [hs, Option.bind_some] at h
    have f := bstep_facts h
    have hF' : s.app ≤ F := by rcases f.2.2.2.1 with e | ⟨e, -⟩ <;> omega
    obtain ⟨rd, x, ur, hp, hw, ht⟩ := run_to A P F b n s hs hF'
    have hi := binv_run (program_ne P) n s hs
    obtain ⟨hc, rot⟩ := cycle_step hi.1 hw
    refine atNext (rd := rd ++ [x]) (ur := ur) (by simpa using hp) ?_
      (ht.trans (micro A rd ur x (guest P) F b hi hc h hF))
    rw [f.1, nextPc, rot, List.append_assoc]

/-- If the queue empties, the cursor points to a physical zero. -/
theorem run_halt (A : List Pr) (P : List Bool) (F : ℕ) (b : ℤ) {r : ℕ}
    (hh : HaltsWith (guest P) r) (hr : r ≤ F) :
    ∃ rd ur, P.reverse.map Bool.not ++ [false] = rd ++ false :: ur ∧
      Rq (Tstart A (P.map Bool.not) (Sp :: List.replicate F fuelP) b)
        (zc .D b (List.replicate (r+1) fuelP ++ blank :: cmdTape A rd false ur)
          (List.replicate (F-r) fuelP) true) := by
  obtain ⟨n, s, hs, hst, rfl⟩ := hh
  obtain ⟨i1, i2, -⟩ := binv_run (program_ne P) n s hs
  obtain ⟨rd, x, ur, hp, hw, ht⟩ := run_to A P F b n s hs hr
  have hc := (cycle_step i1 hw).1
  obtain ⟨pc, D, app⟩ := s
  simp only at hc i2 ht ⊢
  unfold bstep at hst
  simp only [hc] at hst
  rcases D with _ | ⟨y, D⟩
  · exact absurd rfl i2
  cases x
  · cases D with
    | nil =>
      refine ⟨rd, ur, hp, ht.trans ?_⟩
      simpa [rightTape] using mHalt A rd ur app y (F-app) b
    | cons _ _ => simp at hst
  · cases y <;> simp at hst

/-- An attempted append with no fuel rolls back the queue. A high
physical one makes AG return to placement with the separator intact. -/
theorem run_exh (A : List Pr) (P : List Bool) (F : ℕ) (b : ℤ)
    (hn : ∀ r, r ≤ F → ¬ HaltsWith (guest P) r)
    (hh : (P.reverse.map Bool.not).head? = some true) :
    ∃ rd ur, P.reverse.map Bool.not ++ [false] = rd ++ true :: ur ∧
      Rq (Tstart A (P.map Bool.not) (Sp :: List.replicate F fuelP) b)
        (zc .D b (blank :: cmdTape A rd true ur) (List.replicate (F+2) fuelP) true) := by
  rcases exhaust (guest P) (program_ne P) F with ⟨r, hr, hh⟩ | ⟨n, s, hs, happ, hc, hD⟩
  · exact absurd hh (hn r hr)
  obtain ⟨i1, -, i3⟩ := binv_run (program_ne P) n s hs
  obtain ⟨rd, x, ur, hp, hw, ht⟩ := run_to A P F b n s hs (le_of_eq happ)
  have hx : x = true := (cycle_step i1 hw).1.symm.trans hc
  subst x
  refine ⟨rd, ur, hp, ht.trans ?_⟩
  obtain ⟨pc, D, app⟩ := s
  simp only at i3 happ hD ⊢
  subst app
  rcases D with _ | ⟨y, D⟩
  · simp at hD
  simp only [List.head?_cons, Option.some.injEq] at hD
  subst y
  simp only [List.length_cons] at i3
  have hhigh : (rd ++ true :: ur).head? = some true := by
    rw [← hp, List.head?_append, hh]
    rfl
  have h := mExh A rd ur (1 + F - (D.length + 1)) D b hhigh
  rw [show 1 + F - (D.length + 1) + 2 + D.length = F + 2 by omega] at h
  simpa [rightTape] using h

private theorem skipOnes (A : List Pr) (b : ℤ) :
    ∀ rd ur : List Bool, ur.getLast? = some false →
      ∃ t v, rd ++ ur = t ++ false :: v ∧
        Rq (CurC A rd ur (Rr 0 [false] 0) b)
          (zc .D b (fuelP :: blank :: cmdTape A t false v) [] true)
  | _, [], h => by simp at h
  | rd, false :: v, _ => ⟨rd, v, rfl, mHalt A rd v 0 false 0 b⟩
  | _, [true], h => by simp at h
  | rd, true :: y :: ys, h => by
    obtain ⟨t, v, he, ht⟩ := skipOnes A b (rd ++ [true]) (y :: ys) h
    exact ⟨t, v, by simpa using he, (mSkip A rd (y :: ys) 0 [] 0 b).trans ht⟩

/-- With only one pair for placement the initial live value is zero.
The first delete therefore ends the guest, with no intervening append. -/
theorem run_short (A : List Pr) (P : List Bool) (b : ℤ) :
    ∃ rd ur, P.reverse.map Bool.not ++ [false] = rd ++ false :: ur ∧
      Rq (Tstart A (P.map Bool.not) [uP false] b)
        (zc .D b (fuelP :: blank :: cmdTape A rd false ur) [] true) := by
  obtain ⟨rd, x, ur, hp, -, ht⟩ := firstCommand A P false 0 b
  have hl : (x :: ur).getLast? = some false := by
    have he := congrArg List.getLast? hp
    simpa [List.getLast?_append] using he.symm
  obtain ⟨t, v, he, k⟩ := skipOnes A b rd (x :: ur) hl
  exact ⟨t, v, hp.trans he, ht.trans k⟩

end BBB.Sub
