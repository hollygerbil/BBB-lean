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

open V2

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

private def AtCommand (A : List Pr) (P : List Bool) (b : ℤ) (start : GCfg (Fin 47))
    (w : List Bool) (Rt : List Pr) : Prop :=
  ∃ rd x ur, P.reverse.map Bool.not = rd ++ x :: ur ∧
    w = x :: (ur ++ rd) ∧ Rq start (CurC A rd (x :: ur) Rt b)

private theorem atNext {A : List Pr} {P : List Bool} {b : ℤ} {start : GCfg (Fin 47)}
    {w rd ur : List Bool} {Rt : List Pr}
    (hr : rd ≠ []) (hp : P.reverse.map Bool.not = rd ++ ur) (hw : w = ur ++ rd)
    (h : Rq start (Nx A rd ur Rt b)) : AtCommand A P b start w Rt := by
  cases ur with
  | nil =>
    cases rd with
    | nil => contradiction
    | cons x rd => exact ⟨[], x, rd, by simpa using hp, by simpa using hw, h⟩
  | cons x ur => exact ⟨rd, x, ur, hp, hw, h⟩

private theorem first_zero (w : List Bool) (h : false ∈ w) :
    ∃ t v, w = List.replicate t true ++ false :: v := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    cases x with
    | false => exact ⟨0, _, rfl⟩
    | true =>
      obtain ⟨t, v, hw⟩ := ih (by simpa using h)
      exact ⟨t+1, v, by rw [List.replicate_succ, List.cons_append, hw]⟩

private theorem firstCommand (A : List Pr) (P : List Bool) (x : Bool) (F : ℕ) (b : ℤ)
    (hn : ofBits P ≠ 0) :
    AtCommand A P b (Tstart A (P.map Bool.not) (uP x :: List.replicate F fuelP) b)
      (guest P) (Rr 0 [x] F) := by
  have hz : false ∈ P.reverse.map Bool.not := by
    by_contra h
    apply hn
    refine (ofBits_eq_zero_iff _).mpr ?_
    rintro (_ | _) hv
    · rfl
    · exact absurd (List.mem_map.mpr ⟨true, List.mem_reverse.mpr hv, rfl⟩) h
  obtain ⟨j, v, hp⟩ := first_zero _ hz
  refine atNext (rd := List.replicate j true ++ [false]) (ur := v)
    (by simp) (by simpa using hp) ?_ ?_
  · rw [guest, ite_eq_right hn, hp, guestWord_split, List.append_assoc]
  · exact startCycle A (P.map Bool.not) j v x _ b (by simpa using hp)

/-- The exceptional program without a physical zero performs one synthetic
delete. X restores the low flag, so the low bit is the placement cursor. -/
private theorem run_zero (A : List Pr) (P : List Bool) (x : Bool) (F : ℕ) (b : ℤ)
    (hn : ofBits P = 0) (hP : P ≠ []) :
    ∃ rd v ur, P.reverse.map Bool.not = rd ++ v :: ur ∧
      Rq (Tstart A (P.map Bool.not) (uP x :: List.replicate F fuelP) b)
        (zc .D b (fuelP :: blank :: cmdTape A rd v ur) (List.replicate F fuelP) true) := by
  obtain ⟨n, hl⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hP).ne'
  have hp : P = List.replicate (n+1) false := ofBits_inj (by simp [hl])
    (hn.trans ((ofBits_eq_zero_iff _).mpr (fun _ h => List.eq_of_mem_replicate h)).symm)
  subst P
  refine ⟨List.replicate n true, true, [], ?_, ?_⟩
  · rw [List.reverse_replicate, List.map_replicate, List.replicate_succ']
    rfl
  · rw [List.map_replicate]
    exact startAll A n x F b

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
  unfold guest; split <;> simp [guestWord]

private theorem run_to (A : List Pr) (P : List Bool) (F : ℕ) (b : ℤ) (hz : ofBits P ≠ 0) :
    ∀ n s, bN (guest P) n = some s → s.app ≤ F →
      AtCommand A P b (Tstart A (P.map Bool.not) (Sp :: List.replicate F fuelP) b)
        (cyclic (guest P) s.pc) (rightTape F s)
  | 0, s, h, _ => by
    simp only [bN, bRun, Option.some.injEq] at h
    subst s
    simpa [cyclic, bs0, rightTape] using firstCommand A P true F b hz
  | n + 1, s', h, hF => by
    rw [bN_succ] at h
    rcases hs : bN (guest P) n with _ | s
    · simp [hs] at h
    simp only [hs, Option.bind_some] at h
    have f := bstep_facts h
    have hF' : s.app ≤ F := by rcases f.2.2.2.1 with e | ⟨e, -⟩ <;> omega
    obtain ⟨rd, x, ur, hp, hw, ht⟩ := run_to A P F b hz n s hs hF'
    have hi := binv_run (program_ne P) n s hs
    obtain ⟨hc, rot⟩ := cycle_step hi.1 hw
    refine atNext (rd := rd ++ [x]) (ur := ur) (by simp) (by simpa using hp) ?_
      (ht.trans (micro A rd ur x (guest P) F b hi hc h hF))
    rw [f.1, nextPc, rot, List.append_assoc]

/-- When the queue empties, the cursor identifies the last operation for placement. -/
theorem run_halt (A : List Pr) (P : List Bool) (F : ℕ) (b : ℤ) {r : ℕ}
    (hh : HaltsWith (guest P) r) (hr : r ≤ F) (hP : P ≠ []) :
    ∃ rd v ur, P.reverse.map Bool.not = rd ++ v :: ur ∧
      Rq (Tstart A (P.map Bool.not) (Sp :: List.replicate F fuelP) b)
        (zc .D b (List.replicate (r+1) fuelP ++ blank :: cmdTape A rd v ur)
          (List.replicate (F-r) fuelP) true) := by
  by_cases hz : ofBits P = 0
  · rw [guest, ite_eq_left hz] at hh
    obtain rfl := halts_unique hh (halts_del [])
    exact run_zero A P true F b hz hP
  obtain ⟨n, s, hs, hst, rfl⟩ := hh
  obtain ⟨i1, i2, -⟩ := binv_run (program_ne P) n s hs
  obtain ⟨rd, x, ur, hp, hw, ht⟩ := run_to A P F b hz n s hs hr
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
      refine ⟨rd, false, ur, hp, ht.trans ?_⟩
      simpa [rightTape] using mHalt A rd ur app y (F-app) b
    | cons _ _ => simp at hst
  · cases y <;> simp at hst

/-- An attempted append with no fuel rolls back the queue. A high
physical one makes AG return to placement with the separator intact. -/
theorem run_exh (A : List Pr) (P : List Bool) (F : ℕ) (b : ℤ)
    (hn : ∀ r, r ≤ F → ¬ HaltsWith (guest P) r)
    (hh : (P.reverse.map Bool.not).head? = some true) :
    ∃ rd ur, P.reverse.map Bool.not = rd ++ true :: ur ∧
      Rq (Tstart A (P.map Bool.not) (Sp :: List.replicate F fuelP) b)
        (zc .D b (blank :: cmdTape A rd true ur) (List.replicate (F+2) fuelP) true) := by
  have hz : ofBits P ≠ 0 := by
    intro h
    apply hn 0 (Nat.zero_le _)
    rw [guest, ite_eq_left h]
    exact halts_del []
  rcases exhaust (guest P) (program_ne P) F with ⟨r, hr, hh⟩ | ⟨n, s, hs, happ, hc, hD⟩
  · exact absurd hh (hn r hr)
  obtain ⟨i1, -, i3⟩ := binv_run (program_ne P) n s hs
  obtain ⟨rd, x, ur, hp, hw, ht⟩ := run_to A P F b hz n s hs (le_of_eq happ)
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
    rw [← hp, hh]
  have h := mExh A rd ur (1 + F - (D.length + 1)) D b hhigh
  rw [show 1 + F - (D.length + 1) + 2 + D.length = F + 2 by omega] at h
  simpa [rightTape] using h

private theorem skipOnes (A : List Pr) (P : List Bool) (b : ℤ) (c : GCfg (Fin 47)) :
    ∀ n (w : List Bool),
      AtCommand A P b c (List.replicate n true ++ false :: w) (Rr 0 [false] 0) →
      ∃ rd v ur, P.reverse.map Bool.not = rd ++ v :: ur ∧
        Rq c (zc .D b (fuelP :: blank :: cmdTape A rd v ur) [] true)
  | 0, _, ⟨rd, x, ur, hp, hw, ht⟩ => by
    have : x = false := (List.cons.inj hw.symm).1
    subst x
    exact ⟨rd, false, ur, hp, ht.trans (mHalt A rd ur 0 false 0 b)⟩
  | n+1, w, ⟨rd, x, ur, hp, hw, ht⟩ => by
    rw [List.replicate_succ, List.cons_append] at hw
    obtain ⟨rfl, hw2⟩ := List.cons.inj hw.symm
    refine skipOnes A P b c n (w ++ [true]) ?_
    refine atNext (rd := rd ++ [true]) (ur := ur) (by simp) (by simpa using hp) ?_
      (ht.trans (mSkip A rd ur 0 [] 0 b))
    rw [← List.append_assoc, hw2, List.append_assoc, List.cons_append]

/-- With only one pair for placement the initial live value is zero.
The first delete therefore ends the guest, with no intervening append. -/
theorem run_short (A : List Pr) (P : List Bool) (b : ℤ) (hP : P ≠ []) :
    ∃ rd v ur, P.reverse.map Bool.not = rd ++ v :: ur ∧
      Rq (Tstart A (P.map Bool.not) [uP false] b)
        (zc .D b (fuelP :: blank :: cmdTape A rd v ur) [] true) := by
  by_cases hz : ofBits P = 0
  · exact run_zero A P false 0 b hz hP
  have h := firstCommand A P false 0 b hz
  obtain ⟨n, w, e⟩ := first_zero (guest P) (by simp [guest, hz, guestWord])
  rw [e] at h
  exact skipOnes A P b _ n w h

end BBB.Sub
