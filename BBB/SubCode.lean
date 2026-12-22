import BBB.SubPh4
import BBB.SubRun
import BBB.SubChain

/-!
# sub100: one abstract step (`fstep`) on the machine

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 52-state construction by Codex (OpenAI).

A code starts in `CS s k f b` with `k` marked pairs. On rollback a new pair
of tape replaces the single pair retained in the record. A single free pair
allows a placement but leaves the new seed at zero.
-/

namespace BBB
namespace Sub

open V2

theorem marks_app (X U : List Bool) : marks (X ++ U) U.length = X.map rP ++ U.map uP := by
  simp [marks]

theorem cs_eq (s : St) (X U : List Bool) (hX : s.P ++ [false] = X ++ U) (fu : ℕ) (b : ℤ) :
    CS s U.length fu b = zc .PlRv b ((s.com.map rP).reverse ++ Sp :: ((U.map uP).reverse ++
      (X.map rP).reverse ++ Sp :: (s.C.map uP).reverse ++ [(false, s.flag)]))
      (List.replicate fu fuelP) true := by
  unfold CS pre; rw [hX, marks_app]; simp

theorem pre_length (s : St) (k : ℕ) :
    (pre s k).length = s.C.length + s.P.length + s.com.length + 4 := by
  simp [pre, marks]; omega

/-- If the queue empties, its last command was zero. Identify the exact
unmarked prefix and the marked suffix for the next placement. -/
theorem run_halt (A : List Pr) {p : List Bool} (hp : p ≠ []) (hl : p.getLast? = some false)
    (m F : ℕ) (b : ℤ) {r : ℕ} (hh : HaltsWith p r) (hr : r ≤ F) :
    ∃ rd ur, p = rd ++ false :: ur ∧
      Rq (CurB A p m F b bs0) (zc .PlRv b (List.replicate (r+1) fuelP ++ blank ::
        (List.replicate m fuelP ++ Sp :: cmdTape A rd false ur))
        (List.replicate (F - r) fuelP) true) := by
  obtain ⟨n, s, hs, hst, rfl⟩ := hh
  obtain ⟨i1, i2, i3⟩ := binv_run hp n s hs
  have h1 := run_to A hp hl m F b n s hs hr
  obtain ⟨pc, D, app⟩ := s
  simp only at i1 i2 i3 hr h1 ⊢
  rcases hc : p.getD pc false with _ | _
  · refine ⟨p.take pc, p.drop (pc+1), ?_, h1.trans ?_⟩
    · rw [← hc, ← split1 i1, List.take_append_drop]
    unfold bstep at hst
    simp only [hc] at hst
    rcases D with _ | ⟨x, _ | ⟨y, D⟩⟩
    · exact absurd rfl i2
    · unfold CurB
      have e : 1 + app - [x].length = app := by simp
      simp only at e ⊢
      rw [e, split1 i1, hc]
      exact mHalt A (p.take pc) (p.drop (pc + 1)) m app x (F - app) b
    · simp at hst
  · unfold bstep at hst; simp only [hc] at hst
    rcases D with _ | ⟨x, D⟩
    · exact absurd rfl i2
    · cases x <;> simp at hst

/-- An overflow occurs at an active append. Rollback keeps the separator
as one committed pair and recovers the original budget. -/
theorem run_exh (A : List Pr) {p : List Bool} (hp : p ≠ []) (hl : p.getLast? = some false)
    (m F : ℕ) (b : ℤ) (hn : ∀ r, r ≤ F → ¬ HaltsWith p r) :
    ∃ rd ur, p = rd ++ true :: ur ∧
      Rq (CurB A p m F b bs0) (zc .PlRv b
        (fuelP :: (List.replicate m fuelP ++ Sp :: cmdTape A rd true ur))
        (List.replicate (F + 2) fuelP) true) := by
  rcases exhaust p hp F with ⟨r, hr, hh⟩ | ⟨n, s, hs, happ, hc, hD⟩
  · exact absurd hh (hn r hr)
  obtain ⟨i1, i2, i3⟩ := binv_run hp n s hs
  have h1 := run_to A hp hl m F b n s hs (le_of_eq happ)
  obtain ⟨pc, D, app⟩ := s
  simp only at i1 i2 i3 happ hc hD h1
  subst happ
  refine ⟨p.take pc, p.drop (pc+1), ?_, h1.trans ?_⟩
  · rw [← hc, ← split1 i1, List.take_append_drop]
  rcases D with _ | ⟨x, D⟩
  · simp at hD
  simp only [List.head?_cons, Option.some.injEq] at hD; subst hD
  simp only [List.length_cons] at i3
  have hp2 : p.drop pc = true :: p.drop (pc + 1) := by rw [split1 i1, hc]
  have h := mExh A (p.take pc) (p.drop (pc + 1)) m (1 + app - (D.length + 1)) D b
  rw [show 1 + app - (D.length + 1) + 2 + D.length = app + 2 by omega] at h
  unfold CurB
  simp only [List.length_cons, Nat.sub_self]
  rw [hp2]
  exact h

/-- `Df` configuration after the placement, `F` free pairs left. -/
def Dstart (s : St) (x : Bool) (F : ℕ) (b : ℤ) : GCfg (Fin 52) :=
  zc .Df b (Sp :: (s.C.map uP).reverse ++ [(false, s.flag)])
    ((s.P ++ [false]).map rP ++ Sp :: (normCom s).map rP ++ rP false ::
      uP x :: List.replicate F fuelP) false

abbrev D0 (s : St) (F : ℕ) (b : ℤ) := Dstart s true F b

theorem place_one {s : St} {k : ℕ} {b : ℤ} (hk : k ≤ s.P.length) :
    Rq (CS s k 1 b) (Dstart s false 0 b) := by
  unfold CS
  rw [List.replicate_one, ← zc_blank2]
  exact placeCore hk false []

theorem place' {s : St} {k f : ℕ} {b : ℤ} (hk : k ≤ s.P.length) (hf : ¬ f < s.need) :
    Rq (CS s k f b) (D0 s (f - s.need) b) := by
  conv_lhs => rw [show f = (f - s.need) + 2 by unfold St.need at *; omega]
  exact place hk

/-- Decrement before starting the guest, whose first bit is the high
bit of the entire decremented counter. -/
theorem to_run {s : St} {F : ℕ} {b : ℤ} {j : ℕ} {w P' : List Bool}
    (hP : s.P = List.replicate j false ++ true :: w)
    (hP' : P' = List.replicate j true ++ false :: w) :
    Rq (D0 s F b)
      (CurB ((false, s.flag) :: s.C.map uP) (P'.reverse ++ [false]) s.com.length F b bs0) := by
  have h := decF ((false, s.flag) :: s.C.map uP) j w (Rr s.com.length 0 [true] F) b
    (Rr_head _ _ _ _)
  unfold D0 Dstart CurB
  rw [hP, hP']
  simpa [bs0, Rr, normCom, blank] using h

/-- A completed guest leaves its deleting command at the cursor.
Only a placement that starts on blank tape needs this zero. -/
def ZeroMark (s : St) (k : ℕ) : Prop :=
  ∃ T U, s.P ++ [false] = T ++ false :: U ∧ U.length = k

theorem zeroMark_start (s : St) : ZeroMark s 0 :=
  ⟨s.P, [], rfl, rfl⟩

theorem cmdCS (s : St) (rd : List Bool) (x : Bool) (ur : List Bool)
    (h : s.P.reverse ++ [false] = rd ++ x :: ur) (fu : ℕ) (b : ℤ) :
    CS s (afterOp rd ur).length fu b =
      zc .PlRv b ((s.com.map rP).reverse ++ Sp ::
        cmdTape ((false, s.flag) :: s.C.map uP) rd x ur) (List.replicate fu fuelP) true := by
  rw [cs_eq s ((beforeOp rd ur).reverse ++ [x]) (afterOp rd ur)
    (by simpa only [List.append_assoc, List.singleton_append] using cmd_split h.symm)]
  simp [cmdTape, cmdLeft]

theorem cmdBound {P rd ur : List Bool} {x : Bool}
    (h : P.reverse ++ [false] = rd ++ x :: ur) : (afterOp rd ur).length ≤ P.length := by
  have hl := congrArg List.length (cmd_split h.symm)
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at hl
  omega

/-- On the one-pair budget, skip all leading ones, then delete the
zero seed. The final zero of the program ensures that such a delete exists. -/
private theorem short_run (A : List Pr) (m : ℕ) (b : ℤ) :
    ∀ (ur rd : List Bool), ur.getLast? = some false →
      ∃ rd' ur', rd ++ ur = rd' ++ false :: ur' ∧
        Rq (CurC A rd ur (Rr m 0 [false] 0) b)
          (zc .PlRv b (fuelP :: blank ::
            (List.replicate m fuelP ++ Sp :: cmdTape A rd' false ur')) [] true)
  | [], _, h => by contradiction
  | false :: ur, rd, _ =>
    ⟨rd, ur, rfl, mHalt A rd ur m 0 false 0 b⟩
  | true :: ur, rd, h => by
    have hu : ur ≠ [] := by rintro rfl; contradiction
    have hh : ur.getLast? = some false := by
      cases ur with
      | nil => contradiction
      | cons y ys => simpa using h
    have hp : (rd ++ true :: ur).getLast? = some false := by simpa using h
    obtain ⟨rd', ur', he, hr⟩ := short_run A m b ur (rd ++ [true]) hh
    refine ⟨rd', ur', by simpa using he, (mSkip A rd ur hp m 0 [] 0 b).trans ?_⟩
    simpa [Nx, hu] using hr

/-- A positive program counter with a one-pair budget always
leaves a zero mark and starts a new placement on blank tape. -/
theorem short_commit {s : St} {b : ℤ} {w P' : List Bool}
    (hd : dec s.P = some (P', w)) :
    ∃ k', k' ≤ P'.length ∧ ZeroMark (commit s P' 0) k' ∧
      Rq (Dstart s false 0 b) (CS (commit s P' 0) k' 0 b) := by
  obtain ⟨j, hP, hP'⟩ := dec_inv hd
  let A := (false, s.flag) :: s.C.map uP
  have h := decF A j w (Rr s.com.length 0 [false] 0) b (Rr_head _ _ _ _)
  have hstart : Rq (Dstart s false 0 b)
      (CurC A [] (P'.reverse ++ [false]) (Rr s.com.length 0 [false] 0) b) := by
    unfold Dstart
    rw [hP, hP']
    simpa [A, Rr, normCom, blank] using h
  obtain ⟨rd, ur, he, hr⟩ := short_run A s.com.length b (P'.reverse ++ [false]) [] (by simp)
  rw [List.nil_append] at he
  refine ⟨_, cmdBound he, ⟨_, _, cmd_split he.symm, rfl⟩, hstart.trans ?_⟩
  rw [cmdCS (commit s P' 0) rd false ur he]
  simpa [A, commit, normCom, blank] using hr


/-- Rollback case. -/
theorem code_rb {s : St} {F : ℕ} {b : ℤ} {j : ℕ} {w P' : List Bool}
    (hP : s.P = List.replicate j false ++ true :: w)
    (hP' : P' = List.replicate j true ++ false :: w)
    (hn : ∀ r, r ≤ F → ¬ HaltsWith (P'.reverse ++ [false]) r) :
    ∃ k', k' ≤ P'.length ∧
      Rq (D0 s F b) (CS (rollback s P') k' (F + 2) b) := by
  obtain ⟨rd, ur, he, h⟩ := run_exh ((false, s.flag) :: s.C.map uP)
    (p := P'.reverse ++ [false]) (by simp) (by simp) s.com.length F b hn
  refine ⟨_, cmdBound he, (to_run hP hP').trans ?_⟩
  rw [cmdCS (rollback s P') rd true ur he]
  simpa [rollback, normCom] using h

/-- Commit case. -/
theorem code_cm {s : St} {F : ℕ} {b : ℤ} {j : ℕ} {w P' : List Bool} {r : ℕ}
    (hP : s.P = List.replicate j false ++ true :: w)
    (hP' : P' = List.replicate j true ++ false :: w)
    (hh : HaltsWith (P'.reverse ++ [false]) r) (hr : r ≤ F) :
    ∃ k', k' ≤ P'.length ∧ ZeroMark (commit s P' r) k' ∧
      Rq (D0 s F b) (CS (commit s P' r) k' (F - r) b) := by
  obtain ⟨rd, ur, he, h⟩ := run_halt ((false, s.flag) :: s.C.map uP)
    (p := P'.reverse ++ [false]) (by simp) (by simp) s.com.length F b hh hr
  refine ⟨_, cmdBound he, ⟨_, _, cmd_split he.symm, rfl⟩, (to_run hP hP').trans ?_⟩
  rw [cmdCS (commit s P' r) rd false ur he]
  simpa [commit, normCom, blank] using h

theorem marks_zero (L : List Bool) : marks L 0 = L.map rP := by simp [marks]

/-- The writer supplies one temporary `10`. All subsequent counters
consist of `11` pairs. -/
def Unary (s : St) : Prop := (∀ v ∈ s.C, v = true) ∨ s.C = [false]

private theorem unary_true {s : St} {C' : List Bool} (h : Unary s) (hc : s.C = true :: C') :
    ∀ v ∈ s.C, v = true := h.resolve_right (by simp [hc])

private theorem unary_false {s : St} {C' : List Bool} (h : Unary s) (hc : s.C = false :: C') :
    C' = [] := by simpa [Unary, hc] using h

theorem unary_next {s s' : St} {f f' : ℕ} (h : fstep f s = .next s' f') (hu : Unary s) :
    Unary s' := by
  unfold fstep at h
  split_ifs at h
  rcases hd : dec s.P with _ | ⟨P', w⟩ <;> simp only [hd] at h
  · unfold qend at h
    rcases hC : s.C with _ | ⟨x, xs⟩ <;> simp only [hC] at h
    · split_ifs at h; cases h
      exact .inl fun _ hv => List.eq_of_mem_replicate hv
    · cases x
      · have := unary_false hu hC
        subst xs
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at h
        cases h
        exact .inl fun _ hv => List.eq_of_mem_replicate hv
      · simp only [↓reduceIte] at h
        cases h
        exact .inl fun v hv => unary_true hu hC v (by rw [hC]; exact List.mem_cons_of_mem _ hv)
  · rcases hh : hr (P'.reverse ++ [false]) with _ | r <;> simp only [hh] at h
    · cases h; exact hu
    · split_ifs at h <;> cases h <;> exact hu

/-- Consume one counter pair to make the new boundary. -/
theorem code_qM (x : Bool) {s : St} {F : ℕ} {b : ℤ} {C' : List Bool}
    (hP : s.P = List.replicate s.P.length false) (hcC : s.C = true :: C') (hu : Unary s) :
    Rq (Dstart s x F b) (CS ⟨s.flag, C', merged s, []⟩ 0 F b) := by
  have hrev : s.C.reverse = true :: C'.reverse := by
    have ht : C' = List.replicate C'.length true := by
      apply List.eq_replicate_of_mem
      exact fun v hv => unary_true hu hcC v (by rw [hcC]; exact List.mem_cons_of_mem _ hv)
    rw [hcC, ht, List.reverse_cons, List.reverse_replicate,
      ← List.replicate_succ', List.replicate_succ]
  have e : Dstart s x F b = zc .Df b (Sp :: Sp :: C'.reverse.map uP ++ [(false, s.flag)])
      ((List.replicate s.P.length false ++ [false]).map rP ++ Sp :: (normCom s).map rP ++
        rP false :: uP x :: List.replicate F fuelP) false := by
    unfold Dstart; rw [← List.map_reverse, hrev]; conv_lhs => rw [hP]
    rfl
  rw [e]
  refine (qeM (false, s.flag) C'.reverse s.P.length (normCom s) F b x).trans ?_
  unfold CS
  exact Rq.fin (by simp [pre, marks_zero, merged]) rfl

/-- Query end, `C` underflows, flag clear: rename. -/
theorem code_qR (x : Bool) {s : St} {F : ℕ} {b : ℤ}
    (hP : s.P = List.replicate s.P.length false) (hcC : s.C = [])
    (hfl : s.flag = false) :
    Rq (Dstart s x F b) (CS ⟨true, List.replicate (s.P.length + 2) true,
      normCom s, []⟩ 0 F b) := by
  have e : Dstart s x F b = zc .Df b ([Sp, (false, false)])
      ((List.replicate s.P.length false ++ [false]).map rP ++ Sp :: (normCom s).map rP ++
        rP false :: uP x :: List.replicate F fuelP) false := by
    unfold Dstart; rw [hcC, hfl]; conv_lhs => rw [hP]
    rfl
  rw [e]
  refine (qeR false [] s.P.length (normCom s) F b x).trans ?_
  unfold CS
  exact Rq.fin (by simp [pre, marks_zero]) rfl

/-- The temporary zero follows the same sweep as an underflow of the
first counter. Its flag is already set, giving one extra counter pair. -/
theorem code_qZ (x : Bool) {s : St} {F : ℕ} {b : ℤ}
    (hP : s.P = List.replicate s.P.length false) (hcC : s.C = [false]) :
    Rq (Dstart s x F b) (CS ⟨s.flag, List.replicate (s.P.length + 3) true,
      normCom s, []⟩ 0 F b) := by
  have e : Dstart s x F b = zc .Df b [Sp, (true, false), (false, s.flag)]
      ((List.replicate s.P.length false ++ [false]).map rP ++ Sp :: (normCom s).map rP ++
        rP false :: uP x :: List.replicate F fuelP) false := by
    unfold Dstart; rw [hcC]; conv_lhs => rw [hP]
    rfl
  rw [e]
  refine (qeR true [(false, s.flag)] s.P.length (normCom s) F b x).trans ?_
  unfold CS
  exact Rq.fin (by simp [pre, marks_zero, List.replicate_succ, rep_cons]) rfl

/-- **One abstract step that continues the round.** -/
theorem code_next {s s' : St} {f f' k : ℕ} {b : ℤ} (hk : k ≤ s.P.length)
    (hu : Unary s)
    (h : fstep f s = .next s' f') :
    ∃ k' b', k' ≤ s'.P.length ∧ (f' = 0 → ZeroMark s' k') ∧
      Rq (CS s k f b) (CS s' k' f' b') := by
  unfold fstep at h
  split_ifs at h with hf
  have hpl := place' (b := b) hk hf
  rcases hd : dec s.P with _ | ⟨P', w⟩
  · simp only [hd] at h
    have hP := dec_none_rep hd
    unfold qend at h
    rcases hcC : s.C with _ | ⟨x, C'⟩
    · simp only [hcC] at h
      split_ifs at h with hfl
      simp only [FR.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hf0 : s.flag = false := by simpa using hfl
      exact ⟨0, b, Nat.zero_le _, fun _ => zeroMark_start _, hpl.trans (code_qR true hP hcC hf0)⟩
    · cases x
      · have := unary_false hu hcC
        subst C'
        simp only [hcC, Bool.false_eq_true, ↓reduceIte, List.append_nil, FR.next.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨0, b, Nat.zero_le _, fun _ => zeroMark_start _, hpl.trans (code_qZ true hP hcC)⟩
      · simp only [hcC, ↓reduceIte, FR.next.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨0, b, Nat.zero_le _, fun _ => zeroMark_start _, hpl.trans (code_qM true hP hcC hu)⟩
  · simp only [hd] at h
    obtain ⟨j, hP, hP'⟩ := dec_inv hd
    rcases hh : hr (P'.reverse ++ [false]) with _ | r
    · simp only [hh, FR.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨k', hk', h2⟩ := code_rb (F := f - s.need) (b := b) hP hP' (fun r _ => hr_none hh r)
      exact ⟨k', b, hk', by unfold St.need at hf; omega,
          hpl.trans (by rwa [show f - s.need + 2 = f by unfold St.need at *; omega] at h2)⟩
    · simp only [hh] at h
      split_ifs at h with hrF
      · simp only [FR.next.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨k', hk', hm, h2⟩ := code_cm (b := b) hP hP' (hr_some hh) hrF
        exact ⟨k', b, hk', fun _ => hm, hpl.trans h2⟩
      · simp only [FR.next.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨k', hk', h2⟩ := code_rb (F := f - s.need) (b := b) hP hP'
          (fun r' hr' hh' => hrF (by rw [hr_eq hh'] at hh; cases hh; exact hr'))
        exact ⟨k', b, hk', by unfold St.need at hf; omega,
          hpl.trans (by rwa [show f - s.need + 2 = f by unfold St.need at *; omega] at h2)⟩

/-- With a single remaining fuel pair the next code starts with no fuel.
The only exception is the final underflow, handled by quiet cleanup. -/
theorem short_next {s : St} {b : ℤ} (hu : Unary s)
    (h : ¬ (dec s.P = none ∧ (qend s).isNone)) :
    ∃ s' k', k' ≤ s'.P.length ∧ ZeroMark s' k' ∧ Unary s' ∧ Φ s' = Φ s + 2 ∧
      Rq (Dstart s false 0 b) (CS s' k' 0 b) := by
  rcases hd : dec s.P with _ | ⟨P', w⟩
  · have hP := dec_none_rep hd
    rcases hc : s.C with _ | ⟨x, C'⟩
    · have hfl : s.flag = false := by
        cases he : s.flag
        · rfl
        · exact absurd ⟨hd, by simp [qend, hc, he]⟩ h
      refine ⟨_, 0, Nat.zero_le _, zeroMark_start _, ?_, ?_, code_qR false hP hc hfl⟩
      · exact .inl fun _ hv => List.eq_of_mem_replicate hv
      · simp [Φ, hc]; omega
    · cases x
      · have := unary_false hu hc
        subst C'
        refine ⟨_, 0, Nat.zero_le _, zeroMark_start _, ?_, ?_, code_qZ false hP hc⟩
        · exact .inl fun _ hv => List.eq_of_mem_replicate hv
        · simp [Φ, hc]; omega
      · refine ⟨_, 0, Nat.zero_le _, zeroMark_start _, ?_, ?_, code_qM false hP hc hu⟩
        · exact .inl fun v hv => unary_true hu hc v (by rw [hc]; exact List.mem_cons_of_mem _ hv)
        · simp [Φ, hc, merged]; omega
  · obtain ⟨k, hk, hm, hh⟩ := short_commit (b := b) hd
    refine ⟨_, k, hk, hm, hu, ?_, hh⟩
    simp [Φ, commit, (dec_val hd).2]
    omega

/-- A failed reservation recovers at least six extra pairs from the delimiters,
the part of the tape used by the writer and the new rightmost pair. -/
theorem code_beep {s : St} {f k : ℕ} {b : ℤ} (hk : k ≤ s.P.length) (h : fstep f s = .beep)
    (hm : f = 0 → ZeroMark s k) (hu : Unary s) :
    ∃ (d : ℕ) (b' : ℤ), d ≤ 2 ∧ Bp (CS s k f b) (K (Φ s + 6 + f + d) b') := by
  have hf : f < 2 := by
    by_contra hn
    unfold fstep at h
    rw [ite_eq_right hn] at h
    split at h
    · split at h
      · split at h <;> contradiction
      · contradiction
    · split at h <;> contradiction
  interval_cases f
  · have hh := failCS (b := b) hk (hm rfl)
    rw [pre_length, show s.C.length + s.P.length + s.com.length + 4 + 2 =
      Φ s + 6 + 0 by unfold Φ; omega] at hh
    exact ⟨_, _, by split <;> decide, hh⟩
  · obtain ⟨s', k', hk', hm', _, hΦ, hh⟩ := short_next (b := b) hu (by
      simpa [fstep, St.need] using h)
    have hh' := failCS (b := b) hk' hm'
    rw [pre_length, show s'.C.length + s'.P.length + s'.com.length + 4 + 2 +
      (if s'.flag then 1 else 0) = Φ s + 6 + 1 + (1 + if s'.flag then 1 else 0) by
      unfold Φ at *; omega] at hh'
    exact ⟨_, _, by split <;> decide, ((place_one hk).trans hh).bp hh'⟩

/-- Both a single remaining pair and a full placement allow a quiet final
underflow. In the single-pair case the value of the new marker stays zero. -/
theorem code_quiet {s : St} {f k : ℕ} {b : ℤ} (hk : k ≤ s.P.length) (h : fstep f s = .quiet) :
    Rq (CS s k f b) (K (Φ s + 5 + f) (b - 4)) := by
  have hh : 1 ≤ f ∧ dec s.P = none ∧ qend s = none := by
    unfold fstep at h
    split_ifs at h with hf he
    · exact ⟨he.1.ge, he.2.1, Option.isNone_iff_eq_none.mp he.2.2⟩
    refine ⟨by unfold St.need at hf; omega, ?_⟩
    split at h
    · split at h
      · split at h <;> contradiction
      · contradiction
    · split at h
      · contradiction
      · exact ⟨by assumption, by assumption⟩
  obtain ⟨hg, hd, hq⟩ := hh
  have hP := dec_none_rep hd
  have hc : s.C = [] := by
    cases he : s.C
    · rfl
    · simp [qend, he] at hq; split at hq <;> contradiction
  have hfl : s.flag = true := by simpa [qend, hc] using hq
  have e (x : Bool) (F : ℕ) : Dstart s x F b = zc .Df b [Sp, (false, true)]
      ((List.replicate s.P.length false ++ [false]).map rP ++ Sp ::
      (normCom s).map rP ++ rP false :: uP x :: List.replicate F fuelP) false := by
    unfold Dstart; rw [hc, hfl]; conv_lhs => rw [hP]
    rfl
  by_cases hf : f = 1
  · subst f
    refine (place_one hk).trans ?_
    rw [e, show Φ s + 5 + 1 = s.P.length + (normCom s).length + 6 by simp [Φ, hc]]
    exact qeQshort _ _ _
  · refine (place' hk (by unfold St.need; omega)).trans ?_
    unfold D0
    rw [e, show Φ s + 5 + f = s.P.length + (normCom s).length + (f - s.need) + 7 by
      simp [Φ, hc, St.need]; omega]
    exact qeQ _ _ _ _

end Sub
end BBB
