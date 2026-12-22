import BBB.SubPh4
import BBB.SubRun
import BBB.SubChain

/-!
# sub100: one abstract step (`fstep`) on the machine

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 61-state construction by Codex (OpenAI).

A code start of state `s` with `f` free pairs is `CS s k (f + rbn s) b` (`k ≤ |P|` unread marks;
after a rollback the two placement pairs are counted as fuel). `code_next`, `code_beep`,
`code_quiet`: the three outcomes of `fstep f s`.
-/

namespace BBB
namespace Sub

open V2

def rbn (s : St) : ℕ := if s.rb then 2 else 0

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

theorem Φ_fstep {s s' : St} {f f' : ℕ} (h : fstep f s = .next s' f') : Φ s' + f' = Φ s + f := by
  unfold fstep at h
  split_ifs at h with hf
  rcases hd : dec s.P with _ | ⟨P', w⟩
  · simp only [hd] at h
    rcases hq : qend s with _ | s''
    · simp only [hq] at h; cases h
    · simp only [hq, FR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      unfold qend at hq
      rcases hc : s.C with _ | ⟨x, C'⟩ <;> simp only [hc] at hq
      · split_ifs at hq
        cases hq
        simp only [Φ, St.need, hc, List.length_replicate, List.length_nil,
          Bool.false_eq_true, ↓reduceIte] at hf ⊢
        split_ifs at hf ⊢ <;> omega
      · cases hq
        simp only [Φ, merged, St.need, hc, List.length_append, List.length_replicate,
          List.length_cons, List.length_nil, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        split_ifs at hf ⊢ <;> omega
  · simp only [hd] at h
    have hl := (dec_val hd).2
    rcases hh : hr (w ++ [false]) with _ | r
    · simp only [hh, FR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      cases hb : s.rb <;> simp [Φ, rollback, St.need, hb] at hf ⊢ <;> omega
    · simp only [hh] at h
      split_ifs at h with hr'
      · simp only [FR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        cases hb : s.rb <;>
          simp [Φ, commit, St.need, hb] at hf hr' ⊢ <;> omega
      · simp only [FR.next.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        cases hb : s.rb <;> simp [Φ, rollback, St.need, hb] at hf ⊢ <;> omega

/-- A halting run (`r ≤ F` appends): the next code start. -/
theorem run_halt (A0 : List Pr) (j : ℕ) {p : List Bool} (hp : p ≠ []) (hl : p.getLast? = some false)
    (com : List Bool) (hcom : com = [] ∨ com.head? = some false) (F : ℕ) (b : ℤ) {r : ℕ} (hh : HaltsWith p r) (hr : r ≤ F) :
    ∃ pc, pc < p.length ∧ p.getD pc false = false ∧
      Rq (CurB A0 j p com F b bs0) (zc .PlRv b (((com.map rP ++ rP false ::
        List.replicate (r + 1) fuelP).reverse ++ Sp :: (((p.drop (pc + 1)).map uP).reverse ++
        ((p.take (pc + 1)).map rP).reverse ++ (Lft A0 j).reverse)))
        (List.replicate (F - r) fuelP) true) := by
  obtain ⟨n, s, hs, hst, rfl⟩ := hh
  obtain ⟨i1, i2, i3⟩ := binv_run hp n s hs
  have h1 := run_to A0 j hp hl com hcom F b n s hs hr
  obtain ⟨pc, D, app⟩ := s
  simp only at i1 i2 i3 hr h1 ⊢
  rcases hc : p.getD pc false with _ | _
  · refine ⟨pc, i1, hc, h1.trans ?_⟩
    unfold bstep at hst
    simp only [hc] at hst
    rcases D with _ | ⟨x, _ | ⟨y, D⟩⟩
    · exact absurd rfl i2
    · unfold CurB
      have e : 1 + app - [x].length = app := by simp
      simp only at e ⊢
      rw [e, split1 i1, take1 i1, hc]
      exact mHalt A0 j (p.take pc) (p.drop (pc + 1)) com app x (F - app) b
    · simp at hst
  · unfold bstep at hst; simp only [hc] at hst
    rcases D with _ | ⟨x, D⟩
    · exact absurd rfl i2
    · cases x <;> simp at hst

/-- A run that does not halt within `F` appends: rollback, the next code start. -/
theorem run_exh (A0 : List Pr) (j : ℕ) {p : List Bool} (hp : p ≠ []) (hl : p.getLast? = some false)
    (com : List Bool) (hcL : CL com) (F : ℕ) (b : ℤ) (hn : ∀ r, r ≤ F → ¬ HaltsWith p r) :
    ∃ pc, pc < p.length ∧
      Rq (CurB A0 j p com F b bs0) (zc .PlRv b ((com.map rP).reverse ++ Sp ::
        (((p.drop (pc + 1)).map uP).reverse ++ ((p.take (pc + 1)).map rP).reverse ++
        (Lft A0 j).reverse)) (List.replicate (F + 2) fuelP) true) := by
  rcases exhaust p hp F with ⟨r, hr, hh⟩ | ⟨n, s, hs, happ, hc, hD⟩
  · exact absurd hh (hn r hr)
  obtain ⟨i1, i2, i3⟩ := binv_run hp n s hs
  have h1 := run_to A0 j hp hl com hcL.head F b n s hs (le_of_eq happ)
  obtain ⟨pc, D, app⟩ := s
  simp only at i1 i2 i3 happ hc hD h1
  subst happ
  refine ⟨pc, i1, h1.trans ?_⟩
  rcases D with _ | ⟨x, D⟩
  · simp at hD
  simp only [List.head?_cons, Option.some.injEq] at hD; subst hD
  simp only [List.length_cons] at i3
  have hp2 : p.drop pc = true :: p.drop (pc + 1) := by rw [split1 i1, hc]
  have := mExh A0 j (p.take pc) (p.drop (pc + 1)) com
    (hcL.imp_right And.left) (1 + app - (D.length + 1)) D b
  rw [show 1 + app - (D.length + 1) + 2 + D.length = app + 2 by omega] at this
  unfold CurB
  simp only [List.length_cons, Nat.sub_self]
  rw [hp2, take1 i1, hc]
  exact this

/-- `Df` configuration after the placement, `F` free pairs left. -/
def D0 (s : St) (F : ℕ) (b : ℤ) : GCfg (Fin 61) :=
  zc .Df b (Sp :: (s.C.map uP).reverse ++ [(false, s.flag)])
    ((s.P ++ [false]).map rP ++ Sp :: s.com.map rP ++ rP false :: Sp :: List.replicate F fuelP) false

theorem place' {s : St} {k f : ℕ} {b : ℤ} (hk : k ≤ s.P.length) (hf : ¬ f < s.need) :
    Rq (CS s k (f + rbn s) b) (D0 s (f - s.need) b) := by
  rw [show f + rbn s = (f - s.need) + 2 by unfold rbn St.need at *; split_ifs at * <;> omega]
  exact place hk

theorem curB0 (A0 : List Pr) (j : ℕ) (p com : List Bool) (F : ℕ) (b : ℤ) :
    CurB A0 j p com F b bs0 = CurC A0 j [] p (com.map rP ++ rP false :: Sp ::
      List.replicate F fuelP) b := by
  simp [CurB, bs0, Rr]

/-- The guest program of a nonzero `P`: decrement, run. -/
theorem to_run {s : St} {F : ℕ} {b : ℤ} {j : ℕ} {w : List Bool}
    (hP : s.P = List.replicate j false ++ true :: w) :
    Rq (D0 s F b) (CurB ((false, s.flag) :: s.C.map uP) j (w ++ [false]) s.com F b bs0) := by
  rw [curB0]
  unfold D0
  rw [hP]
  exact Rq.of_l (Rq.of_r (decF ((false, s.flag) :: s.C.map uP) j w
    (s.com.map rP ++ rP false :: Sp :: List.replicate F fuelP) b) (by simp)) (by simp)

/-- A completed guest leaves its deleting command at the cursor.
Rollback reserves the next placement, so only a fresh placement needs this zero. -/
def ZeroMark (s : St) (k : ℕ) : Prop :=
  s.rb = false → ∃ T U, s.P ++ [false] = T ++ false :: U ∧ U.length = k

theorem zeroMark_start (s : St) : ZeroMark s 0 :=
  fun _ => ⟨s.P, [], rfl, rfl⟩

/-- Rollback case. -/
theorem code_rb {s : St} {F : ℕ} {b : ℤ} {j : ℕ} {w P' : List Bool} (hc : CL s.com)
    (hP : s.P = List.replicate j false ++ true :: w) (hP' : P' = List.replicate j true ++ false :: w)
    (hn : ∀ r, r ≤ F → ¬ HaltsWith (w ++ [false]) r) :
    ∃ k', k' ≤ P'.length ∧
      Rq (D0 s F b) (CS (rollback s P') k' (F + rbn (rollback s P')) b) := by
  obtain ⟨pc, hpc, h⟩ := run_exh ((false, s.flag) :: s.C.map uP) j (p := w ++ [false])
    (by simp) (by simp) s.com hc F b hn
  refine ⟨((w ++ [false]).drop (pc + 1)).length, by subst hP'; simp; omega, (to_run hP).trans ?_⟩
  rw [cs_eq (rollback s P') (List.replicate j true ++ false :: (w ++ [false]).take (pc + 1))
    ((w ++ [false]).drop (pc + 1)) (by
      simp only [rollback]; rw [hP']; simp)]
  refine h.trans (Rq.fin ?_ (by simp [rbn, rollback]))
  simp [Lft, rollback]

/-- Commit case. -/
theorem code_cm {s : St} {F : ℕ} {b : ℤ} {j : ℕ} {w P' : List Bool} {r : ℕ} (hc : CL s.com)
    (hP : s.P = List.replicate j false ++ true :: w) (hP' : P' = List.replicate j true ++ false :: w)
    (hh : HaltsWith (w ++ [false]) r) (hr : r ≤ F) :
    ∃ k', k' ≤ P'.length ∧ ZeroMark (commit s P' r) k' ∧
      Rq (D0 s F b) (CS (commit s P' r) k' (F - r + rbn (commit s P' r)) b) := by
  obtain ⟨pc, hpc, hzero, h⟩ := run_halt ((false, s.flag) :: s.C.map uP) j (p := w ++ [false])
    (by simp) (by simp) s.com hc.head F b hh hr
  refine ⟨((w ++ [false]).drop (pc + 1)).length, by subst hP'; simp; omega, ?_, (to_run hP).trans ?_⟩
  · intro _
    refine ⟨List.replicate j true ++ false :: (w ++ [false]).take pc,
      (w ++ [false]).drop (pc + 1), ?_, rfl⟩
    change P' ++ [false] = _
    have hsplit := split1 hpc
    rw [hzero] at hsplit
    rw [hP', List.append_assoc, List.append_assoc, List.cons_append, List.cons_append,
      ← hsplit, List.take_append_drop]
  rw [cs_eq (commit s P' r) (List.replicate j true ++ false :: (w ++ [false]).take (pc + 1))
    ((w ++ [false]).drop (pc + 1)) (by
      simp only [commit]; rw [hP']; simp)]
  refine h.trans (Rq.fin ?_ (by simp [rbn, commit]))
  simp [Lft, commit]

theorem marks_zero (L : List Bool) : marks L 0 = L.map rP := by simp [marks]

/-- The counter is a sequence of `11` pairs. -/
def Unary (s : St) : Prop := ∀ v ∈ s.C, v = true

theorem unary_next {s s' : St} {f f' : ℕ} (h : fstep f s = .next s' f') (hu : Unary s) :
    Unary s' := by
  unfold fstep at h
  split_ifs at h
  rcases hd : dec s.P with _ | ⟨P', w⟩ <;> simp only [hd] at h
  · unfold qend at h
    rcases hC : s.C with _ | ⟨x, xs⟩ <;> simp only [hC] at h
    · split_ifs at h; cases h
      exact fun _ hv => List.eq_of_mem_replicate hv
    · cases h
      exact fun v hv => hu v (by rw [hC]; exact List.mem_cons_of_mem _ hv)
  · rcases hh : hr (w ++ [false]) with _ | r <;> simp only [hh] at h
    · cases h; exact hu
    · split_ifs at h <;> cases h <;> exact hu

/-- Consume one counter pair to make the new boundary. -/
theorem code_qM {s : St} {F : ℕ} {b : ℤ} {C' : List Bool}
    (hP : s.P = List.replicate s.P.length false) (hcC : s.C = true :: C') (hu : Unary s) :
    Rq (D0 s F b) (CS ⟨s.flag, C', merged s, [], false⟩ 0
      (F + rbn ⟨s.flag, C', merged s, [], false⟩) b) := by
  have hrev : s.C.reverse = true :: C'.reverse := by
    have ht : C' = List.replicate C'.length true := by
      apply List.eq_replicate_of_mem
      exact fun v hv => hu v (by rw [hcC]; exact List.mem_cons_of_mem _ hv)
    rw [hcC, ht, List.reverse_cons, List.reverse_replicate,
      ← List.replicate_succ', List.replicate_succ]
  have e : D0 s F b = zc .Df b (Sp :: Sp :: C'.reverse.map uP ++ [(false, s.flag)])
      ((List.replicate s.P.length false ++ [false]).map rP ++ Sp :: s.com.map rP ++ rP false :: Sp ::
        List.replicate F fuelP) false := by
    unfold D0; rw [← List.map_reverse, hrev]; conv_lhs => rw [hP]
    rfl
  rw [e]
  refine (qeM (false, s.flag) C'.reverse s.P.length s.com F b).trans ?_
  unfold CS
  exact Rq.fin (by simp [pre, marks_zero, merged]) (by simp [rbn])

/-- Query end, `C` underflows, flag clear: rename. -/
theorem code_qR {s : St} {F : ℕ} {b : ℤ}
    (hP : s.P = List.replicate s.P.length false) (hcC : s.C = [])
    (hfl : s.flag = false) :
    Rq (D0 s F b) (CS ⟨true, List.replicate (s.P.length + 2) true,
      s.com, [], false⟩
      0 (F + rbn ⟨true, List.replicate (s.P.length + 2) true,
      s.com, [], false⟩)
      b) := by
  have e : D0 s F b = zc .Df b ([Sp, (false, false)])
      ((List.replicate s.P.length false ++ [false]).map rP ++ Sp :: s.com.map rP ++ rP false :: Sp ::
        List.replicate F fuelP) false := by
    unfold D0; rw [hcC, hfl]; conv_lhs => rw [hP]
    rfl
  rw [e]
  refine (qeR s.P.length s.com F b).trans ?_
  unfold CS
  exact Rq.fin (by simp [pre, marks_zero]) (by simp [rbn])

/-- **One abstract step that continues the round.** -/
theorem code_next {s s' : St} {f f' k : ℕ} {b : ℤ} (hk : k ≤ s.P.length) (hc : CL s.com)
    (hu : Unary s)
    (h : fstep f s = .next s' f') :
    ∃ k' b', k' ≤ s'.P.length ∧ ZeroMark s' k' ∧
      Rq (CS s k (f + rbn s) b) (CS s' k' (f' + rbn s') b') := by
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
      exact ⟨0, b, Nat.zero_le _, zeroMark_start _, hpl.trans (code_qR hP hcC hf0)⟩
    · simp only [hcC, FR.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have : x = true := hu x (by simp [hcC])
      subst x
      exact ⟨0, b, Nat.zero_le _, zeroMark_start _, hpl.trans (code_qM hP hcC hu)⟩
  · simp only [hd] at h
    obtain ⟨j, hP, hP'⟩ := dec_inv hd
    rcases hh : hr (w ++ [false]) with _ | r
    · simp only [hh, FR.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨k', hk', h2⟩ := code_rb (F := f - s.need) (b := b) hc hP hP' (fun r _ => hr_none hh r)
      exact ⟨k', b, hk', (by simp [ZeroMark, rollback]), hpl.trans h2⟩
    · simp only [hh] at h
      split_ifs at h with hrF
      · simp only [FR.next.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨k', hk', hm, h2⟩ := code_cm (b := b) hc hP hP' (hr_some hh) hrF
        exact ⟨k', b, hk', hm, hpl.trans h2⟩
      · simp only [FR.next.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨k', hk', h2⟩ := code_rb (F := f - s.need) (b := b) hc hP hP'
          (fun r' hr' hh' => hrF (by rw [hr_eq hh'] at hh; cases hh; exact hr'))
        exact ⟨k', b, hk', (by simp [ZeroMark, rollback]), hpl.trans h2⟩

/-- **Too few free pairs: the beep.** -/
theorem code_beep {s : St} {f k : ℕ} {b : ℤ} (hk : k ≤ s.P.length) (h : fstep f s = .beep)
    (hm : ZeroMark s k) (hu : Unary s) :
    ∃ (d : ℕ) (b' : ℤ), d ≤ 1 ∧ Bp (CS s k (f + rbn s) b) (K (Φ s + 5 + f + d) b') := by
  unfold fstep at h
  split_ifs at h with hf
  · have hrb : s.rb = false := by
      unfold St.need at hf; split_ifs at hf with hb
      · omega
      · simpa using hb
    have e1 : f + rbn s = f := by simp [rbn, hrb]
    refine ⟨if s.flag then 1 else 0, b - 2 - (if s.flag then 2 else 0), by split <;> decide, ?_⟩
    have e2 : Φ s + 5 + f + (if s.flag then 1 else 0) =
        (pre s k).length + f + 1 + (if s.flag then 1 else 0) := by
      rw [pre_length]; simp [Φ, hrb]; omega
    rw [e1, e2]
    exact failCS hk (by unfold St.need at hf; simp [hrb] at hf; omega) (hm hrb) hu
  · rcases hd : dec s.P with _ | ⟨P', w⟩ <;> simp only [hd] at h
    · rcases hq : qend s with _ | s'' <;> simp [hq] at h
    · rcases hh : hr (w ++ [false]) with _ | r <;> simp only [hh] at h
      · cases h
      · split_ifs at h

/-- **Query end with the rename done: the quiet round end.** -/
theorem code_quiet {s : St} {f k : ℕ} {b : ℤ} (hk : k ≤ s.P.length) (h : fstep f s = .quiet) :
    Rq (CS s k (f + rbn s) b) (K (Φ s + 5 + f) (b - 4)) := by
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
      · have e : D0 s (f - s.need) b = zc .Df b ([Sp, (false, true)]) ((List.replicate s.P.length false ++ [false]).map rP ++ Sp ::
            s.com.map rP ++ rP false :: Sp :: List.replicate (f - s.need) fuelP) false := by
          unfold D0; rw [hcC, hfl]; conv_lhs => rw [hP]
          rfl
        refine hpl.trans ?_
        rw [e, show Φ s + 5 + f = s.P.length + s.com.length + (f - s.need) + 7 by
          unfold Φ St.need at *; rw [hcC, List.length_nil]; split_ifs at * <;> omega]
        exact qeQ s.P.length s.com (f - s.need) b
    · simp [hcC] at h
  · simp only [hd] at h
    rcases hh : hr (w ++ [false]) with _ | r <;> simp only [hh] at h
    · cases h
    · split_ifs at h

end Sub
end BBB
