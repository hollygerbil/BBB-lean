import BBB.SubPh2

/-!
# sub100: microsteps of the guest run

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 58-state construction by Codex (OpenAI).

`Rr com d D m` = committed bits, `RS`, `d` dead pairs, data `D`, `m` fuel pairs.
Each command consumes a single program bit. A zero deletes. At a one front, a one
command flips the tail and appends its length modulo two. A zero front blocks the append.
-/

namespace BBB
namespace Sub

def Rr (com : List Bool) (d : ℕ) (D : List Bool) (m : ℕ) : List Pr :=
  com.map rP ++ rP false :: (List.replicate d fuelP ++ D.map uP ++ List.replicate m fuelP)

/-- Next cursor: wrap if the program is finished. -/
def Nx (A0 : List Pr) (j : ℕ) (rd ur : List Bool) (Rt : List Pr) (b : ℤ) : GCfg (Fin 58) :=
  if ur = [] then CurC A0 j [] rd Rt b else CurC A0 j rd ur Rt b

theorem concat_of_ne {rd : List Bool} (h : rd ≠ []) : ∃ r0 c0, rd = r0 ++ [c0] := by
  rcases List.eq_nil_or_concat rd with h' | ⟨L, b, h'⟩
  · exact absurd h' h
  · exact ⟨L, b, by simpa using h'⟩

theorem backB {Y M : Q} {z : Pr} {w : Bool} (hY : δr Y z.1 = some (w, false, M))
    (hYq : Y ≠ .Ff1) (A0 : List Pr) (j : ℕ) (rd ur : List Bool)
    (hp : (rd ++ ur).getLast? = some false) (hrd : rd ≠ [])
    (Y' R Rt : List Pr) (hM : M = .B1v ∨ (M = .B2v ∧ Y' ≠ [])) (hY' : ∀ y ∈ Y', y.1 = false)
    (hl : Y' = [] ∨ Y'.head? = some (false, false)) (hRt : Rt = Y' ++ (w, z.2) :: R) (b : ℤ) :
    Rq (zc Y b (Y'.reverse ++ Sp :: ((ur.map uP).reverse ++ (rd.map rP).reverse ++
        (Lft A0 j).reverse)) (z :: R) false)
      (Nx A0 j rd ur Rt b) := by
  subst hRt
  unfold Nx
  obtain ⟨r0, c0, rfl⟩ := concat_of_ne hrd
  by_cases hu : ur = []
  · subst hu
    simp only [ite_true]
    have : c0 = false := by simpa using hp
    subst this
    exact Rq.of_l (backW hY hYq A0 j r0 Y' R hM hY' hl b) (by simp)
  · obtain ⟨u, last, rfl⟩ := concat_of_ne hu
    have : last = false := by
      rw [show r0 ++ [c0] ++ (u ++ [last]) = (r0 ++ [c0] ++ u) ++ [last] by simp, glast] at hp
      simpa using hp
    subst this
    rw [ite_eq_right hu]
    exact Rq.of_l (backC hY hYq A0 j r0 c0 u Y' R hM hY' hl b) (by simp)

/-- From `B1v` at `S.v`: the next cursor. -/
theorem backB0 (A0 : List Pr) (j : ℕ) (rd ur : List Bool)
    (hp : (rd ++ ur).getLast? = some false) (hrd : rd ≠ []) (Rt : List Pr) (b : ℤ) :
    Rq (zc .B1v b ((ur.map uP).reverse ++ (rd.map rP).reverse ++ (Lft A0 j).reverse) (Sp :: Rt) true)
      (Nx A0 j rd ur Rt b) := by
  unfold Nx
  obtain ⟨r0, c0, rfl⟩ := concat_of_ne hrd
  by_cases hu : ur = []
  · subst hu
    simp only [ite_true]
    have : c0 = false := by simpa using hp
    subst this
    exact Rq.of_l (backW0 A0 j r0 Rt b) (by simp)
  · obtain ⟨u, last, rfl⟩ := concat_of_ne hu
    have : last = false := by
      rw [show r0 ++ [c0] ++ (u ++ [last]) = (r0 ++ [c0] ++ u) ++ [last] by simp, glast] at hp
      simpa using hp
    subst this
    rw [ite_eq_right hu]
    exact Rq.of_l (backC0 A0 j r0 c0 u Rt b) (by simp)

/-- The committed block starts with `RS` (or is empty): the `f = 0` block left of the data
starts with `00`. -/
theorem hdc {com : List Bool} (hc : com = [] ∨ com.head? = some false) (T : List Pr) :
    com.map rP ++ rP false :: T = [] ∨ (com.map rP ++ rP false :: T).head? = some (false, false) := by
  right
  rcases hc with rfl | h
  · simp
  · cases com with
    | nil => simp
    | cons a t => simp at h; simp [h]

/-- The `f = 0` block before the data, split off its last pair. -/
theorem y0_split (com : List Bool) (d : ℕ) :
    ∃ Y0' q2, com.map rP ++ rP false :: List.replicate d fuelP = Y0' ++ [(false, q2)] ∧
      ∀ y ∈ Y0', y.1 = false := by
  rcases d with _ | d
  · exact ⟨com.map rP, false, by simp, by fa⟩
  · exact ⟨com.map rP ++ rP false :: List.replicate d fuelP, true,
      by simp [List.replicate_succ'], by fa⟩

theorem map_const_rev (L : List Pr) (a : Pr) :
    (L.map (fun _ => a)).reverse = List.replicate L.length a := by
  simp [List.map_const']

/-- Delete, data stays nonempty. -/
theorem mDel (A0 : List Pr) (j : ℕ) (rd ur : List Bool)
    (hp : (rd ++ false :: ur).getLast? = some false)
    (com : List Bool) (hcom : com = [] ∨ com.head? = some false)
    (d : ℕ) (x y : Bool) (D : List Bool) (m : ℕ) (b : ℤ) :
    Rq (CurC A0 j rd (false :: ur) (Rr com d (x :: y :: D) m) b)
      (Nx A0 j (rd ++ [false]) ur (Rr com (d + 1) (y :: D) m) b) := by
  unfold CurC Rr
  stp; stp
  refine Rq.of_r (r' := (ur.map uP ++ [Sp]) ++ ((com.map rP ++ rP false :: List.replicate d fuelP) ++
    (uP x :: uP y :: (D.map uP ++ List.replicate m fuelP)))) ?_ (by simp)
  refine walkF (ur.map uP) .F1d _ _ (.inl rfl) (by fa) ?_
  refine cross' (by rfl) (fun c => by cases c <;> rfl) (by rfl) (by decide) (by decide)
    (by decide) (by simp) (by fa) ?_
  stp; stp
  refine Rq.of_l (l' := ((com.map rP ++ rP false :: List.replicate d fuelP) ++ [fuelP]).reverse ++
    Sp :: ((ur.map uP).reverse ++ ((rd ++ [false]).map rP).reverse ++ (Lft A0 j).reverse)) ?_
    (by simp [Function.comp_def, rep_cons])
  exact backB (by rfl) (by decide) A0 j (rd ++ [false]) ur (by simpa using hp) (by simp) _ _ _ (.inr ⟨rfl, by simp⟩)
    (by fa) (by simpa using hdc hcom (List.replicate d fuelP ++ [fuelP]))
    (by simp [List.replicate_succ']) b

/-- Delete the last data bit: the guest halts; next code start. -/
theorem mHalt (A0 : List Pr) (j : ℕ) (rd ur : List Bool)
    (com : List Bool) (d : ℕ) (x : Bool) (m : ℕ) (b : ℤ) :
    Rq (CurC A0 j rd (false :: ur) (Rr com d [x] m) b)
      (zc .PlRv b (((com.map rP ++ rP false :: List.replicate (d + 1) fuelP).reverse ++
        Sp :: ((ur.map uP).reverse ++ ((rd ++ [false]).map rP).reverse ++ (Lft A0 j).reverse)))
        (List.replicate m fuelP) true) := by
  unfold CurC Rr
  stp; stp
  refine Rq.of_r (r' := (ur.map uP ++ [Sp]) ++ ((com.map rP ++ rP false :: List.replicate d fuelP) ++
    (uP x :: List.replicate m fuelP))) ?_ (by simp)
  refine walkF (ur.map uP) .F1d _ _ (.inl rfl) (by fa) ?_
  refine cross' (by rfl) (fun c => by cases c <;> rfl) (by rfl) (by decide) (by decide)
    (by decide) (by simp) (by fa) ?_
  stp; stp
  rcases m with _ | m
  · simp only [List.replicate_zero]
    rw [zc_blank]; stp; rw [zc_blank]
    exact Rq.fin (by simp [List.replicate_succ', Function.comp_def, rep_cons]) rfl
  · simp only [List.replicate_succ]
    stp
    exact Rq.fin (by simp [Function.comp_def, rep_cons]) rfl

/-- Walk across the tail of the queue. Each step complements one bit and
changes the value to append. The initial mode is also a parameter because
the sweep following a beep joins this walk one pair later. -/
theorem flipScan {b : ℤ} : ∀ (D : List Bool) (t : Bool) (l r : List Pr) {c : GCfg (Fin 58)},
    Rq (zc (if (if decBit D.length then t else !t) then .Ga1 else .Ga0) b
        (((D.map Bool.not).map uP).reverse ++ l) r false) c →
    Rq (zc (if t then .Ga1 else .Ga0) b l (D.map uP ++ r) false) c
  | [], t, l, r, c, k => by
    simpa [decBit] using k
  | x :: D, t, l, r, c, k => by
    have ih := flipScan D (!t) (uP (!x) :: l) r (c := c) (by
      simpa [Parity.decBit_succ] using k)
    simp only [List.map_cons, List.cons_append]
    cases t <;> cases x <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_false, ite_true] at ih ⊢ <;> (stp; stp; exact ih)

/-- Both output states begin rollback at a blank pair. -/
theorem noSpace {b : ℤ} (t : Bool) (ys : List Pr) (q : Pr) (l : List Pr)
    (h : SafeRB ys) {c : GCfg (Fin 58)}
    (k : Rq (zc .RbV b l (q :: (ys.map (fun _ => fuelP)).reverse ++ [blank]) true) c) :
    Rq (zc (if t then .Ga1 else .Ga0) b (ys ++ q :: l) [] false) c := by
  rw [zc_blank]
  cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    (stp; stp; exact kRB ys q _ _ (by rfl) (by decide) h k)

/-- A zero front implies a previous deletion. The value of the last
spent pair is one, so the skip can return via `Ff4`. -/
theorem skipSpent {b : ℤ} {L r : List Pr} (hL : ∃ l, L = fuelP :: l) {c : GCfg (Fin 58)}
    (k : Rq (zc .Dn b L (uP false :: r) false) c) :
    Rq (zc .Ea1 b L (uP false :: r) false) c := by
  obtain ⟨l, rfl⟩ := hL
  stp; stp
  exact k

/-- An appended one also has a live flag, so it can use the same return path. -/
theorem afterOne {b : ℤ} {l r : List Pr} {c : GCfg (Fin 58)}
    (k : Rq (zc .B2v b l (Sp :: r) false) c) :
    Rq (zc .Ff4 b l (Sp :: r) false) c := by
  stp; stp
  exact k

/-- `1` with front `0`: nothing appended. -/
theorem mSkip (A0 : List Pr) (j : ℕ) (rd ur : List Bool)
    (hp : (rd ++ true :: ur).getLast? = some false)
    (com : List Bool) (hcom : com = [] ∨ com.head? = some false)
    (d : ℕ) (hd : 0 < d) (D : List Bool) (m : ℕ) (b : ℤ) :
    Rq (CurC A0 j rd (true :: ur) (Rr com d (false :: D) m) b)
      (Nx A0 j (rd ++ [true]) ur (Rr com d (false :: D) m) b) := by
  unfold CurC Rr
  stp; stp
  refine Rq.of_r (r' := ((ur.map uP ++ [Sp]) ++ ((com.map rP ++ rP false ::
    List.replicate d fuelP) ++ (uP false :: (D.map uP ++ List.replicate m fuelP))))) ?_ (by simp)
  refine walkApp ur .F1a0 _ _ (.inl rfl) ?_
  refine crossApp com d _ _ ?_
  have spent : ∀ l, ∃ t, (com.map rP ++ rP false :: List.replicate d fuelP).reverse ++
      l = fuelP :: t := by
    rcases d with _ | d
    · omega
    · simp [List.replicate_succ']
  stp; stp
  refine skipSpent (spent _) ?_
  refine Rq.of_l (l' := (com.map rP ++ rP false :: List.replicate d fuelP).reverse ++
    Sp :: ((ur.map uP).reverse ++ ((rd ++ [true]).map rP).reverse ++ (Lft A0 j).reverse)) ?_
    (by simp)
  exact backB (by rfl) (by decide) A0 j _ ur (by simpa using hp) (by simp) _ _ _ (.inr ⟨rfl, by simp⟩)
    (by fa) (by simpa using hdc hcom (List.replicate d fuelP)) (by simp) b

/-- `1` with front `1` and a free pair: complement the tail and append. -/
theorem mApp (A0 : List Pr) (j : ℕ) (rd ur : List Bool)
    (hp : (rd ++ true :: ur).getLast? = some false)
    (com : List Bool) (hcom : com = [] ∨ com.head? = some false)
    (d : ℕ) (D : List Bool) (m : ℕ) (b : ℤ) :
    Rq (CurC A0 j rd (true :: ur) (Rr com d (true :: D) (m + 1)) b)
      (Nx A0 j (rd ++ [true]) ur (Rr com d (true :: (D.map Bool.not ++ [!decBit D.length])) m) b) := by
  obtain ⟨Y0', q2, hY0, hY0'⟩ := y0_split com d
  have hT : ∀ T, com.map rP ++ (false, false) :: (List.replicate d (false, true) ++ T) =
      Y0' ++ (false, q2) :: T := by
    intro T; simpa using congrArg (· ++ T) hY0
  unfold CurC Rr
  stp; stp
  refine Rq.of_r (r' := ((ur.map uP ++ [Sp]) ++ ((com.map rP ++ rP false :: List.replicate d fuelP) ++
    (uP true :: (D.map uP ++ (fuelP :: List.replicate m fuelP)))))) ?_
    (by simp [List.replicate_succ])
  refine walkApp ur .F1a0 _ _ (.inl rfl) ?_
  refine crossApp com d _ _ ?_
  stp; stp
  refine flipScan D false _ _ ?_
  cases he : decBit D.length <;>
  · simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false]
    stp; stp
    try refine afterOne ?_
    refine Rq.of_l (l' := ((D.map Bool.not).map uP).reverse.reverse.reverse ++ [uP true] ++ (false, q2) ::
      (Y0'.reverse ++ Sp :: ((ur.map uP).reverse ++ ((rd ++ [true]).map rP).reverse ++
        (Lft A0 j).reverse))) ?_ (by rw [hY0]; simp)
    refine kD (by rfl) (by decide) (by simp) (by fa) ?_
    refine walkZ Y0'.reverse (false, q2) Sp _ _ .B2v (.inr rfl)
      (fa_cons rfl (fa_rev hY0')) ?_ ?_
    · have h := hdc hcom (List.replicate d fuelP)
      rw [hY0] at h
      rcases Y0' with _ | ⟨y, Y0'⟩
      · simpa using h
      · simp at h; subst h
        simp only [List.reverse_cons]; rw [← List.cons_append, List.getLast?_append]; simp
    refine Rq.of_r (backB0 A0 j _ ur (by simpa using hp) (by simp) _ b) ?_
    simp only [List.append_assoc]
    rw [hT]; simp

/-- The committed region ends in `1`. When it is empty, the preceding separator
also has value `1`. This tells the machine that the `00` it reached marks the current
guest, so it starts the next placement. -/
theorem rbEnd (com : List Bool) (hc : com = [] ∨ com.getLast? = some true)
    (l r : List Pr) {b : ℤ} {c : GCfg (Fin 58)}
    (k : Rq (zc .PlRv b ((com.map rP).reverse ++ Sp :: l) (fuelP :: r) true) c) :
    Rq (zc .RbV b ((com.map rP).reverse ++ Sp :: l) (rP false :: r) true) c := by
  have h : ∃ x t, (com.map rP).reverse ++ Sp :: l = (x, true) :: t := by
    rcases hc with rfl | hc
    · exact ⟨true, l, rfl⟩
    · obtain ⟨xs, x, rfl⟩ := concat_of_ne (show com ≠ [] by intro h; simp [h] at hc)
      have hx : x = true := by simpa using hc
      subst x
      exact ⟨false, (xs.map rP).reverse ++ Sp :: l, by simp⟩
  obtain ⟨x, t, h⟩ := h
  rw [h] at k ⊢
  stp; stp; stp; stp
  exact k

/-- `1` with front `1` and no free pair: rollback, next code start (rollback flag). -/
theorem mExh (A0 : List Pr) (j : ℕ) (rd ur : List Bool)
    (com : List Bool) (hc : com = [] ∨ com.getLast? = some true) (d : ℕ) (D : List Bool) (b : ℤ) :
    Rq (CurC A0 j rd (true :: ur) (Rr com d (true :: D) 0) b)
      (zc .PlRv b ((com.map rP).reverse ++ Sp :: ((ur.map uP).reverse ++
        ((rd ++ [true]).map rP).reverse ++ (Lft A0 j).reverse))
        (List.replicate (d + 2 + D.length) fuelP) true) := by
  unfold CurC Rr
  stp; stp
  refine Rq.of_r (r' := ((ur.map uP ++ [Sp]) ++ ((com.map rP ++ rP false ::
    List.replicate d fuelP) ++ (uP true :: (D.map uP ++ []))))) ?_ (by simp)
  refine walkApp ur .F1a0 _ _ (.inl rfl) ?_
  refine crossApp com d _ _ ?_
  stp; stp
  refine flipScan D false _ _ ?_
  refine Rq.of_l (l' := (((D.map Bool.not).map uP).reverse ++ [uP true] ++
    List.replicate d fuelP) ++ rP false :: ((com.map rP).reverse ++ Sp ::
      ((ur.map uP).reverse ++ ((rd ++ [true]).map rP).reverse ++ (Lft A0 j).reverse))) ?_
    (by simp)
  refine noSpace _ _ _ _ ?_ ?_
  · rw [← List.map_reverse, List.append_assoc, List.singleton_append]
    exact safeRB_data (safeRB_ones (fun p hp => by rw [List.eq_of_mem_replicate hp])) _
  refine rbEnd com hc _ _ ?_
  rw [← zc_blank2 .PlRv b _ (List.replicate _ fuelP)]
  refine Rq.fin rfl ?_
  rw [map_const_rev]
  simp only [List.append_eq, List.length_append, List.length_reverse, List.length_map,
    List.length_cons, List.length_replicate, List.length_nil]
  rw [← List.cons_append, ← List.replicate_succ]
  congr 2; omega

end Sub
end BBB
