import BBB.SubExit
import BBB.SubPh2
import BBB.SubRound

/-!
# Placement, decrement, and safe recovery

Rollback reads the value on the highest program pair. Its presence
is automatic after one record has been committed. At the beginning
of a query with at least three digits, the first guest immediately
deletes, so rollback is impossible. The two-digit exception is treated separately.
-/

namespace BBB.Sub

open V2

theorem dec_inv : ∀ {l l' w : List Bool}, dec l = some (l', w) →
    ∃ j, l = List.replicate j false ++ true :: w ∧ l' = List.replicate j true ++ false :: w
  | [], _, _, h => by simp [dec] at h
  | true :: t, l', w, h => by
    simp only [dec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, rfl, rfl⟩
  | false :: t, l', w, h => by
    simp only [dec] at h
    rcases hd : dec t with _ | ⟨q1, q2⟩
    · simp [hd] at h
    · simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨j, h1, h2⟩ := dec_inv hd
      exact ⟨j + 1, by simp [h1, List.replicate_succ], by simp [h2, List.replicate_succ]⟩

theorem dec_none_rep : ∀ {l : List Bool}, dec l = none → l = List.replicate l.length false
  | [], _ => rfl
  | true :: t, h => by simp [dec] at h
  | false :: t, h => by
    simp only [dec, Option.map_eq_none_iff] at h
    simp [List.replicate_succ, ← dec_none_rep h]

/-- A full program, or a program with a high zero. -/
def Good (P : List Bool) : Prop :=
  (∃ n, P = List.replicate n true) ∨ (∃ t, P = t ++ [false])

theorem good_initial : Good s0.P := .inl ⟨2, rfl⟩

theorem positive_of_dec {P P' w : List Bool} (h : dec P = some (P', w)) : P' ≠ [] := by
  obtain ⟨j,_,e⟩ := dec_inv h
  simp [e]

theorem good_qend {s t : St} (hq : qend s = some t) : Good t.P := by
  unfold qend at hq
  split at hq
  · cases hq; exact .inl ⟨_, rfl⟩
  · split at hq
    · contradiction
    · cases hq; exact good_initial

private theorem extend_zero {P P' w : List Bool} (hd : dec (P ++ [false]) = some (P', w)) :
    (P'.reverse.map Bool.not).head? = some true := by
  obtain ⟨j,h,h'⟩ := dec_inv hd
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.singleton_append, List.append_assoc] at hr
  cases hw : w.reverse with
  | nil =>
    rw [hw] at hr
    simp at hr
  | cons a l =>
    rw [hw] at hr
    have : a = false := (List.cons.inj hr).1.symm
    simp [h', hw, this]

theorem high_on_timeout {P P' w : List Bool} {F : ℕ} (hg : Good P)
    (hd : dec P = some (P', w)) (h2 : P = [true, true] → F ≠ 0)
    (hn : ∀ r, r ≤ F → ¬ HaltsWith (guest P') r) :
    (P'.reverse.map Bool.not).head? = some true := by
  rcases hg with ⟨n, rfl⟩ | ⟨t,rfl⟩
  · rcases n with _ | _ | _ | n
    · contradiction
    · cases hd; rfl
    · cases hd
      exact (hn 1 (Nat.pos_of_ne_zero (h2 rfl)) (hr_some hr_two)).elim
    · rw [List.replicate_succ, dec, Option.some.injEq, Prod.mk.injEq] at hd
      rw [← hd.1] at hn
      apply False.elim
      apply hn 0 (Nat.zero_le _)
      rw [guest]
      split
      · exact halts_del []
      rw [List.reverse_cons, List.reverse_replicate, List.map_append, List.map_replicate,
        List.replicate_succ, List.replicate_succ]
      exact halts_del _
  · exact extend_zero hd

def St.phase (s : St) : Phase := if s.flag then .last else .mid

def prelay (p : Phase) (c : ℕ) (P : List Bool) (f : ℕ) (G : List Pr) (b : ℤ) :=
  ready p c P (decide (2 ≤ f)) (f - 2) G b

abbrev layout (s : St) := prelay s.phase s.C s.P

/-- On exact exhaustion the beep is made at placement, after which
the next guest runs with one nominal pair and a zero seed. -/
def Arrived (p : Phase) (c : ℕ) (P : List Bool) (f : ℕ) (G : List Pr)
    (b : ℤ) (a : GCfg (Fin 47)) : Prop :=
  if f = 0 then Ring (c + P.length - 1) a (prelay p c P 1 G b)
  else a = prelay p c P f G b

abbrev Located (s : St) := Arrived s.phase s.C s.P

theorem decrement (p : Phase) (c : ℕ) (x : Bool) (F : ℕ) (G : List Pr) (b : ℤ)
    {P P' w : List Bool} (hd : dec P = some (P', w)) :
    Rq (ready p c P x F G b)
      (Tstart (leftPart p c G) (P'.map Bool.not) (uP x :: List.replicate F fuelP) b) := by
  obtain ⟨j, h, h'⟩ := dec_inv hd
  rw [ready, h, h']
  simpa using decF (leftPart p c G) j (w.map Bool.not) (uP x :: List.replicate F fuelP) b

theorem failed (p : Phase) (c : ℕ) (P rd ur : List Bool) (v : Bool)
    (n : ℕ) (G : List Pr) (b : ℤ) (hp : P.reverse.map Bool.not = rd ++ v :: ur) :
    Ring (c + (P ++ List.replicate (n+1) false).length - 1)
      (zc .D b (List.replicate n fuelP ++ blank :: cmdTape (leftPart p c G) rd v ur) [] true)
      (prelay p c (P ++ List.replicate (n+1) false) 1 G b) := by
  have hl := congrArg List.length hp
  simp only [List.length_append, List.length_cons, List.length_reverse, List.length_map] at hl
  have h := placed p c P rd ur v n false 0 G b hp
  rw [List.replicate_zero] at h
  refine (failD _ _ _ ?_).after (by rw [← zc_blank2]; exact h.ra)
  let l := List.replicate n fuelP ++ blank :: (rd.map rP ++ uP v ::
      (ur.map uP ++ fuelP :: List.replicate c (uP false)))
  obtain ⟨xs, ys, eq⟩ : ∃ xs ys, marker p = xs ++ Sp :: ys := by
    cases p
    · exact ⟨[blank], _, rfl⟩
    · exact ⟨[blank, blank], _, rfl⟩
    · exact ⟨[blank, uP false, blank], _, rfl⟩
  refine ⟨l ++ xs, Sp, ys ++ G, ?_, rfl, ?_⟩
  · simp [l, leftPart, eq, cmdTape, List.append_assoc]
  · simp [l]
    omega

theorem nextRecord (p : Phase) (c : ℕ) (P rd ur : List Bool) (v : Bool)
    (n f : ℕ) (G : List Pr) (b : ℤ)
    (hp : P.reverse.map Bool.not = rd ++ v :: ur) :
    ∃ a, Rq (zc .D b (List.replicate n fuelP ++ blank ::
        cmdTape (leftPart p c G) rd v ur) (List.replicate f fuelP) true) a ∧
      Arrived p c (P ++ List.replicate (n+1) false) f G b a := by
  rcases f with _ | _ | f
  · exact ⟨_, Rq.refl _, failed p c P rd ur v n G b hp⟩
  · refine ⟨prelay p c (P ++ List.replicate (n+1) false) 1 G b, ?_, by simp [Arrived]⟩
    rw [List.replicate_one, ← zc_blank2]
    exact placed p c P rd ur v n false 0 G b hp
  · refine ⟨prelay p c (P ++ List.replicate (n+1) false) (f+2) G b, ?_, by simp [Arrived]⟩
    rw [List.replicate_succ, List.replicate_succ]
    unfold prelay
    rw [decide_eq_true (by omega : 2 ≤ f + 2), Nat.add_sub_cancel]
    exact placed p c P rd ur v n true f G b hp

end BBB.Sub
