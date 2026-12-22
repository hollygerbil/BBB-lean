import BBB.SubExit
import BBB.SubPh2
import BBB.SubRound

/-!
# Placement, decrement, and safe recovery

Both possible high bits are supported on recovery.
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

theorem positive_of_dec {P P' w : List Bool} (h : dec P = some (P', w)) : P' ≠ [] := by
  obtain ⟨j,_,e⟩ := dec_inv h
  simp [e]

/-- The first unary underflow writes the marker four cells to the left. -/
def base (p : Phase) (b : ℤ) : ℤ :=
  if p = .last then b - 4 else b

def prelay (p : Phase) (c : ℕ) (P : List Bool) (f : ℕ) (b : ℤ) :=
  ready p c P true (f - 1) (base p b)

abbrev layout (s : St) := prelay s.flag s.C s.P

/-- On exact exhaustion the machine beeps and continues with one live pair. -/
def Arrived (p : Phase) (c : ℕ) (P : List Bool) (f : ℕ)
    (b : ℤ) (a : GCfg (Fin 45)) : Prop :=
  if f = 0 then Ring (c + P.length + 3) a (prelay p c P 1 b)
  else a = prelay p c P f b

abbrev Located (s : St) := Arrived s.flag s.C s.P

theorem decrement (p : Phase) (c : ℕ) (x : Bool) (F : ℕ) (b : ℤ)
    {P P' w : List Bool} (hd : dec P = some (P', w)) :
    Rq (ready p c P x F b)
      (Tstart (leftPart p c) (P'.map Bool.not) (uP x :: List.replicate F fuelP) b) := by
  obtain ⟨j, h, h'⟩ := dec_inv hd
  rw [ready, h, h']
  simpa using decF (leftPart p c) j w x (List.replicate F fuelP) b

theorem failed (p : Phase) (c : ℕ) (P rd ur : List Bool) (v : Bool)
    (n : ℕ) (b : ℤ) (hp : P.reverse.map Bool.not = rd ++ v :: ur) :
    Ring (c + (P ++ List.replicate (n+1) false).length + 3)
      (zc .D (base p b) (fuelP :: (List.replicate n fuelP ++ blank ::
        cmdTape (leftPart p c) rd v ur)) [uP false] true)
      (prelay p c (P ++ List.replicate (n+1) false) 1 b) := by
  have hl := congrArg List.length hp
  simp only [List.length_append, List.length_cons, List.length_reverse, List.length_map] at hl
  have h := placed p c P rd ur v n 0 (base p b) hp
  refine (failD _ _ _ ?_).after h.ra
  let l := fuelP :: (List.replicate n fuelP ++ blank :: (rd.map rP ++ uP v ::
    (ur.map uP ++ fuelP :: List.replicate c Sp)))
  refine ⟨l, Sp, marker p, ?_, rfl, ?_⟩
  · simp [l, leftPart, cmdTape, List.append_assoc, rep_cons]
  · simp [l]
    omega

theorem nextRecord (p : Phase) (c : ℕ) (P rd ur : List Bool) (v : Bool)
    (n f : ℕ) (b : ℤ)
    (hp : P.reverse.map Bool.not = rd ++ v :: ur) :
    ∃ a, Rq (zc .D (base p b) (fuelP :: (List.replicate n fuelP ++ blank ::
        cmdTape (leftPart p c) rd v ur)) (Dtail f) true) a ∧
      Arrived p c (P ++ List.replicate (n+1) false) f b a := by
  cases f with
  | zero => exact ⟨_, Rq.refl _, failed p c P rd ur v n b hp⟩
  | succ f =>
    exact ⟨_, placed p c P rd ur v n f (base p b) hp, by simp [Arrived, prelay]⟩

end BBB.Sub
