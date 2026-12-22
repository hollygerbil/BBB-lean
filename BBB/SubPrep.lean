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

def prelay (p : Phase) (c : ℕ) (P : List Bool) (f : ℕ) (b : ℤ) :=
  ready p c P (decide (2 ≤ f)) (f - 2) b

abbrev layout (s : St) := prelay s.flag s.C s.P

/-- On exact exhaustion the beep is made at placement, after which
the next guest runs with one nominal pair and a zero seed. -/
def Arrived (p : Phase) (c : ℕ) (P : List Bool) (f : ℕ)
    (b : ℤ) (a : GCfg (Fin 46)) : Prop :=
  if f = 0 then Ring (c + P.length) a (prelay p c P 1 b)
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
    Ring (c + (P ++ List.replicate (n+1) false).length)
      (zc .D b (List.replicate n fuelP ++ blank :: cmdTape (leftPart p c) rd v ur) [uP false] true)
      (prelay p c (P ++ List.replicate (n+1) false) 1 b) := by
  have hl := congrArg List.length hp
  simp only [List.length_append, List.length_cons, List.length_reverse, List.length_map] at hl
  have h := placed p c P rd ur v n false 0 b hp
  rw [List.replicate_zero] at h
  refine (failD _ _ _ ?_).after (by rw [← zc_blank2]; exact h.ra)
  let l := List.replicate n fuelP ++ blank :: (rd.map rP ++ uP v ::
      (ur.map uP ++ fuelP :: List.replicate c (uP false)))
  obtain ⟨xs, ys, eq⟩ : ∃ xs ys, marker p = xs ++ Sp :: ys := by
    cases p <;> exact ⟨[], _, rfl⟩
  refine ⟨l ++ xs, Sp, ys, ?_, rfl, ?_⟩
  · simp [l, leftPart, eq, cmdTape, List.append_assoc]
  · simp [l]
    omega

theorem nextRecord (p : Phase) (c : ℕ) (P rd ur : List Bool) (v : Bool)
    (n f : ℕ) (b : ℤ)
    (hp : P.reverse.map Bool.not = rd ++ v :: ur) :
    ∃ a, Rq (zc .D b (List.replicate n fuelP ++ blank ::
        cmdTape (leftPart p c) rd v ur) (Dtail f) true) a ∧
      Arrived p c (P ++ List.replicate (n+1) false) f b a := by
  rcases f with _ | _ | f
  · exact ⟨_, Rq.refl _, failed p c P rd ur v n b hp⟩
  · refine ⟨prelay p c (P ++ List.replicate (n+1) false) 1 b, ?_, by simp [Arrived]⟩
    rw [← zc_blank2]
    exact placed p c P rd ur v n false 0 b hp
  · refine ⟨prelay p c (P ++ List.replicate (n+1) false) (f+2) b, ?_, by simp [Arrived]⟩
    rw [Dtail, Nat.add_sub_cancel, List.replicate_succ]
    unfold prelay
    rw [decide_eq_true (by omega : 2 ≤ f + 2), Nat.add_sub_cancel]
    exact placed p c P rd ur v n true f b hp

end BBB.Sub
