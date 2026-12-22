import BBB.SubExit
import BBB.SubPh2
import BBB.SubChain

/-!
# Placement, decrement, and safe recovery

Rollback reads the value on the highest program pair. Its presence
is automatic after one record has been committed. At the beginning
of a query with at least three digits, the first guest immediately
deletes, so rollback is impossible. Full two-digit queries never arise.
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

/-- A full program, or at least one zero above a nonempty program. -/
def Good (P : List Bool) : Prop :=
  (∃ n, P = List.replicate n true ∧ n ≠ 2) ∨
  (∃ t, P = t ++ [false] ∧ t ≠ [])

theorem good_initial : Good s0.P := .inl ⟨0, rfl, by decide⟩

theorem positive_of_dec {P P' w : List Bool} (h : dec P = some (P', w)) : P' ≠ [] := by
  obtain ⟨j,_,e⟩ := dec_inv h
  simp [e]

theorem good_qend {s t : St} (hg : Good s.P) (hd : dec s.P = none)
    (hq : qend s = some t) : Good t.P := by
  have h1 : s.P.length ≠ 1 := by
    intro e
    rcases hg with ⟨n,en,-⟩ | ⟨a,ea,ha⟩
    · rw [en, List.length_replicate] at e
      subst n
      rw [en] at hd
      contradiction
    · rw [ea, List.length_append, List.length_singleton] at e
      exact ha (List.length_eq_zero_iff.mp (by omega))
  unfold qend at hq
  split at hq
  · cases hq; exact Or.inl ⟨_,rfl,by omega⟩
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

theorem high_on_timeout {P P' w : List Bool} (hg : Good P) (hd : dec P = some (P', w))
    (hn : hr (guest P') ≠ some 0) : (P'.reverse.map Bool.not).head? = some true := by
  rcases hg with ⟨n, rfl, he⟩ | ⟨t,rfl,-⟩
  · rcases n with _ | _ | _ | n
    · contradiction
    · change some ([false], ([] : List Bool)) = some (P', w) at hd
      cases hd
      rfl
    · contradiction
    · rw [List.replicate_succ, dec, Option.some.injEq, Prod.mk.injEq] at hd
      rw [← hd.1] at hn
      exfalso
      apply hn
      rw [guest, List.reverse_cons, List.reverse_replicate,
        List.map_append, List.map_replicate, List.replicate_succ, List.replicate_succ]
      exact hr_eq (halts_del _)
  · exact extend_zero hd

def layout (s : St) (f : ℕ) (b : ℤ) :=
  ready s.flag s.C s.P (decide (2 ≤ f)) (f - 2) b

/-- At exact exhaustion the final spent pair is reused as a separator.
The physical round continues with a zero seed and one nominal pair. -/
def Located (s : St) (f : ℕ) (b : ℤ) (a : GCfg (Fin 48)) : Prop :=
  if f = 0 then ∃ t, Φ t + 1 = Φ s ∧ Ring (Φ t + 1) a (layout t 1 b)
  else a = layout s f b

theorem decrement (s : St) (x : Bool) (F : ℕ) (b : ℤ) {P' w : List Bool}
    (hd : dec s.P = some (P', w)) :
    Rq (ready s.flag s.C s.P x F b)
      (Tstart (leftPart s.flag s.C) (P'.map Bool.not) (uP x :: List.replicate F fuelP) b) := by
  obtain ⟨j, h, h'⟩ := dec_inv hd
  rw [ready, h, h']
  simpa using decF (leftPart s.flag s.C) j (w.map Bool.not) (uP x :: List.replicate F fuelP) b


def afterGuest (s : St) (P : List Bool) (n : ℕ) : St :=
  ⟨s.flag, s.C, P ++ List.replicate (n+1) false⟩

theorem failed (s : St) (P rd ur : List Bool)
    (n : ℕ) (b : ℤ) (hp : P.reverse.map Bool.not ++ [false] = rd ++ false :: ur) :
    Ring (Φ (afterGuest s P n) + 1)
      (zc .D b (List.replicate (n+1) fuelP ++ blank ::
        cmdTape (leftPart s.flag s.C) rd false ur) [] true)
      (layout (afterGuest s P n) 1 b) := by
  have hl := congrArg List.length hp
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse,
    List.length_map] at hl
  rw [List.replicate_succ, List.cons_append]
  refine (failD _ _ _ ?_ ?_).after (placed s.flag s.C P rd ur false n false 0 b hp).ra
  · simp [afterGuest, cmdTape, leftPart, Φ]
    omega
  · refine ⟨List.replicate n fuelP ++ blank :: (rd.map rP ++ uP false ::
      (ur.map uP ++ fuelP :: (List.replicate s.C (uP false) ++ [Sp, uP s.flag, Sp]))), ?_⟩
    simp [cmdTape, leftPart]

theorem nextRecord (s : St) (P rd ur : List Bool) (v : Bool)
    (n f : ℕ) (b : ℤ)
    (hp : P.reverse.map Bool.not ++ [false] = rd ++ v :: ur)
    (hn : f = 0 → v = false ∧ n ≠ 0) :
    ∃ a, Rq (zc .D b (List.replicate n fuelP ++ blank ::
        cmdTape (leftPart s.flag s.C) rd v ur) (List.replicate f fuelP) true) a ∧
      Located (afterGuest s P n) f b a := by
  rcases f with _ | _ | f
  · obtain ⟨rfl, hn'⟩ := hn rfl
    rcases n with _ | n
    · contradiction
    refine ⟨_, Rq.refl _, ?_⟩
    rw [Located, ite_eq_left rfl]
    refine ⟨afterGuest s P n, ?_, failed s P rd ur n b hp⟩
    simp [Φ, afterGuest, Nat.add_assoc]
  · refine ⟨layout (afterGuest s P n) 1 b, ?_, by simp [Located]⟩
    rw [List.replicate_one, ← zc_blank2]
    exact placed s.flag s.C P rd ur v n false 0 b hp
  · refine ⟨layout (afterGuest s P n) (f+2) b, ?_, by simp [Located]⟩
    rw [List.replicate_succ, List.replicate_succ]
    unfold layout afterGuest
    rw [decide_eq_true (by omega : 2 ≤ f + 2), Nat.add_sub_cancel]
    exact placed s.flag s.C P rd ur v n true f b hp

end BBB.Sub
