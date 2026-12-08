import BBB.V2Embed2

/-!
# V2, embedding layer 3: Turing machines as 2-tag' systems (tools)

Designed by Claude (Anthropic) under Alon Yuval's direction.
Generic 2-tag' over any alphabet `α` with productions `f : α → List α`; reading pairs; reading
shifted pairs (offset 1); renaming to the numeric systems of layer 2.
-/

namespace BBB
namespace V2

section generic
variable {α : Type} (f : α → List α)

def TstepF (w : List α) : Option (List α) :=
  match w with
  | [] => none
  | a :: w' => some ((w' ++ f a).drop 1)

def TrunF (w : List α) : ℕ → Option (List α)
  | 0 => some w
  | k + 1 => (TrunF w k).bind (TstepF f)

theorem TrunF_add (w : List α) : ∀ a b,
    TrunF f w (a + b) = (TrunF f w a).bind (fun u => TrunF f u b)
  | a, 0 => by simp [TrunF]
  | a, b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 by ring]
    simp only [TrunF, TrunF_add w a b, Option.bind_assoc]

theorem TrunF_one (w : List α) : TrunF f w 1 = TstepF f w := by simp [TrunF]

def flatP (xs : List (α × α)) : List α := xs.flatMap (fun p => [p.1, p.2])

/-- Reading pairs: each first symbol read, each second deleted. -/
theorem TrunF_pairs : ∀ (xs : List (α × α)) (R : List α),
    TrunF f (flatP xs ++ R) xs.length = some (R ++ (xs.map (fun p => f p.1)).flatten)
  | [], R => by simp [TrunF, flatP]
  | (x, y) :: xs, R => by
    rw [List.length_cons, show xs.length + 1 = 1 + xs.length by ring, TrunF_add, TrunF_one]
    simp only [TstepF, flatP, List.flatMap_cons, List.cons_append, List.nil_append,
      Option.bind_some, List.drop_one, List.tail_cons]
    have := TrunF_pairs xs (R ++ f x)
    simp only [flatP] at this
    rw [List.append_assoc] at this ⊢
    rw [this]
    simp

/-- Reading pairs at offset 1: the first symbol of the first pair is already gone; the second
symbols are read; the last read deletes the first symbol of what follows. -/
theorem TrunF_shift : ∀ (xs : List (α × α)) (R : List α), xs ≠ [] →
    TrunF f ((flatP xs).tail ++ R) xs.length =
      some ((R ++ (xs.map (fun p => f p.2)).flatten).tail)
  | [], _, h => absurd rfl h
  | [(a, a')], R, _ => by simp [flatP, TrunF, TstepF]
  | (a, a') :: (b, b') :: xs, R, _ => by
    rw [List.length_cons, show ((b, b') :: xs).length + 1 = 1 + ((b, b') :: xs).length by ring,
      TrunF_add, TrunF_one]
    simp only [flatP, List.flatMap_cons, List.cons_append, List.nil_append, List.tail_cons,
      TstepF, Option.bind_some, List.drop_one, List.tail_cons]
    have := TrunF_shift ((b, b') :: xs) (R ++ f a') (by simp)
    simp only [flatP, List.flatMap_cons, List.cons_append, List.nil_append, List.tail_cons,
      List.length_cons] at this
    rw [List.append_assoc] at this ⊢
    rw [List.length_cons, this]
    simp

end generic

section generic2
variable {α : Type} (f : α → List α)

/-- A single symbol followed by units of equal symbols: every symbol read once, the last read
deletes the first symbol of what follows. -/
theorem TrunF_single_units : ∀ (s : α) (us : List α) (R : List α),
    TrunF f (s :: flatP (us.map (fun u => (u, u))) ++ R) (us.length + 1) =
      some ((R ++ f s ++ (us.map f).flatten).tail)
  | s, [], R => by simp [flatP, TrunF, TstepF]
  | s, u :: us, R => by
    rw [List.length_cons, show us.length + 1 + 1 = 1 + (us.length + 1) by ring, TrunF_add,
      TrunF_one]
    simp only [flatP, List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
      TstepF, Option.bind_some, List.drop_one, List.tail_cons]
    have := TrunF_single_units u us (R ++ f s)
    simp only [flatP, List.cons_append] at this
    rw [List.append_assoc] at this ⊢
    rw [this]
    simp [List.append_assoc]

end generic2

end V2
end BBB
