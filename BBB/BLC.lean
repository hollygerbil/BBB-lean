import BBB.BL

/-!
# Compiling counter programs to the block layout

`compile lay p`: register `i` is the block at position `lay.idxOf i`. Correctness:
`NProg.Eval p r r'` and all registers of `p` in `lay` (a duplicate-free list) give a run
from `encT lay r` to `encT lay r'`, head at 0. The state count is `size lay p`:
`inc i ↦ pos + 6`, `dec i ↦ pos + 12`, `loop i b ↦ pos + 8 + size b`.
-/

set_option linter.unusedSectionVars false

namespace BBB
namespace BL

open Frag NProg

def encT (lay : List ℕ) (r : ℕ → ℕ) : ℤ → Bool := tapeL (encL (lay.map r))

theorem lay_split {lay : List ℕ} (hnd : lay.Nodup) {i : ℕ} (hi : i ∈ lay) (r : ℕ → ℕ) (v : ℕ) :
    lay.map (Function.update r i v) =
      (lay.take (lay.idxOf i)).map r ++ v :: (lay.drop (lay.idxOf i + 1)).map r := by
  have hp : lay.idxOf i < lay.length := List.idxOf_lt_length_of_mem hi
  have hsplit : lay = lay.take (lay.idxOf i) ++ i :: lay.drop (lay.idxOf i + 1) := by
    conv_lhs => rw [← List.take_append_drop (lay.idxOf i) lay]
    rw [List.drop_eq_getElem_cons hp, List.getElem_idxOf hp]
  have hnd' := hnd
  rw [hsplit] at hnd'
  rw [List.nodup_append] at hnd'
  obtain ⟨-, hB, hdis⟩ := hnd'
  have hiA : i ∉ lay.take (lay.idxOf i) := fun h => hdis i h i (by simp) rfl
  have hiB : i ∉ lay.drop (lay.idxOf i + 1) := (List.nodup_cons.mp hB).1
  conv_lhs => rw [hsplit]
  rw [List.map_append, List.map_cons, Function.update_self]
  congr 1
  · exact List.map_congr_left fun x hx => Function.update_of_ne (fun (e : x = i) => hiA (e ▸ hx)) _ _
  · congr 1
    exact List.map_congr_left fun x hx => Function.update_of_ne (fun (e : x = i) => hiB (e ▸ hx)) _ _

theorem lay_split' {lay : List ℕ} (hnd : lay.Nodup) {i : ℕ} (hi : i ∈ lay) (r : ℕ → ℕ) :
    lay.map r = (lay.take (lay.idxOf i)).map r ++ r i :: (lay.drop (lay.idxOf i + 1)).map r := by
  have := lay_split hnd hi r (r i)
  rwa [Function.update_eq_self] at this

theorem pre_len {lay : List ℕ} {i : ℕ} (hi : i ∈ lay) (r : ℕ → ℕ) :
    ((lay.take (lay.idxOf i)).map r).length = lay.idxOf i := by
  have := List.idxOf_lt_length_of_mem hi
  simp; omega

/-! ## The compiler -/

def St (lay : List ℕ) : NProg → Type
  | .inc i => IncS (lay.idxOf i)
  | .dec i => DecS (lay.idxOf i)
  | .seq p q => St lay p ⊕ St lay q
  | .loop i b => TestS (lay.idxOf i) ⊕ St lay b

def fin (lay : List ℕ) : (p : NProg) → Fintype (St lay p)
  | .inc _ => (inferInstance : Fintype (IncS _))
  | .dec _ => (inferInstance : Fintype (DecS _))
  | .seq p q => letI := fin lay p; letI := fin lay q; (inferInstance : Fintype (St lay p ⊕ St lay q))
  | .loop _ b => letI := fin lay b; (inferInstance : Fintype (TestS _ ⊕ St lay b))

def deq (lay : List ℕ) : (p : NProg) → DecidableEq (St lay p)
  | .inc _ => (inferInstance : DecidableEq (IncS _))
  | .dec _ => (inferInstance : DecidableEq (DecS _))
  | .seq p q => letI := deq lay p; letI := deq lay q;
      (inferInstance : DecidableEq (St lay p ⊕ St lay q))
  | .loop _ b => letI := deq lay b; (inferInstance : DecidableEq (TestS _ ⊕ St lay b))

instance (lay : List ℕ) (p : NProg) : Fintype (St lay p) := fin lay p
instance (lay : List ℕ) (p : NProg) : DecidableEq (St lay p) := deq lay p

def compile (lay : List ℕ) : (p : NProg) → Frag (St lay p) Unit
  | .inc i => incB (lay.idxOf i)
  | .dec i => decB (lay.idxOf i)
  | .seq p q => Frag.wire (compile lay p) (compile lay q) fun _ => .inl (compile lay q).start
  | .loop i b => Frag.loop (Frag.wire (testB (lay.idxOf i))
      ((compile lay b).mapExit fun _ => (.inl () : Unit ⊕ Unit))
      fun s => if s then .inl (compile lay b).start else .inr (.inr ()))

/-- Every register of the program is in the layout. -/
def InLay (lay : List ℕ) : NProg → Prop
  | .inc i => i ∈ lay
  | .dec i => i ∈ lay
  | .seq p q => InLay lay p ∧ InLay lay q
  | .loop i b => i ∈ lay ∧ InLay lay b

theorem compile_correct {lay : List ℕ} (hnd : lay.Nodup) {p : NProg} {r r' : ℕ → ℕ}
    (he : p.Eval r r') (hl : InLay lay p) :
    ∃ K, (compile lay p).Runs (compile lay p).start (encT lay r) 0 K () (encT lay r') 0 := by
  induction he with
  | inc i r =>
    have hi : i ∈ lay := hl
    obtain ⟨K, hK⟩ := incB_runs ((lay.take (lay.idxOf i)).map r)
      ((lay.drop (lay.idxOf i + 1)).map r) (r i)
    rw [pre_len hi] at hK
    refine ⟨K, ?_⟩
    simp only [compile, encT]
    rw [lay_split' hnd hi r, lay_split hnd hi r]
    exact hK
  | dec i r =>
    have hi : i ∈ lay := hl
    obtain ⟨K, hK⟩ := decB_runs ((lay.take (lay.idxOf i)).map r)
      ((lay.drop (lay.idxOf i + 1)).map r) (r i)
    rw [pre_len hi] at hK
    refine ⟨K, ?_⟩
    simp only [compile, encT]
    rw [lay_split' hnd hi r, lay_split hnd hi r]
    exact hK
  | seq _ _ ih1 ih2 =>
    obtain ⟨K1, h1⟩ := ih1 hl.1
    obtain ⟨K2, h2⟩ := ih2 hl.2
    exact ⟨K1 + K2, Frag.Runs.wire_through _ _ _ h1 rfl h2⟩
  | @loopZ i b r hz =>
    have hi : i ∈ lay := hl.1
    obtain ⟨K, hK⟩ := testB_runs ((lay.take (lay.idxOf i)).map r)
      ((lay.drop (lay.idxOf i + 1)).map r) (r i)
    rw [pre_len hi, ← lay_split' hnd hi r, hz] at hK
    exact ⟨K, Frag.Runs.loop_exit _ (Frag.Runs.wire_out _ _ _ hK rfl)⟩
  | @loopS i b r r1 r2 hnz _ _ ihb ihl =>
    have hi : i ∈ lay := hl.1
    obtain ⟨K, hK⟩ := testB_runs ((lay.take (lay.idxOf i)).map r)
      ((lay.drop (lay.idxOf i + 1)).map r) (r i)
    rw [pre_len hi, ← lay_split' hnd hi r, show decide (0 < r i) = true by simp; omega] at hK
    obtain ⟨Kb, hb⟩ := ihb hl.2
    obtain ⟨Kl, hl'⟩ := ihl hl
    exact ⟨K + Kb + Kl, Frag.Runs.loop_again _
      (Frag.Runs.wire_through _ _ _ hK rfl (hb.mapExit _)) hl'⟩

/-! ## State count -/

def size (lay : List ℕ) : NProg → ℕ
  | .inc i => lay.idxOf i + 6
  | .dec i => lay.idxOf i + 12
  | .seq p q => size lay p + size lay q
  | .loop i b => lay.idxOf i + 8 + size lay b

theorem card_St (lay : List ℕ) : ∀ p : NProg, Fintype.card (St lay p) = size lay p
  | .inc i => by change Fintype.card (Fin _ ⊕ Fin 6) = _; simp [size]
  | .dec i => by change Fintype.card (Fin _ ⊕ Fin 12) = _; simp [size]
  | .seq p q => by
    change Fintype.card (St lay p ⊕ St lay q) = _
    rw [Fintype.card_sum, card_St lay p, card_St lay q]; rfl
  | .loop i b => by
    change Fintype.card (TestS _ ⊕ St lay b) = _
    rw [Fintype.card_sum, card_St lay b]; simp [size]

end BL
end BBB
