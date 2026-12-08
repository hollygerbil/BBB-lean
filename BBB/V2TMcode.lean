import BBB.V2TMrun
import BBB.V2Chain

/-!
# V2, embedding layer 3: from a halting TM to a halting guest code

Designed by Claude (Anthropic) under Alon Yuval's direction.
The symbols `Sym k` are numbered injectively below `nS k = 32 k + 33`; the productions become a
numeric 2-tag' system (layer 2), then a cyclic tag system and a guest code (layer 1).
-/

namespace BBB
namespace V2

open Classical

section numbering
variable {k : ℕ}

def kN : Kind → ℕ
  | .H => 0 | .a => 1 | .M => 2 | .b => 3

theorem kN_lt (x : Kind) : kN x < 4 := by cases x <;> simp [kN]

theorem kN_inj {x y : Kind} (h : kN x = kN y) : x = y := by
  cases x <;> cases y <;> simp_all [kN]

theorem bnat_le (b : Bool) : bnat b ≤ 1 := by cases b <;> simp [bnat]

theorem bnat_inj {b c : Bool} (h : bnat b = bnat c) : b = c := by
  cases b <;> cases c <;> simp_all [bnat]

def idx (q : Fin (k + 1)) (h : Bool) (x : Kind) : ℕ := 8 * q.val + 4 * bnat h + kN x

theorem idx_lt (q : Fin (k + 1)) (h : Bool) (x : Kind) : idx q h x < 8 * (k + 1) := by
  have := q.isLt; have := bnat_le h; have := kN_lt x; unfold idx; omega

theorem idx_inj {q q' : Fin (k + 1)} {h h' : Bool} {x x' : Kind}
    (e : idx q h x = idx q' h' x') : q = q' ∧ h = h' ∧ x = x' := by
  have := bnat_le h; have := bnat_le h'; have := kN_lt x; have := kN_lt x'
  unfold idx at e
  refine ⟨Fin.ext (by omega), bnat_inj (by omega), kN_inj (by omega)⟩

def nS (k : ℕ) : ℕ := 1 + 32 * (k + 1)

def encS : Sym k → ℕ
  | .z => 0
  | .conf q h x => 1 + idx q h x
  | .r1 q h x => 1 + 8 * (k + 1) + idx q h x
  | .r2 q h x pr => 1 + 16 * (k + 1) + 2 * idx q h x + bnat pr

theorem encS_lt (s : Sym k) : encS s < nS k := by
  unfold nS
  rcases s with _ | ⟨q, h, x⟩ | ⟨q, h, x⟩ | ⟨q, h, x, pr⟩
  · simp only [encS]; omega
  · have := idx_lt q h x; simp only [encS]; omega
  · have := idx_lt q h x; simp only [encS]; omega
  · have := idx_lt q h x; have := bnat_le pr; simp only [encS]; omega

theorem encS_inj {s s' : Sym k} (e : encS s = encS s') : s = s' := by
  rcases s with _ | ⟨q, h, x⟩ | ⟨q, h, x⟩ | ⟨q, h, x, pr⟩ <;>
  rcases s' with _ | ⟨q', h', x'⟩ | ⟨q', h', x'⟩ | ⟨q', h', x', pr'⟩ <;>
  simp only [encS] at e <;>
  first
  | rfl
  | (have := idx_lt q h x; omega)
  | (have := idx_lt q' h' x'; omega)
  | (have := idx_lt q h x; have := idx_lt q' h' x'; omega)
  | (obtain ⟨rfl, rfl, rfl⟩ := idx_inj (show idx q h x = idx q' h' x' by omega); rfl)
  | (have := bnat_le pr; have := bnat_le pr'; have := idx_lt q h x; have := idx_lt q' h' x'
     obtain ⟨rfl, rfl, rfl⟩ := idx_inj (show idx q h x = idx q' h' x' by omega)
     rw [bnat_inj (show bnat pr = bnat pr' by omega)])

end numbering

section maps

/-- A renaming of a 2-tag' system into a numeric one. -/
theorem trun_map {α : Type} (f : α → List α) (e : α → ℕ) (P : List (List ℕ))
    (hP : ∀ a, P.getD (e a) [] = (f a).map e) :
    ∀ N (w u : List α), TrunF f w N = some u → Trun P (w.map e) N = some (u.map e)
  | 0, w, u, h => by simp only [TrunF, Option.some.injEq] at h; subst h; rfl
  | N + 1, w, u, h => by
    simp only [TrunF, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, hs⟩ := h
    simp only [Trun, trun_map f e P hP N w v hv, Option.bind_some]
    cases v with
    | nil => simp [TstepF] at hs
    | cons a v' =>
      simp only [TstepF, Option.some.injEq] at hs
      subst hs
      simp only [List.map_cons, Tstep, hP, List.map_append, List.map_drop]

end maps

section prods
variable {k : ℕ} (M : TM k)

theorem prod_len (s : Sym k) : (prod M s).length ≤ 4 := by
  rcases s with _ | ⟨q, h, x⟩ | ⟨q, h, x⟩ | ⟨q, h, x, pr⟩
  · simp [prod]
  · cases x <;> simp only [prod] <;> split_ifs <;> simp
  · simp [prod]
  · cases pr <;> simp only [prod] <;> (try split_ifs) <;> simp

/-- The numeric productions. -/
noncomputable def Pn : List (List ℕ) :=
  (List.range (nS k)).map (fun a => if h : ∃ s : Sym k, encS s = a then (prod M h.choose).map encS
    else [])

theorem Pn_getD (s : Sym k) : (Pn M).getD (encS s) [] = (prod M s).map encS := by
  have hex : ∃ s' : Sym k, encS s' = encS s := ⟨s, rfl⟩
  simp only [Pn, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (encS_lt s),
    Option.map_some, Option.getD_some, hex, dite_true]
  rw [encS_inj hex.choose_spec]

theorem Pn_valid (a : ℕ) : ValidW (nS k) ((Pn M).getD a []) := by
  intro x hx
  simp only [Pn, List.getD_eq_getElem?_getD, List.getElem?_map] at hx
  by_cases ha : a < nS k
  · simp only [List.getElem?_range ha, Option.map_some, Option.getD_some] at hx
    split_ifs at hx
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx; exact encS_lt s
    · simp at hx
  · simp [List.getElem?_eq_none (show (List.range (nS k)).length ≤ a by rw [List.length_range]; omega)] at hx

theorem Pn_len (a : ℕ) : ((Pn M).getD a []).length ≤ 4 := by
  simp only [Pn, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases ha : a < nS k
  · simp only [List.getElem?_range ha, Option.map_some, Option.getD_some]
    split_ifs
    · simpa using prod_len M _
    · simp
  · simp [List.getElem?_eq_none (show (List.range (nS k)).length ≤ a by rw [List.length_range]; omega)]

end prods

section sizes

theorem len_toks (B : ℕ) : ∀ βs : List (List Bool), (∀ β ∈ βs, β.length ≤ B) →
    (toks βs).length ≤ βs.length * (2 * B + 1)
  | [], _ => by simp [toks]
  | β :: βs, h => by
    rw [toks_cons, List.length_append, List.length_cons]
    have h1 := h β (by simp)
    have h2 := len_toks B βs (fun b hb => h b (by simp [hb]))
    have : (tokB β).length = 2 * β.length + 1 := by
      simp [tokB, List.length_flatMap]; ring
    rw [this]; nlinarith

theorem len_encd (l : List Bool) : (encd l).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]; ring

theorem len_encw (n : ℕ) (w : List ℕ) : (encw n w).length = n * w.length := by
  induction w with
  | nil => simp [encw]
  | cons a w ih => simp only [encw, List.flatMap_cons, List.length_append] at ih ⊢; rw [ih]
                   simp [onehot]; ring

theorem len_apps {n : ℕ} {P : List (List ℕ)} (hP : ∀ a, (P.getD a []).length ≤ 4) :
    ∀ β ∈ appsOf n P, β.length ≤ 4 * n := by
  intro β hβ
  simp only [appsOf, List.mem_append, List.mem_map, List.mem_range, List.mem_replicate] at hβ
  rcases hβ with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
  · rw [len_encw]; have := hP a; nlinarith
  · simp

theorem len_βs {apps : List (List Bool)} {w : List Bool} {B : ℕ} (hw : w.length ≤ B)
    (ha : ∀ β ∈ apps, β.length ≤ B) : ∀ β ∈ βsOf apps w, β.length ≤ 2 * B := by
  intro β hβ
  simp only [βsOf, List.mem_cons, List.mem_map, List.mem_range] at hβ
  rcases hβ with rfl | ⟨j, -, rfl⟩
  · rw [len_encd]; omega
  · split_ifs
    · rw [len_encd, List.getD_eq_getElem?_getD]
      cases hg : apps[j / 2]? with
      | none => simp
      | some x => simp only [Option.getD_some]; have := ha x (List.mem_of_getElem? hg); omega
    · simp

end sizes

section code
variable {k : ℕ} (M : TM k)

/-- The code-length bound: `|toks| ≤ Lb k`. -/
def Lb (k : ℕ) : ℕ := 4 * nS k * (16 * nS k + 1)

theorem W0_len : (W0 (k := k)).length = 4 := by simp [W0, Wc, flatP]

/-- **Layer 3.** A halting `k`-state TM yields a guest code below `2 ^ Lb k` that halts, no
sooner than the TM. -/
theorem tm_code (hM : M.Halts) : ∃ m < 2 ^ Lb k, (∃ i, HaltsBy m i) ∧ M.rt ≤ ht m := by
  obtain ⟨N, hN, hrun⟩ := tm_tag M hM
  have h1 := trun_map (prod M) encS (Pn M) (Pn_getD M) N _ _ hrun
  simp only [List.map_nil] at h1
  have hn : 1 ≤ nS k := by unfold nS; omega
  have hw : ValidW (nS k) ((W0 (k := k)).map encS) := by
    intro x hx; obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx; exact encS_lt s
  obtain ⟨K, j, hK, hcts⟩ := CTS_of_tag hn (fun a _ => Pn_valid M a) hw h1
  have hp : 1 ≤ (appsOf (nS k) (Pn M)).length := by rw [appsOf_length]; omega
  obtain ⟨hh, hht⟩ := guest_of_CTS hp _ hcts
  refine ⟨_, ?_, hh, by omega⟩
  refine lt_of_lt_of_le (ofBits_lt _) (Nat.pow_le_pow_right (by norm_num) ?_)
  have hwl : (encw (nS k) ((W0 (k := k)).map encS)).length ≤ 4 * nS k := by
    rw [len_encw, List.length_map, W0_len]; omega
  have := len_toks _ _ (len_βs hwl (len_apps (Pn_len M)))
  rw [βsOf_length hp, appsOf_length] at this
  unfold Lb; nlinarith

end code

/-- **Γ dominates BB** once the code length fits: `Lb k ≤ 2 ^ x ⇒ BB k ≤ Γ x`. -/
theorem BB_le_Γ {k x : ℕ} (hx : Lb k ≤ 2 ^ x) : BB k ≤ Γ x := by
  have hmem : BB k ∈ rtsTM k := Finset.max'_mem _ (rtsTM_nonempty k)
  obtain ⟨M, hM, hrt⟩ := Finset.mem_image.mp hmem
  obtain ⟨m, hm, -, hht⟩ := tm_code M (Finset.mem_filter.mp hM).2
  rw [← hrt]
  refine le_trans hht (Finset.le_sup (Finset.mem_range.mpr ?_))
  exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hx)

end V2
end BBB
