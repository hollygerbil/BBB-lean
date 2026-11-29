import BBB.Compute
import BBB.Frag

/-!
# Layer 4a: finite (zipper) simulation of machines, and numeric machine codes

* `ZCfg`: zipper configuration (left list, scanned symbol, right list);
  `zstep` simulates `TM.step` exactly (`Rel` is preserved), so halting times agree.
* `tmOfCode k m`: the `k`-state machine whose transition `(q, s)` is digit
  `2q + s` of `m` in base `B k = 4 (k + 1)`; every machine has a code `< B^(2k)`.
-/

set_option linter.unusedSectionVars false

namespace BBB

variable {n : ℕ}

structure ZCfg (n : ℕ) where
  state : Option (Fin n)
  l : List Bool
  a : Bool
  r : List Bool

def zstep (M : TM n) (c : ZCfg n) : ZCfg n :=
  match c.state with
  | none => c
  | some q =>
    let x := M q c.a
    if x.2.1 then ⟨x.2.2, x.1 :: c.l, c.r.headD false, c.r.tail⟩
    else ⟨x.2.2, c.l.tail, c.l.headD false, x.1 :: c.r⟩

/-- A function-tape configuration and a zipper describe the same situation. -/
def Rel (c : Cfg n) (z : ZCfg n) : Prop :=
  c.state = z.state ∧ c.tape c.head = z.a ∧
    (∀ i : ℕ, c.tape (c.head - 1 - i) = z.l.getD i false) ∧
    (∀ i : ℕ, c.tape (c.head + 1 + i) = z.r.getD i false)

theorem getD_tail (L : List Bool) (i : ℕ) : L.tail.getD i false = L.getD (i + 1) false := by
  cases L <;> simp

theorem headD_eq (L : List Bool) : L.headD false = L.getD 0 false := by cases L <;> simp

theorem rel_step (M : TM n) {c : Cfg n} {z : ZCfg n} (h : Rel c z) : Rel (M.step c) (zstep M z) := by
  obtain ⟨hs, ha, hl, hr⟩ := h
  rcases c with ⟨st, tape, head⟩
  rcases z with ⟨zst, l, a, r⟩
  simp only at hs ha hl hr
  subst hs
  cases st with
  | none => exact ⟨rfl, ha, hl, hr⟩
  | some q =>
    simp only [TM.step, zstep]
    rw [ha]
    cases hd : (M q a).2.1
    · -- move left
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨rfl, ?_, fun i => ?_, fun i => ?_⟩
      · simp only
        rw [Function.update_of_ne (by omega), headD_eq, ← hl 0]; congr 1; ring
      · simp only
        rw [Function.update_of_ne (by omega), getD_tail, ← hl (i + 1)]; congr 1; push_cast; ring
      · simp only
        rcases i with _ | i
        · simp
        · rw [Function.update_of_ne (by omega)]
          simp only [List.getD_cons_succ]
          rw [← hr i]; congr 1; push_cast; ring
    · -- move right
      simp only [ite_true]
      refine ⟨rfl, ?_, fun i => ?_, fun i => ?_⟩
      · simp only
        rw [Function.update_of_ne (by omega), headD_eq, ← hr 0]; congr 1; ring
      · simp only
        rcases i with _ | i
        · simp
        · rw [Function.update_of_ne (by omega)]
          simp only [List.getD_cons_succ]
          rw [← hl i]; congr 1; push_cast; ring
      · simp only
        rw [Function.update_of_ne (by omega), getD_tail, ← hr (i + 1)]; congr 1; push_cast; ring

def ZCfg.init (n : ℕ) : ZCfg n := ⟨(Cfg.init n).state, [], false, []⟩

theorem rel_init : Rel (Cfg.init n) (ZCfg.init n) :=
  ⟨rfl, rfl, fun i => by simp [Cfg.init, ZCfg.init], fun i => by simp [Cfg.init, ZCfg.init]⟩

theorem rel_iter (M : TM n) (t : ℕ) : Rel (M.cfgAt t) ((zstep M)^[t] (ZCfg.init n)) := by
  induction t with
  | zero => exact rel_init
  | succ t ih =>
    rw [cfgAt_succ, Function.iterate_succ_apply']
    exact rel_step M ih

/-- Halting can be read off the zipper simulation. -/
theorem haltsBy_iff_z (M : TM n) (t : ℕ) :
    M.HaltsBy t ↔ ((zstep M)^[t] (ZCfg.init n)).state = none := by
  unfold TM.HaltsBy; rw [(rel_iter M t).1]

/-! ## Numeric codes -/

/-- Digit base for `k`-state machines. -/
def Bk (k : ℕ) : ℕ := 4 * (k + 1)

def digit (k m i : ℕ) : ℕ := m / Bk k ^ i % Bk k

theorem digit_lt (k m i : ℕ) : digit k m i < Bk k := Nat.mod_lt _ (by simp [Bk])

/-- Decode one transition digit. -/
def decT (k d : ℕ) : Bool × Bool × Option (Fin k) :=
  (d % 2 == 1, d / 2 % 2 == 1, if h : 0 < d / 4 ∧ d / 4 - 1 < k then some ⟨d / 4 - 1, h.2⟩ else none)

def encT {k : ℕ} (x : Bool × Bool × Option (Fin k)) : ℕ :=
  x.1.toNat + 2 * x.2.1.toNat + 4 * (x.2.2.map (·.val + 1)).getD 0

theorem encT_lt {k : ℕ} (x : Bool × Bool × Option (Fin k)) : encT x < Bk k := by
  rcases x with ⟨w, d, _ | q⟩ <;> simp only [encT, Bk, Option.map_none, Option.getD_none,
    Option.map_some, Option.getD_some]
  · cases w <;> cases d <;> simp <;> omega
  · have := q.isLt; cases w <;> cases d <;> simp <;> omega

theorem decT_encT {k : ℕ} (x : Bool × Bool × Option (Fin k)) : decT k (encT x) = x := by
  rcases x with ⟨w, d, o⟩
  set j := (o.map (·.val + 1)).getD 0 with hj
  have he : encT (w, d, o) = w.toNat + 2 * d.toNat + 4 * j := rfl
  have h1 : encT (w, d, o) % 2 = w.toNat := by rw [he]; cases w <;> cases d <;> simp <;> omega
  have h2 : encT (w, d, o) / 2 % 2 = d.toNat := by rw [he]; cases w <;> cases d <;> simp <;> omega
  have h3 : encT (w, d, o) / 4 = j := by rw [he]; cases w <;> cases d <;> simp <;> omega
  simp only [decT, h1, h2, h3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · cases w <;> rfl
  · cases d <;> rfl
  · cases o with
    | none => simp [hj]
    | some q =>
      have := q.isLt
      simp only [hj, Option.map_some, Option.getD_some]
      rw [dite_eq_left ⟨by omega, by omega⟩]
      congr 1

def tmOfCode (k m : ℕ) : TM k := fun q s => decT k (digit k m (2 * q.val + s.toNat))

/-- Base-`B` digit extraction from `ofDigits`. -/
theorem ofDigits_digit (B : ℕ) (hB : 1 < B) :
    ∀ (L : List ℕ), (∀ x ∈ L, x < B) → ∀ i, Nat.ofDigits B L / B ^ i % B = L.getD i 0
  | [], _, i => by simp [Nat.ofDigits]
  | d :: L, h, 0 => by
    simp only [Nat.ofDigits_cons, pow_zero, Nat.div_one, List.getD_cons_zero]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h d (by simp))]
  | d :: L, h, i + 1 => by
    simp only [Nat.ofDigits_cons, List.getD_cons_succ]
    rw [pow_succ', ← Nat.div_div_eq_div_mul,
      show (d + B * Nat.ofDigits B L) / B = Nat.ofDigits B L by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (h d (by simp)), zero_add]]
    exact ofDigits_digit B hB L (fun x hx => h x (by simp [hx])) i

def codeList {k : ℕ} (M : TM k) : List ℕ :=
  List.ofFn fun i : Fin (2 * k) => encT (M ⟨i.val / 2, by omega⟩ (i.val % 2 == 1))

def codeOfTM {k : ℕ} (M : TM k) : ℕ := Nat.ofDigits (Bk k) (codeList M)

theorem codeOfTM_lt {k : ℕ} (M : TM k) : codeOfTM M < Bk k ^ (2 * k) := by
  have := Nat.ofDigits_lt_base_pow_length (b := Bk k) (l := codeList M) (by simp [Bk]; omega)
    (by intro x hx; simp only [codeList, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; exact encT_lt _)
  unfold codeOfTM; simpa [codeList] using this

theorem tmOfCode_codeOfTM {k : ℕ} (M : TM k) : tmOfCode k (codeOfTM M) = M := by
  funext q s
  simp only [tmOfCode, digit, codeOfTM]
  rw [ofDigits_digit (Bk k) (by simp [Bk]; omega) _
    (by intro x hx; simp only [codeList, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; exact encT_lt _)]
  have hq := q.isLt
  have hi : 2 * q.val + s.toNat < 2 * k := by cases s <;> simp <;> omega
  simp only [codeList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hi,
    Option.getD_some]
  rw [← decT_encT (M q s)]
  congr 3
  · apply Fin.ext; simp; cases s <;> simp <;> omega
  · cases s <;> simp <;> omega

/-! ## Fully numeric simulation -/

abbrev NZ := ℕ × List Bool × Bool × List Bool

def nstep (k m : ℕ) (c : NZ) : NZ :=
  if c.1 = 0 then c else
  let d := digit k m (2 * (c.1 - 1) + c.2.2.1.toNat)
  if d / 2 % 2 == 1 then (d / 4, (d % 2 == 1) :: c.2.1, c.2.2.2.headD false, c.2.2.2.tail)
  else (d / 4, c.2.1.tail, c.2.1.headD false, (d % 2 == 1) :: c.2.2.2)

def encZ {k : ℕ} (z : ZCfg k) : NZ := ((z.state.map (·.val + 1)).getD 0, z.l, z.a, z.r)

def nzInit (k : ℕ) : NZ := (if 0 < k then 1 else 0, [], false, [])

theorem encZ_init (k : ℕ) : encZ (ZCfg.init k) = nzInit k := by
  by_cases h : 0 < k <;> simp [encZ, ZCfg.init, Cfg.init, nzInit, h]

theorem encZ_step (k m : ℕ) (z : ZCfg k) : encZ (zstep (tmOfCode k m) z) = nstep k m (encZ z) := by
  rcases z with ⟨_ | q, l, a, r⟩
  · simp [encZ, zstep, nstep]
  · simp only [encZ, zstep, nstep, Option.map_some, Option.getD_some, Nat.add_one_ne_zero,
      ite_false, Nat.add_sub_cancel, tmOfCode, decT]
    have hd := digit_lt k m (2 * q.val + a.toNat)
    set d := digit k m (2 * q.val + a.toNat)
    have hnext : ((if h : 0 < d / 4 ∧ d / 4 - 1 < k then some (⟨d / 4 - 1, h.2⟩ : Fin k)
        else none).map (·.val + 1)).getD 0 = d / 4 := by
      split_ifs with h
      · simp; omega
      · simp only [Option.map_none, Option.getD_none]; simp [Bk] at hd; omega
    have hd' : d / 4 ≤ k := by have := hd; simp only [Bk] at this; omega
    split_ifs <;> simp <;> omega

theorem haltsBy_code (k m t : ℕ) :
    (tmOfCode k m).HaltsBy t ↔ ((nstep k m)^[t] (nzInit k)).1 = 0 := by
  rw [haltsBy_iff_z]
  have : encZ ((zstep (tmOfCode k m))^[t] (ZCfg.init k)) = (nstep k m)^[t] (nzInit k) := by
    rw [← encZ_init]
    exact (iterate_comm _ _ encZ (fun _ => True) (fun c _ => (encZ_step k m c).symm) t _
      (fun _ _ => trivial)).symm
  rw [← this]
  cases h : ((zstep (tmOfCode k m))^[t] (ZCfg.init k)).state <;> simp [encZ, h]

def haltC (k m t : ℕ) : Bool := ((nstep k m)^[t] (nzInit k)).1 == 0

def firstC (k m s : ℕ) : Bool := haltC k m s && (s == 0 || !haltC k m (s - 1))

theorem firstHalt_code (k m s : ℕ) : FirstHalt (tmOfCode k m) s ↔ firstC k m s = true := by
  simp only [FirstHalt, firstC, haltC, haltsBy_code, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]

theorem exists_firstHalt (k s : ℕ) :
    (∃ M : TM k, FirstHalt M s) ↔ ((List.range (Bk k ^ (2 * k))).any fun m => firstC k m s) = true := by
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨codeOfTM M, codeOfTM_lt M, ?_⟩
    rw [← firstHalt_code, tmOfCode_codeOfTM]; exact hM
  · rintro ⟨m, -, hm⟩
    exact ⟨tmOfCode k m, (firstHalt_code k m s).mpr hm⟩

/-! ## The approximation as a fold -/

def obsP (k s : ℕ) : Bool := (List.range (Bk k ^ (2 * k))).any fun m => firstC k m s

def approxN (t k : ℕ) : Option ℕ :=
  (List.range (t + 1)).foldl (fun acc s => if obsP k s then some s else acc) none

theorem mem_obs (k t s : ℕ) : s ∈ obs k t ↔ s ≤ t ∧ obsP k s = true := by
  simp only [obs, Finset.mem_filter, Finset.mem_range, obsP, ← exists_firstHalt]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

theorem approxC_zero (k : ℕ) : approxC 0 k = if obsP k 0 then some 0 else none := by
  unfold approxC
  by_cases h : obsP k 0 = true
  · have hn : (obs k 0).Nonempty := ⟨0, (mem_obs k 0 0).mpr ⟨le_rfl, h⟩⟩
    rw [dite_eq_left hn, ite_eq_left h]
    congr 1
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun s hs => ((mem_obs k 0 s).mp hs).1
    · exact Nat.zero_le _
  · have hn : ¬ (obs k 0).Nonempty := by
      rintro ⟨s, hs⟩
      obtain ⟨h1, h2⟩ := (mem_obs k 0 s).mp hs
      obtain rfl : s = 0 := by omega
      exact h h2
    rw [dite_eq_right hn]; simp [h]

theorem approxC_succ (k t : ℕ) :
    approxC (t + 1) k = if obsP k (t + 1) then some (t + 1) else approxC t k := by
  unfold approxC
  by_cases h : obsP k (t + 1) = true
  · have hn : (obs k (t + 1)).Nonempty := ⟨t + 1, (mem_obs k _ _).mpr ⟨le_rfl, h⟩⟩
    rw [dite_eq_left hn, ite_eq_left h]
    congr 1
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun s hs => ((mem_obs k _ s).mp hs).1
    · exact Finset.le_max' _ _ ((mem_obs k _ _).mpr ⟨le_rfl, h⟩)
  · have he : obs k (t + 1) = obs k t := by
      ext s; rw [mem_obs, mem_obs]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rcases Nat.lt_or_ge s (t + 1) with hs | hs
        · omega
        · obtain rfl : s = t + 1 := by omega
          exact absurd h2 h
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    simp only [h, ite_false, Bool.false_eq_true, he]

theorem approxN_eq (t k : ℕ) : approxN t k = approxC t k := by
  induction t with
  | zero => simp [approxN, approxC_zero]
  | succ t ih =>
    rw [approxC_succ, ← ih]
    simp only [approxN]
    rw [List.range_succ, List.foldl_append]
    simp

end BBB
