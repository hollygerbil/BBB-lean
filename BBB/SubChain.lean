import BBB.SubRound

/-!
# Growth of the ideal countdown

Based on the original design by Claude (Anthropic) under Alon Yuval's direction.
Adapted for the 47-state construction by Codex (OpenAI).

Each guest appends logical zeros to the counter. The next guest therefore
sees a longer block of padding ones at the end of its cyclic program.
The uniform padding guarantee in `dom_many` lets us bound the growth
without predicting any of these intermediate lengths.
-/

namespace BBB
namespace Sub

open V2

def Φ (s : St) : ℕ := s.C + s.P.length

inductive IPath : St → St → Prop
  | refl (s : St) : IPath s s
  | step {s s' s'' : St} {c : ℕ} : istep s = .next s' c → IPath s' s'' → IPath s s''

theorem IPath.trans {a b c : St} (h1 : IPath a b) (h2 : IPath b c) : IPath a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

def QS (s : St) : Prop := s.P = List.replicate s.P.length true

def Final (s : St) : Prop := IPath s0 s ∧ QS s ∧ s.flag = true ∧ s.C = 0

theorem full_val (n : ℕ) : ofBits (List.replicate n true) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ofBits_cons, pow_succ]
    simp only [↓reduceIte]
    omega

theorem QS.val {s : St} (hs : QS s) : ofBits s.P + 1 = 2 ^ s.P.length := by
  have := full_val s.P.length
  exact (congrArg (fun p => ofBits p + 1) hs).trans this

/-! ## The countdown of one query -/

noncomputable def usage (P : List Bool) : ℕ :=
  match hr (guest P) with
  | some r => r + 2
  | none => 1

noncomputable def nextP (P : List Bool) : List Bool := P ++ List.replicate (usage P) false

@[simp] theorem nextP_val (P : List Bool) : ofBits (nextP P) = ofBits P := ofBits_zero_extend _ _

@[simp] theorem nextP_length (P : List Bool) : (nextP P).length = P.length + usage P := by
  simp [nextP]

noncomputable def G (P : List Bool) : ℕ :=
  match _h : dec P with
  | none => 0
  | some (P', _) => usage P' + G (nextP P')
termination_by ofBits P
decreasing_by rw [nextP_val]; have := (dec_val _h).1; omega

theorem G_some {P P' w : List Bool} (h : dec P = some (P', w)) :
    G P = usage P' + G (nextP P') := by
  rw [G]; split <;> simp_all

theorem G_none {P : List Bool} (h : dec P = none) : G P = 0 := by
  rw [G]; split <;> simp_all

theorem ideal_dec {s : St} {P' w} (hd : dec s.P = some (P', w)) :
    ∃ c, istep s = .next ⟨s.flag, s.C, nextP P'⟩ c := by
  cases hh : hr (guest P') with
  | none => exact ⟨0, by simp [istep, hd, hh, nextP, usage, rollback]⟩
  | some r => exact ⟨s.need + r, by simp [istep, hd, hh, nextP, usage, commit]⟩

theorem countdown : ∀ n (s : St), ofBits s.P = n →
    ∃ s', IPath s s' ∧ dec s'.P = none ∧ s'.flag = s.flag ∧ s'.C = s.C ∧
      s'.P.length = s.P.length + G s.P
  | 0, s, h => ⟨s, .refl s, dec_none_iff.mpr h, rfl, rfl,
      by simp [G_none (dec_none_iff.mpr h)]⟩
  | n + 1, s, h => by
    obtain ⟨P', w, hd⟩ := dec_some_of (show ofBits s.P ≠ 0 by omega)
    obtain ⟨hv, hl⟩ := dec_val hd
    obtain ⟨c, hc⟩ := ideal_dec hd
    obtain ⟨s', h1, h2, h3, h4, h5⟩ :=
      countdown n ⟨s.flag, s.C, nextP P'⟩ (by simp; omega)
    refine ⟨s', .step hc h1, h2, h3, h4, ?_⟩
    rw [h5, G_some hd]
    simp [hl, Nat.add_assoc]

theorem G_ge : ∀ n (P : List Bool), ofBits P = n → n ≤ G P
  | 0, _, _ => Nat.zero_le _
  | n + 1, P, h => by
    obtain ⟨P', w, hd⟩ := dec_some_of (show ofBits P ≠ 0 by omega)
    have := (dec_val hd).1
    have := G_ge n (nextP P') (by rw [nextP_val]; omega)
    rw [G_some hd]
    unfold usage
    split <;> omega

theorem G_grow {s : St} (hq : QS s) : 2 ^ s.P.length ≤ G s.P + 1 := by
  have := hq.val
  have := G_ge _ s.P rfl
  omega

theorem query {s : St} (_hq : QS s) (hC : s.C ≠ 0) :
    ∃ s', IPath s s' ∧ QS s' ∧ s'.flag = s.flag ∧
      s'.C + 1 = s.C ∧ s'.P.length = s.P.length + 1 + G s.P := by
  obtain ⟨t, hp, hd, hf, hc, hw⟩ := countdown _ s rfl
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hC
  let u : St := ⟨t.flag, k, merged t⟩
  have h : istep t = .next u 0 := by simp [istep, hd, qend, qcost, hc, hk, u]
  refine ⟨u, hp.trans (.step h (.refl _)), ?_, hf, hk.symm, ?_⟩
  · simp [QS, u, merged]
  · simp [u, merged, hw]; omega

theorem query_rn {s : St} (_hq : QS s) (hC : s.C = 0) (hf : s.flag = false) :
    ∃ s', IPath s s' ∧ QS s' ∧ s'.flag = true ∧ s'.P = [true, true] ∧
      s'.C = s.P.length + G s.P - 1 := by
  obtain ⟨t, hp, hd, ht, hc, hw⟩ := countdown _ s rfl
  let u : St := ⟨true, t.P.length - 1, [true, true]⟩
  have h : istep t = .next u 2 := by simp [istep, hd, qend, qcost, hc, hC, ht, hf, u]
  exact ⟨u, hp.trans (.step h (.refl _)), rfl, rfl, rfl, by simp [u, hw]⟩

/-! ## A prescribed program occurs with some amount of padding -/

theorem G_contains (q : List Bool) (b : ℕ)
    (hp : ∀ t, b ≤ usage (q ++ List.replicate t false)) :
    ∀ n P, ofBits P = n → ofBits q < n → q.length ≤ P.length → b ≤ G P
  | 0, _, _, h, _ => by omega
  | n + 1, P, h, hv, hl => by
    obtain ⟨P', w, hd⟩ := dec_some_of (show ofBits P ≠ 0 by omega)
    obtain ⟨h1, h2⟩ := dec_val hd
    rw [G_some hd]
    by_cases he : ofBits P' = ofBits q
    · have hq : P' = q ++ List.replicate (P'.length - q.length) false :=
        ofBits_inj (by simp; omega) (by rw [ofBits_zero_extend, he])
      apply le_trans _ (Nat.le_add_right _ _)
      rw [hq]
      exact hp _
    · have := G_contains q b hp n (nextP P') (by rw [nextP_val]; omega) (by omega)
        (by rw [nextP_length]; omega)
      omega

theorem guest_code (v : List Bool) (t : ℕ) :
    guest ((v.map Bool.not).reverse ++ [true] ++ List.replicate t false) =
      v ++ List.replicate t true ++ [false] := by
  have h : (v.map Bool.not).map Bool.not = v := by
    induction v with
    | nil => rfl
    | cons b v ih => simp only [List.map_cons, Bool.not_not, ih]
  have hp : ofBits ((v.map Bool.not).reverse ++ [true] ++ List.replicate t false) ≠ 0 := by
    rw [ofBits_zero_extend, ofBits_append_single]
    simp only [↓reduceIte]
    have := Nat.one_le_two_pow (n := (v.map Bool.not).reverse.length)
    omega
  rw [guest, ite_eq_right hp, List.reverse_append, List.reverse_replicate, List.reverse_append,
      List.reverse_reverse, List.reverse_singleton, List.map_append, List.map_append,
      List.map_replicate, h]
  exact guestWord_split _ _

theorem G_BB {s : St} (hs : QS s) {m : ℕ} (hm : Lb69 m < s.P.length) :
    2 * BB m + 2 ≤ G s.P := by
  classical
  have hmem : BB m ∈ rtsTM m := Finset.max'_mem _ (rtsTM_nonempty m)
  obtain ⟨M, hM, hrt⟩ := Finset.mem_image.mp hmem
  obtain ⟨w, _, _, hl, hh⟩ := dom_many M (Finset.mem_filter.mp hM).2
  let q := (w.map Bool.not).reverse ++ [true]
  have hq : q.length < s.P.length := by simp [q]; omega
  have hv : ofBits q < ofBits s.P := by
    have := ofBits_lt q
    have := hs.val
    have ht : 2 ^ (q.length + 1) ≤ 2 ^ s.P.length := Nat.pow_le_pow_right (by decide) hq
    rw [pow_succ] at ht
    omega
  refine G_contains q _ ?_ _ _ rfl hv hq.le
  intro t
  obtain ⟨r, hr, hh'⟩ := hh t
  unfold q usage
  unfold Parity.ones at hh'
  rw [guest_code, hr_eq hh']
  change 2 * BB m + 2 ≤ r + 2; rw [← hrt]; omega

/-! ## Programs that always time out -/

/-- In the cycle for counter value `37 * 2 ^ k`, the queue is `01` as
the guest reads the padding. The following deletion restores the seed. -/
private theorem idle_run {p : List Bool} {a : ℕ} : ∀ t pc,
    p.drop pc = Parity.ones t ++ [false] →
      bRun p t ⟨pc, [false, true], a⟩ = some ⟨pc + t, [false, true], a⟩
  | 0, _, _ => rfl
  | t + 1, pc, hd => by
    rw [show Parity.ones (t + 1) = true :: Parity.ones t from List.replicate_succ,
        List.cons_append] at hd
    obtain ⟨h1, h2, -⟩ := drop_cons hd
    have hx : nx p (pc + 1) = pc + 1 := Parity.nx_add (by rw [h2]; simp)
    rw [bRun]
    simp only [bstep, h1, hx, Bool.false_eq_true, ite_false, Option.bind_some]
    rw [idle_run t _ h2, Nat.add_right_comm, Nat.add_assoc]

private def loopWord (t : ℕ) : List Bool :=
  [true, true, false, true, false] ++ Parity.ones t ++ [false]

private theorem loop_cycle (t a : ℕ) :
    bRun (loopWord t) (5 + t + 1) ⟨0, [true], a⟩ = some ⟨0, [true], a + 3⟩ := by
  let p := loopWord t
  have run5 : bRun p 5 ⟨0, [true], a⟩ = some ⟨5, [false, true], a + 3⟩ := by
    have nx1 : nx p 1 = 1 := Parity.nx_add (by simp [p, loopWord])
    have nx2 : nx p 2 = 2 := Parity.nx_add (by simp [p, loopWord])
    have nx3 : nx p 3 = 3 := Parity.nx_add (by simp [p, loopWord])
    have nx4 : nx p 4 = 4 := Parity.nx_add (by simp [p, loopWord])
    have nx5 : nx p 5 = 5 := Parity.nx_add (by simp [p, loopWord])
    have h0 : p.getD 0 false = true := rfl
    have h1 : p.getD 1 false = true := rfl
    have h2 : p.getD 2 false = false := rfl
    have h3 : p.getD 3 false = true := rfl
    have h4 : p.getD 4 false = false := rfl
    simp only [bRun, bstep, Option.bind_some, List.map_nil, List.map_cons, List.nil_append,
      List.cons_append, ite_true, Nat.reduceAdd, show (!!decBit [].length) = true by rfl,
      nx1, nx2, nx3, nx4, nx5, h0, h1, h2, h3, h4]
    rfl
  have hd : p.drop 5 = Parity.ones t ++ [false] := rfl
  have hlast : p.drop (5 + t) = [false] := by
    rw [← List.drop_drop, hd]
    simp [Parity.ones]
  have hget := (drop_cons hlast).1
  have hx : nx p (5 + t + 1) = 0 := by simp [nx, p, loopWord, Parity.ones]; omega
  rw [bRun_add, bRun_add, run5, Option.bind_some, idle_run t _ hd, Option.bind_some, bRun_one]
  change bstep p ⟨5 + t, [false, true], a + 3⟩ = _
  simp only [bstep, hget, hx]

private theorem loop_never (t : ℕ) : hr (loopWord t) = none := by
  by_contra h
  obtain ⟨r, hr'⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨n, s, hn, hb, -⟩ := hr_some hr'
  have many : ∀ k, bN (loopWord t) (k * (5 + t + 1)) = some ⟨0, [true], k * 3⟩ := by
    intro k
    induction k with
    | zero => simp [bN, bRun, bs0]
    | succ k ih =>
      rw [Nat.succ_mul, bN, bRun_add, ← bN, ih, Option.bind_some, loop_cycle, Nat.succ_mul]
  have hnone := bN_none hn hb ((n + 1) * (5 + t))
  rw [Nat.add_comm (n + 1), ← Nat.mul_succ, many] at hnone
  contradiction

private theorem zero_prefix (P : List Bool) (k : ℕ) :
    ofBits (List.replicate k false ++ P) = ofBits P * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, ofBits_cons, Bool.false_eq_true,
      ite_false, Nat.zero_add, ih, pow_succ]
    ring

/-- These counter values all yield the same non-halting program, up to
extra ones read while the queue has a zero in front. -/
theorem never37 (P : List Bool) (k : ℕ) (h : ofBits P = 37 * 2 ^ k) : hr (guest P) = none := by
  have hl : 6 + k ≤ P.length := by
    by_contra h'
    have h1 := ofBits_lt P
    have h2 : 2 ^ P.length ≤ 2 ^ (5 + k) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at h2
    omega
  let t := P.length - (6 + k)
  let v := [true, true, false, true, false] ++ List.replicate k true
  have he : P = (v.map Bool.not).reverse ++ [true] ++ List.replicate t false := by
    apply ofBits_inj
    · simp [v, t]; omega
    · rw [ofBits_zero_extend, h]
      simp only [v, List.map_append, List.map_replicate, List.reverse_append,
        List.reverse_replicate, List.append_assoc, Bool.not_true, zero_prefix]
      rfl
  rw [he, guest_code]
  have h1 : v ++ List.replicate t true ++ [false] = loopWord (k + t) := by
    simp only [v, loopWord, Parity.ones, List.replicate_add, List.append_assoc]
  rw [h1, loop_never]

private def w5 : List Bool := [true, true, true, true, false]
private def blk : List Bool := [false, false, false, false, true, true, true, true]
private def blocks (k : ℕ) : List Bool := (List.replicate k blk).flatten

private theorem slide5 (b d : Bool) (Q : List Bool) (a : ℕ) :
    bRun w5 5 ⟨0, b :: d :: Q, a⟩ =
      some ⟨0, d :: (Q ++ if b then List.replicate 4 (!decBit Q.length) else []),
        a + if b then 4 else 0⟩ := by
  have h := Parity.scans w5 4 0 [false] (d :: Q) b a (by decide) (by decide) rfl
  rw [show (5 : ℕ) = 4 + 1 from rfl, bRun_add, h, Option.bind_some, bRun_one]
  simp only [List.length_cons, Parity.decBit_succ, List.cons_append]
  rfl

private theorem expand5 (Q : List Bool) (h : Q.length % 2 = 0) (a : ℕ) :
    bRun w5 40 ⟨0, blk ++ blk ++ Q, a⟩ =
      some ⟨0, blk ++ Q ++ blk ++ blk, a + 16⟩ := by
  have hx : decBit Q.length = true := by simp [decBit, h]
  rw [show (40 : ℕ) = 5 + 5 + 5 + 5 + 5 + 5 + 5 + 5 by rfl]
  simp only [bRun_add, blk, List.cons_append, List.nil_append, slide5, Option.bind_some,
    Bool.false_eq_true, ite_false, List.append_nil, Nat.add_zero, ite_true, List.length_append,
    List.length_replicate, List.length_cons, Parity.decBit_succ, hx, Bool.not_not]
  simp only [List.append_assoc]
  rfl

/-- Four active commands and a deletion expand the queue indefinitely.
After five full cycles it consists of two blocks of four zeros and four
ones. Each further eight cycles adds one block. -/
theorem timeout5 : hr (guest [true, false, false, false, false]) = none := by
  change hr w5 = none
  by_contra h
  obtain ⟨r, hr'⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨n, s, hn, hb, -⟩ := hr_some hr'
  have many : ∀ k, bN w5 (25 + k * 40) = some ⟨0, blk ++ blk ++ blocks k, 20 + k * 16⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h : (blocks k).length % 2 = 0 := by
        simp [blocks, List.length_flatten, blk]
        omega
      have hh : blocks (k + 1) = blk ++ blocks k := by simp [blocks, List.replicate_succ]
      have ha : blocks k ++ blk = blk ++ blocks k := by
        rw [← hh]
        simp [blocks, List.replicate_add]
      rw [Nat.succ_mul, ← Nat.add_assoc, bN, bRun_add, ← bN, ih, Option.bind_some, expand5 _ h]
      rw [List.append_assoc blk (blocks k), ha, List.append_assoc blk, List.append_assoc blk, ha,
        hh, Nat.succ_mul, Nat.add_assoc, List.append_assoc]
  have hnone := bN_none hn hb (24 + n * 39)
  rw [show n + 1 + (24 + n * 39) = 25 + n * 40 by omega, many] at hnone
  contradiction

/-- `n`-bit binary representation, LSB first. -/
def bitsN : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, v => (v % 2 == 1) :: bitsN n (v / 2)

theorem bitsN_length : ∀ n v, (bitsN n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [bitsN, bitsN_length n]

theorem bitsN_val : ∀ n v, v < 2 ^ n → ofBits (bitsN n v) = v
  | 0, v, h => by simp at h; simp [bitsN, h]
  | n + 1, v, h => by
    simp only [bitsN, ofBits_cons]
    rw [bitsN_val n (v / 2) (by rw [pow_succ] at h; omega)]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h] <;> omega

/-! ## Costs along ideal paths -/

inductive ICost : St → St → ℕ → Prop
  | refl (s : St) : ICost s s 0
  | next {s u t : St} {c k : ℕ} :
      istep s = .next u c → ICost u t k → ICost s t (c + k)

theorem IPath.cost {s u : St} (h : IPath s u) : ∃ k, ICost s u k := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | step a _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨_, .next a hk⟩

theorem ICost.trans {s u t : St} {a b : ℕ} (h : ICost s u a) (h' : ICost u t b) :
    ICost s t (a + b) := by
  induction h with
  | refl => simpa using h'
  | next x _ ih => rw [Nat.add_assoc]; exact .next x (ih h')

theorem ICost.mono {s u : St} {k : ℕ} (h : ICost s u k) : μ u ≤ μ s := by
  induction h with
  | refl => exact le_rfl
  | next x _ ih => exact ih.trans (μ_istep x).le

theorem ICost.unique {s u : St} {k l : ℕ} (h : ICost s u k) (h' : ICost s u l) :
    k = l := by
  induction h generalizing l with
  | refl =>
    cases h' with
    | refl => rfl
    | next a b => exact False.elim (not_lt.mpr b.mono (μ_istep a))
  | next a b ih =>
    cases h' with
    | refl => exact False.elim (not_lt.mpr b.mono (μ_istep a))
    | next a' b' =>
      rw [a] at a'
      obtain ⟨rfl, rfl⟩ := IR.next.inj a'
      rw [ih b']

theorem ICost.follow {s u : St} {k f : ℕ} {b : Bool} (h : ICost s u k)
    (hf : k + 2 ≤ f) (he : FEnd (f - k) u b) : FEnd f s b := by
  induction h generalizing f with
  | refl => simpa using he
  | @next s u t c k a _ ih =>
    refine .next (Sub.follow a (by omega) (by unfold St.need; omega)) (ih (by omega) ?_)
    rwa [Nat.sub_sub]

/-- The predecessors whose two highest significant bits are ones begin
with a delete, irrespective of the number of extra bits. -/
theorem immediate {m : ℕ} {P : List Bool} (hl : m + 2 ≤ P.length)
    (hlo : 3 * 2 ^ m ≤ ofBits P) (hhi : ofBits P < 4 * 2 ^ m) :
    hr (guest P) = some 0 := by
  let low := bitsN m (ofBits P - 3 * 2 ^ m)
  let t := P.length - (m + 2)
  have hv : ofBits low = ofBits P - 3 * 2 ^ m := bitsN_val _ _ (by omega)
  have hn : low.length = m := bitsN_length _ _
  have he : P = (low ++ [true] ++ [true]) ++ List.replicate t false := by
    apply ofBits_inj
    · simp [hn, t]; omega
    · rw [ofBits_zero_extend, ofBits_append_single, ofBits_append_single]
      simp only [List.length_append, List.length_cons, List.length_nil, hn, hv, pow_succ,
        ↓reduceIte]
      omega
  have hp : ofBits P ≠ 0 := by have := Nat.one_le_two_pow (n := m); omega
  rw [guest, ite_eq_right hp, he, List.reverse_append, List.reverse_replicate, List.reverse_append,
    List.reverse_append, List.map_append, List.map_replicate]
  let v := low.reverse.map Bool.not
  change hr (guestWord (List.replicate t true ++ false :: false :: v)) = _
  rw [guestWord_split]
  exact hr_eq (halts_del _)

theorem beep_initial (m : ℕ) : ∀ f (s : St), m + 2 ≤ s.P.length →
    ofBits s.P ≤ 4 * 2 ^ m → f + 2 * (3 * 2 ^ m) ≤ 2 * ofBits s.P → FEnd f s true
  | 0, s, _, _, _ => .beep (by simp [fstep])
  | 1, s, _, _, h => by
    obtain ⟨P', w, hd⟩ := dec_some_of (show ofBits s.P ≠ 0 by omega)
    exact .beep (by simp [fstep, hd, St.need])
  | f + 2, s, hl, hhi, h => by
    obtain ⟨P', w, hd⟩ := dec_some_of (show ofBits s.P ≠ 0 by omega)
    obtain ⟨hv, hn⟩ := dec_val hd
    have hh := immediate (m := m) (P := P') (by omega) (by omega) (by omega)
    have h2 : s.P ≠ [true, true] := by
      intro he
      rw [he, show ofBits [true, true] = 3 from rfl] at h
      have := Nat.one_le_two_pow (n := m)
      omega
    have hs : fstep (f + 2) s = .next (commit s P' 0) f := by
      simp [fstep, St.need, hd, hh, h2]
    refine .next hs (beep_initial m f _ ?_ ?_ ?_)
    · simp [commit, hn]; omega
    · rw [commit_val]; omega
    · rw [commit_val]; omega

theorem Final.interval {z : St} (hz : Final z) (hw : 2 ≤ z.P.length) :
    ∃ t, ICost s0 z t ∧ ∀ f, t + 2 ≤ f → f + 2 ≤ t + 2 * 2 ^ (z.P.length - 2) →
      FEnd f s0 true := by
  obtain ⟨t, ht⟩ := hz.1.cost
  refine ⟨t, ht, ?_⟩
  intro f hf h
  apply ht.follow hf
  have he := hz.2.1.val
  have hp : 2 ^ z.P.length = 4 * 2 ^ (z.P.length - 2) := by
    conv_lhs => rw [show z.P.length = 2 + (z.P.length - 2) by omega, pow_add]
    rfl
  exact beep_initial (z.P.length - 2) _ _ (by omega) (by omega) (by omega)

end Sub
end BBB
