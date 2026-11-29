import BBB.Run

/-!
# Example: BBB eventually exceeds `BB` iterated `BB(N)` times

`G m := BB^[BB m] m`. On input `n` the oracle machine `itS` just *asks* for
`G j` for every `j = 2n, 2n-1, …, 0` (query `BB j`, then apply `BB` that many times)
and halts. It never writes the answers out: `BBB_ge_POM` bounds every oracle answer
of the true run, because the simulating beeper only obtains an answer `a` after it has
seen a machine halt at time `a`. Hence `BBB (n + c) > G j` for all `j ≤ 2n`; taking
`N = n + c` with `n ≥ c` gives

  **`BBB N > BB^[BB N] N` for every `N ≥ 2c`.**

Configuration `(m, it, x)`:
* `it = 0`: start of block `m` — query `BB x` (with `x = m`), continue with `it = a + 1`;
* `it ≥ 2`: `it - 1` iterations left — query `BB x`, continue with `(it - 1, a)`;
* `it = 1`: block `m` done (`x = G m`) — halt if `m = 0`, else go to block `m - 1`.
-/

namespace BBB

open Primrec

/-- `G m = BB` iterated `BB m` times, starting at `m`. -/
noncomputable def G (m : ℕ) : ℕ := BB^[BB m] m

theorem one_le_BB' {k : ℕ} (hk : 0 < k) : 1 ≤ BB k := by
  have hH := haltM_halts k
  have h0 : ¬ (haltM k).HaltsBy 0 := by simp [TM.HaltsBy, TM.cfgAt, Cfg.init, hk]
  have : 0 < (haltM k).rt := by
    refine Nat.pos_of_ne_zero fun h => h0 ?_
    have := rt_haltsBy hH; rwa [h] at this
  exact this.trans_le (rt_le_BB _ hH)

/-! ## Configurations: `(m, it, x)` -/

def mk (m it x : ℕ) : ℕ := Nat.pair m (Nat.pair it x)

def gM (c : ℕ) : ℕ := c.unpair.1
def gIt (c : ℕ) : ℕ := c.unpair.2.unpair.1
def gX (c : ℕ) : ℕ := c.unpair.2.unpair.2

@[simp] theorem gM_mk (m it x : ℕ) : gM (mk m it x) = m := by simp [gM, mk]
@[simp] theorem gIt_mk (m it x : ℕ) : gIt (mk m it x) = it := by simp [gIt, mk]
@[simp] theorem gX_mk (m it x : ℕ) : gX (mk m it x) = x := by simp [gX, mk]

/-! ## The machine -/

/-- 0 halt, 1 ordinary step, 2 query. -/
def itKind (c : ℕ) : ℕ := cond (gIt c == 1) (cond (gM c == 0) 0 1) 2

def itNxt (c : ℕ) : ℕ := mk (gM c - 1) 0 (gM c - 1)

def itQk (c : ℕ) : ℕ := gX c

def itCont (c a : ℕ) : ℕ := cond (gIt c == 0) (mk (gM c) (a + 1) (gX c)) (mk (gM c) (gIt c - 1) a)

section prim
theorem mk_primrec {α : Type} [Primcodable α] {a b c : α → ℕ} (ha : Primrec a)
    (hb : Primrec b) (hc : Primrec c) : Primrec fun z => mk (a z) (b z) (c z) :=
  Primrec₂.natPair.comp ha (Primrec₂.natPair.comp hb hc)

theorem gM_p : Primrec gM := fst.comp Primrec.unpair
theorem gIt_p : Primrec gIt := fst.comp (Primrec.unpair.comp (snd.comp Primrec.unpair))
theorem gX_p : Primrec gX := snd.comp (Primrec.unpair.comp (snd.comp Primrec.unpair))

theorem eqc {f : ℕ → ℕ} (hf : Primrec f) (k : ℕ) : Primrec fun c => (f c == k) :=
  Primrec.beq.comp hf (Primrec.const k)

theorem itKind_p : Primrec itKind :=
  Primrec.cond (eqc gIt_p 1) (Primrec.cond (eqc gM_p 0) (Primrec.const 0) (Primrec.const 1))
    (Primrec.const 2)

theorem itNxt_p : Primrec itNxt :=
  have h := Primrec.nat_sub.comp gM_p (Primrec.const 1)
  mk_primrec h (Primrec.const 0) h

theorem itQk_p : Primrec itQk := gX_p

theorem itCont_p : Primrec₂ itCont := by
  have hM : Primrec fun p : ℕ × ℕ => gM p.1 := gM_p.comp fst
  have hIt : Primrec fun p : ℕ × ℕ => gIt p.1 := gIt_p.comp fst
  have hX : Primrec fun p : ℕ × ℕ => gX p.1 := gX_p.comp fst
  exact Primrec.cond (eqc hIt 0) (mk_primrec hM (Primrec.succ.comp snd) hX)
    (mk_primrec hM (Primrec.nat_sub.comp hIt (Primrec.const 1)) snd)
end prim

def itS : POM := ⟨itKind, itNxt, itQk, itCont, itKind_p, itNxt_p, itQk_p, itCont_p⟩

def itInp (n : ℕ) : ℕ := mk (2 * n) 0 (2 * n)

theorem itInp_p : Primrec itInp :=
  have h := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  mk_primrec h (Primrec.const 0) h

/-! ## Semantics -/

noncomputable abbrev gBB : ℕ → Option ℕ := fun k => some (BB k)

/-- `run` with fuel `F` from `c` halts after `s` steps with answer list `L`. -/
def RunsTo (S : POM) (g : ℕ → Option ℕ) (F c s : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  run S.toOM g F c = some (s, L)

theorem runsTo_halt {S : POM} {g c} (h : S.kind c = 0) : RunsTo S g 0 c 0 [] := by
  simp [RunsTo, run, POM.toOM, h]

theorem runsTo_next {S : POM} {g F c s L} (h : S.kind c = 1) (hr : RunsTo S g F (S.nxt c) s L) :
    RunsTo S g (F + 1) c (s + 1) L := by
  have hs : S.toOM.step c = .next (S.nxt c) := by simp [POM.toOM, h]
  unfold RunsTo at *
  simp only [run, hs, hr, Option.map_some]

theorem runsTo_query {S : POM} {g F c s L a} (h0 : S.kind c ≠ 0) (h1 : S.kind c ≠ 1)
    (ha : g (S.qk c) = some a) (hr : RunsTo S g F (S.cont c a) s L) :
    RunsTo S g (F + 1) c (s + 1) ((S.qk c, a) :: L) := by
  have hs : S.toOM.step c = .query (S.qk c) (S.cont c) := by simp [POM.toOM, h0, h1]
  unfold RunsTo at *
  simp only [run, hs, ha, hr, Option.map_some]

/-- `i` further iterations of `BB` from `(m, i + 1, x)`. -/
theorem inner (m : ℕ) : ∀ (i x F s : ℕ) (L : List (ℕ × ℕ)),
    RunsTo itS gBB F (mk m 1 (BB^[i] x)) s L →
      ∃ L', RunsTo itS gBB (F + i) (mk m (i + 1) x) (s + i) L' ∧ (∀ p ∈ L, p ∈ L') ∧
        (0 < i → ∃ p ∈ L', p.2 = BB^[i] x)
  | 0, x, F, s, L, h => ⟨L, by simpa using h, fun _ hp => hp, by simp⟩
  | i + 1, x, F, s, L, h => by
    obtain ⟨L', h', hsub, hlast⟩ :=
      inner m i (BB x) F s L (by rwa [← Function.iterate_succ_apply])
    have hq := runsTo_query (S := itS) (g := gBB) (c := mk m (i + 1 + 1) x) (a := BB x)
      (by simp [itS, itKind]) (by simp [itS, itKind]) (by simp [itS, itQk])
      (by simpa [itS, itCont] using h')
    refine ⟨_, by simpa [Nat.add_assoc, itS, itQk] using hq,
      fun p hp => List.mem_cons_of_mem _ (hsub p hp), fun _ => ?_⟩
    rcases i with _ | i
    · exact ⟨(x, BB x), by simp, by simp⟩
    · obtain ⟨p, hp, hpv⟩ := hlast (by omega)
      exact ⟨p, List.mem_cons_of_mem _ hp,
        by rw [hpv]; exact (Function.iterate_succ_apply BB (i + 1) x).symm⟩

/-- Block `m`, given the run after it. -/
theorem block (m F0 s0 : ℕ) (L0 : List (ℕ × ℕ)) (h0 : RunsTo itS gBB F0 (mk m 1 (G m)) s0 L0)
    (hL0 : ∀ j, 0 < j → j < m → ∃ p ∈ L0, p.2 = G j) :
    ∃ F s L, RunsTo itS gBB F (mk m 0 m) s L ∧ ∀ j, 0 < j → j ≤ m → ∃ p ∈ L, p.2 = G j := by
  obtain ⟨L', h', hsub, hlast⟩ := inner m (BB m) m F0 s0 L0 h0
  have hc : itS.cont (mk m 0 m) (BB m) = mk m (BB m + 1) m := by simp [itS, itCont]
  have hq := runsTo_query (S := itS) (g := gBB) (c := mk m 0 m) (a := BB m)
    (by simp [itS, itKind]) (by simp [itS, itKind]) (by simp [itS, itQk]) (hc ▸ h')
  refine ⟨_, _, _, hq, fun j h1 h2 => ?_⟩
  rcases Nat.lt_or_ge j m with hlt | hge
  · obtain ⟨p, hp, hpv⟩ := hL0 j h1 hlt
    exact ⟨p, List.mem_cons_of_mem _ (hsub p hp), hpv⟩
  · obtain rfl : j = m := by omega
    obtain ⟨p, hp, hpv⟩ := hlast (one_le_BB' h1)
    exact ⟨p, List.mem_cons_of_mem _ hp, hpv⟩

/-- From block `m`, the run halts and has asked for every `G j`, `0 < j ≤ m`. -/
theorem outer (m : ℕ) : ∃ F s L, RunsTo itS gBB F (mk m 0 m) s L ∧
    ∀ j, 0 < j → j ≤ m → ∃ p ∈ L, p.2 = G j := by
  induction m with
  | zero => exact block 0 0 0 [] (runsTo_halt (by simp [itS, itKind])) fun j h1 h2 => by omega
  | succ m ih =>
    obtain ⟨F, s, L, h, hL⟩ := ih
    have hn : itS.nxt (mk (m + 1) 1 (G (m + 1))) = mk m 0 m := by simp [itS, itNxt]
    exact block (m + 1) (F + 1) (s + 1) L (runsTo_next (by simp [itS, itKind]) (hn ▸ h))
      fun j h1 h2 => hL j h1 (by omega)

/-- The true run of `itS` on `itInp n` asks for `G N` whenever `0 < N ≤ 2n`. -/
theorem itS_asks (n N : ℕ) (h1 : 0 < N) (h2 : N ≤ 2 * n) :
    ∃ F res, run itS.toOM gBB F (itInp n) = some res ∧ ∃ p ∈ res.2, p.2 = G N := by
  obtain ⟨F, s, L, h, hL⟩ := outer (2 * n)
  exact ⟨F, (s, L), h, hL N h1 h2⟩

/-- **Corollary.** `BBB N > BB^[BB N] N` for all sufficiently large `N`. -/
theorem BBB_gt_iterBB : ∃ N0, ∀ N ≥ N0, BB^[BB N] N < BBB N := by
  obtain ⟨c, hc⟩ := BBB_ge_POM itS itInp itInp_p
  refine ⟨2 * c + 1, fun N hN => ?_⟩
  obtain ⟨F, res, h, p, hp, hpv⟩ := itS_asks (N - c) N (by omega) (by omega)
  have := (hc (N - c) F res h).2 p hp
  rwa [show N - c + c = N by omega, hpv] at this

end BBB
