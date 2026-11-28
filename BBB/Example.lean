import BBB.Run

/-!
# Example: BBB eventually exceeds `BB` iterated `BB(N)` times

`G m := BB^[BB m] m`. The oracle machine `itS` computes, on input `n`,
`max_{j ≤ 2n} G j`, then counts down from it plus one. By `BBB_ge_POM`,
`BBB (n + c) > G j` for all `j ≤ 2n`; taking `N = n + c` with `n ≥ c` gives

  **`BBB N > BB^[BB N] N` for every `N ≥ 2c`.**
-/

namespace BBB

open Primrec

/-- `G m = BB` iterated `BB m` times, starting at `m`. -/
noncomputable def G (m : ℕ) : ℕ := BB^[BB m] m

/-! ## Configurations: `(ph, N, m, it, x, acc)` -/

def mk (ph N m it x acc : ℕ) : ℕ := Nat.pair ph (Nat.pair N (Nat.pair m (Nat.pair it (Nat.pair x acc))))

def gPh (c : ℕ) : ℕ := c.unpair.1
def gN (c : ℕ) : ℕ := c.unpair.2.unpair.1
def gM (c : ℕ) : ℕ := c.unpair.2.unpair.2.unpair.1
def gIt (c : ℕ) : ℕ := c.unpair.2.unpair.2.unpair.2.unpair.1
def gX (c : ℕ) : ℕ := c.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
def gAcc (c : ℕ) : ℕ := c.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2

@[simp] theorem gPh_mk (ph N m it x acc : ℕ) : gPh (mk ph N m it x acc) = ph := by simp [gPh, mk]
@[simp] theorem gN_mk (ph N m it x acc : ℕ) : gN (mk ph N m it x acc) = N := by simp [gN, mk]
@[simp] theorem gM_mk (ph N m it x acc : ℕ) : gM (mk ph N m it x acc) = m := by simp [gM, mk]
@[simp] theorem gIt_mk (ph N m it x acc : ℕ) : gIt (mk ph N m it x acc) = it := by simp [gIt, mk]
@[simp] theorem gX_mk (ph N m it x acc : ℕ) : gX (mk ph N m it x acc) = x := by simp [gX, mk]
@[simp] theorem gAcc_mk (ph N m it x acc : ℕ) : gAcc (mk ph N m it x acc) = acc := by simp [gAcc, mk]

/-! ## The machine -/

/-- 0 halt, 1 ordinary step, 2 query. -/
def itKind (c : ℕ) : ℕ :=
  cond (gPh c == 0) (cond (gM c - gN c == 0) 2 1)
    (cond (gPh c == 1) (cond (gIt c == 0) 1 2)
      (cond (gPh c == 2) 1 (cond (gPh c == 3) (cond (gX c == 0) 0 1) 0)))

def itNxt (c : ℕ) : ℕ :=
  cond (gPh c == 0) (mk 3 (gN c) (gM c) (gIt c) (gAcc c + 1) (gAcc c))
    (cond (gPh c == 1) (mk 2 (gN c) (gM c) (gIt c) (gX c) (gAcc c))
      (cond (gPh c == 2) (mk 0 (gN c) (gM c + 1) (gIt c) (gX c) (max (gAcc c) (gX c)))
        (mk 3 (gN c) (gM c) (gIt c) (gX c - 1) (gAcc c))))

def itQk (c : ℕ) : ℕ := cond (gPh c == 0) (gM c) (gX c)

def itCont (c a : ℕ) : ℕ :=
  cond (gPh c == 0) (mk 1 (gN c) (gM c) a (gM c) (gAcc c))
    (mk 1 (gN c) (gM c) (gIt c - 1) a (gAcc c))

section prim
theorem mk_primrec {α : Type} [Primcodable α] {a b c d e f : α → ℕ} (ha : Primrec a)
    (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) (he : Primrec e) (hf : Primrec f) :
    Primrec fun z => mk (a z) (b z) (c z) (d z) (e z) (f z) :=
  Primrec₂.natPair.comp ha (Primrec₂.natPair.comp hb (Primrec₂.natPair.comp hc
    (Primrec₂.natPair.comp hd (Primrec₂.natPair.comp he hf))))

theorem gPh_p : Primrec gPh := fst.comp Primrec.unpair
theorem gN_p : Primrec gN := fst.comp (Primrec.unpair.comp (snd.comp Primrec.unpair))
theorem gM_p : Primrec gM :=
  fst.comp (Primrec.unpair.comp (snd.comp (Primrec.unpair.comp (snd.comp Primrec.unpair))))
theorem gIt_p : Primrec gIt :=
  fst.comp (Primrec.unpair.comp (snd.comp (Primrec.unpair.comp (snd.comp
    (Primrec.unpair.comp (snd.comp Primrec.unpair))))))
theorem gX_p : Primrec gX :=
  fst.comp (Primrec.unpair.comp (snd.comp (Primrec.unpair.comp (snd.comp
    (Primrec.unpair.comp (snd.comp (Primrec.unpair.comp (snd.comp Primrec.unpair))))))))
theorem gAcc_p : Primrec gAcc :=
  snd.comp (Primrec.unpair.comp (snd.comp (Primrec.unpair.comp (snd.comp
    (Primrec.unpair.comp (snd.comp (Primrec.unpair.comp (snd.comp Primrec.unpair))))))))

theorem eqc {f : ℕ → ℕ} (hf : Primrec f) (k : ℕ) : Primrec fun c => (f c == k) :=
  Primrec.beq.comp hf (Primrec.const k)

theorem itKind_p : Primrec itKind :=
  Primrec.cond (eqc gPh_p 0) (Primrec.cond (eqc (Primrec.nat_sub.comp gM_p gN_p) 0)
      (Primrec.const 2) (Primrec.const 1))
    (Primrec.cond (eqc gPh_p 1) (Primrec.cond (eqc gIt_p 0) (Primrec.const 1) (Primrec.const 2))
      (Primrec.cond (eqc gPh_p 2) (Primrec.const 1)
        (Primrec.cond (eqc gPh_p 3) (Primrec.cond (eqc gX_p 0) (Primrec.const 0) (Primrec.const 1))
          (Primrec.const 0))))

theorem itNxt_p : Primrec itNxt :=
  Primrec.cond (eqc gPh_p 0)
    (mk_primrec (Primrec.const 3) gN_p gM_p gIt_p (Primrec.succ.comp gAcc_p) gAcc_p)
    (Primrec.cond (eqc gPh_p 1) (mk_primrec (Primrec.const 2) gN_p gM_p gIt_p gX_p gAcc_p)
      (Primrec.cond (eqc gPh_p 2)
        (mk_primrec (Primrec.const 0) gN_p (Primrec.succ.comp gM_p) gIt_p gX_p
          (Primrec.nat_max.comp gAcc_p gX_p))
        (mk_primrec (Primrec.const 3) gN_p gM_p gIt_p (Primrec.nat_sub.comp gX_p (Primrec.const 1))
          gAcc_p)))

theorem itQk_p : Primrec itQk := Primrec.cond (eqc gPh_p 0) gM_p gX_p

theorem itCont_p : Primrec₂ itCont := by
  have hph : Primrec fun p : ℕ × ℕ => gPh p.1 := gPh_p.comp fst
  have hN : Primrec fun p : ℕ × ℕ => gN p.1 := gN_p.comp fst
  have hM : Primrec fun p : ℕ × ℕ => gM p.1 := gM_p.comp fst
  have hIt : Primrec fun p : ℕ × ℕ => gIt p.1 := gIt_p.comp fst
  have hAcc : Primrec fun p : ℕ × ℕ => gAcc p.1 := gAcc_p.comp fst
  have hA : Primrec fun p : ℕ × ℕ => p.2 := snd
  exact Primrec.cond (eqc hph 0)
    (mk_primrec (Primrec.const 1) hN hM hA hM hAcc)
    (mk_primrec (Primrec.const 1) hN hM (Primrec.nat_sub.comp hIt (Primrec.const 1)) hA hAcc)
end prim

def itS : POM := ⟨itKind, itNxt, itQk, itCont, itKind_p, itNxt_p, itQk_p, itCont_p⟩

def itInp (n : ℕ) : ℕ := mk 0 (2 * n) 0 0 0 0

theorem itInp_p : Primrec itInp :=
  mk_primrec (Primrec.const 0) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
    (Primrec.const 0) (Primrec.const 0) (Primrec.const 0) (Primrec.const 0)

/-! ## Semantics -/

/-- `run` with fuel `F` from `c` halts after exactly `s` counted steps. -/
def RunsTo (S : POM) (g : ℕ → Option ℕ) (F c s : ℕ) : Prop := ∃ L, run S.toOM g F c = some (s, L)

theorem runsTo_halt {S : POM} {g c} (h : S.kind c = 0) : RunsTo S g 0 c 0 :=
  ⟨[], by simp [run, POM.toOM, h]⟩

theorem runsTo_next {S : POM} {g F c s} (h : S.kind c = 1) (hr : RunsTo S g F (S.nxt c) s) :
    RunsTo S g (F + 1) c (s + 1) := by
  obtain ⟨L, hL⟩ := hr
  have hs : S.toOM.step c = .next (S.nxt c) := by simp [POM.toOM, h]
  exact ⟨L, by simp only [run, hs, hL, Option.map_some]⟩

theorem runsTo_query {S : POM} {g F c s a} (h0 : S.kind c ≠ 0) (h1 : S.kind c ≠ 1)
    (ha : g (S.qk c) = some a) (hr : RunsTo S g F (S.cont c a) s) :
    RunsTo S g (F + 1) c (s + 1) := by
  obtain ⟨L, hL⟩ := hr
  have hs : S.toOM.step c = .query (S.qk c) (S.cont c) := by simp [POM.toOM, h0, h1]
  exact ⟨(S.qk c, a) :: L, by simp only [run, hs, ha, hL, Option.map_some]⟩

noncomputable abbrev gBB : ℕ → Option ℕ := fun k => some (BB k)

theorem countdown (N m it acc : ℕ) : ∀ x, RunsTo itS gBB x (mk 3 N m it x acc) x
  | 0 => runsTo_halt (by simp [itS, itKind])
  | x + 1 => runsTo_next (by simp [itS, itKind])
      (by simpa [itS, itNxt] using countdown N m it acc x)

theorem inner (N m acc : ℕ) : ∀ (it x F s : ℕ),
    RunsTo itS gBB F (mk 1 N m 0 (BB^[it] x) acc) s →
      RunsTo itS gBB (F + it) (mk 1 N m it x acc) (s + it)
  | 0, x, F, s, h => by simpa using h
  | it + 1, x, F, s, h => by
    have h' := inner N m acc it (BB x) F s (by rwa [← Function.iterate_succ_apply])
    have := runsTo_query (S := itS) (g := gBB) (c := mk 1 N m (it + 1) x acc) (a := BB x)
      (by simp [itS, itKind]) (by simp [itS, itKind]) (by simp [itS, itQk])
      (by simpa [itS, itCont] using h')
    simpa [Nat.add_assoc] using this

theorem outer (N : ℕ) : ∀ (d m acc it x : ℕ), m + d = N + 1 →
    ∃ F s, RunsTo itS gBB F (mk 0 N m it x acc) s ∧ acc < s ∧ ∀ j, m ≤ j → j ≤ N → G j < s
  | 0, m, acc, it, x, hm => by
    have hmN : m - N ≠ 0 := by omega
    refine ⟨acc + 1 + 1, acc + 1 + 1, runsTo_next (by simp [itS, itKind, hmN])
      (by simpa [itS, itNxt] using countdown N m it acc (acc + 1)), by omega, fun j h1 h2 => by omega⟩
  | d + 1, m, acc, it, x, hm => by
    obtain ⟨F, s, hr, hacc, hj⟩ := outer N d (m + 1) (max acc (G m)) 0 (G m) (by omega)
    have h2 : RunsTo itS gBB (F + 1) (mk 2 N m 0 (G m) acc) (s + 1) :=
      runsTo_next (by simp [itS, itKind]) (by simpa [itS, itNxt] using hr)
    have h1 : RunsTo itS gBB (F + 1 + 1) (mk 1 N m 0 (G m) acc) (s + 1 + 1) :=
      runsTo_next (by simp [itS, itKind]) (by simpa [itS, itNxt] using h2)
    have hi := inner N m acc (BB m) m (F + 1 + 1) (s + 1 + 1) (by simpa [G] using h1)
    have h0 := runsTo_query (S := itS) (g := gBB) (c := mk 0 N m it x acc) (a := BB m)
      (by simp [itS, itKind, show m - N = 0 by omega])
      (by simp [itS, itKind, show m - N = 0 by omega]) (by simp [itS, itQk])
      (by simpa [itS, itCont] using hi)
    have hl1 := le_max_left acc (G m)
    have hl2 := le_max_right acc (G m)
    refine ⟨_, _, h0, by omega, fun j h1 h2 => ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with h | hlt
    · subst h; omega
    · have := hj j hlt h2; omega

/-- **Corollary.** `BBB N > BB^[BB N] N` for all sufficiently large `N`. -/
theorem BBB_gt_iterBB : ∃ N0, ∀ N ≥ N0, BB^[BB N] N < BBB N := by
  obtain ⟨c, hc⟩ := BBB_ge_POM itS itInp itInp_p
  refine ⟨2 * c, fun N hN => ?_⟩
  obtain ⟨F, s, ⟨L, hL⟩, -, hj⟩ := outer (2 * (N - c)) (2 * (N - c) + 1) 0 0 0 0 (by omega)
  have hle := hc (N - c) F (s, L) (by simpa [itInp] using hL)
  rw [show N - c + c = N by omega] at hle
  have := hj N (Nat.zero_le _) (by omega)
  simp only [G] at this
  omega

end BBB
