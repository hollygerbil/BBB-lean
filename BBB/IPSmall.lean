import BBB.IPTM
import BBB.IPTC
import BBB.IPGap
import BBB.IPWrite
import BBB.BProg10
import BBB.Small6

/-!
# The beeper on the instruction-pointer backend: concrete machine

Program tree `mainT = cons INIT (cons ROUND (cons (cons (dnz f) (exit true)) (exit false)))`,
compiled with `IPT.compile`; its shared DAG; the machine data `P`; the checks
(denotation of the DAG, leaf conditions) evaluated by the kernel.
-/

namespace BBB
namespace IPS

open IPT IPTM BL

/-- Register layout: the registers of INIT last (small chain index), which keeps INIT's gap
requirement `depth + chain index + 3` small; INIT then widens the gap for the rest. -/
def lay : List ℕ :=
  [23, 24, 3, 2, 1, 6, 7, 4, 16, 5, 8, 11, 19, 12, 18, 20, 13, 15, 22, 14, 25, 9, 0, 21, 17, 10]

theorem lay_nodup : lay.Nodup := by decide
abbrev SR : ℕ := BP6.SR

/-- `N := N + Mc * B ^ tc`, then clear `B` (as `INIT`, with `BP10.POW`). -/
def INIT : St := .seq BP10.POW (.seq (.mv 0 10) (.clr 9))

theorem sem_INIT (n a b e : ℕ) : St.sem INIT (BP7.r0 n a b e) = BP2.canon (n + a * b ^ e) 0 0 := by
  simp only [INIT, St.sem_seq, St.sem_mv, St.sem_clr, BP7.r0]
  have h := BP10.sem_POW (Function.update (Function.update (fun _ => 0) 0 n) 9 b) (by simp) e a
  rw [show Function.update (Function.update (Function.update (Function.update (fun _ => 0) 0 n)
    10 a) 9 b) 17 e = Function.update (Function.update (Function.update (Function.update
      (fun _ => 0) 0 n) 9 b) 17 e) 10 a by regs, h]
  simp only [BP2.canon]
  regs

theorem ok_INIT : INIT.Ok SR := St.Ok_of_okB (by decide)

def initT : IPT.T := IPT.compile SR INIT
def roundT : IPT.T := IPT.compile SR BP10.ROUND

theorem ok_ROUND10 : BP10.ROUND.Ok SR := St.Ok_of_okB (by decide)

theorem sem_ROUND10 (N t p : ℕ) :
    St.sem BP10.ROUND (BP2.canon N t p) =
      Function.update (BP2.canon N (t + 1) (Gh.V t N)) 3 (if Gh.V t N = p then 0 else 1) :=
  BP10.sem_ROUND N t p

/-- Round end: `dnz f`; nonzero ⇒ exit with a beep, zero ⇒ exit quietly. -/
def endT : IPT.T := .cons (.cons (.leaf (.dnz 3)) (.leaf (.exit true))) (.leaf (.exit false))

def mainT : IPT.T := .cons initT (.cons roundT endT)

/-! ## The DAG -/

/-- Distinct `cons` subtrees, children before parents. -/
def nodesAux : IPT.T → List IPT.T → List IPT.T
  | .cons a b, acc =>
    let acc := nodesAux b (nodesAux a acc)
    if .cons a b ∈ acc then acc else acc ++ [.cons a b]
  | _, acc => acc

def nodes : List IPT.T := nodesAux mainT []

def tgOf (u : IPT.T) : Tg :=
  match u with
  | .cons _ _ => .node (nodes.idxOf u)
  | .leaf l => .leaf l
  | .nil => .leaf .halt

def tbl : List (Tg × Tg) := nodes.map fun u =>
  match u with
  | .cons a b => (tgOf a, tgOf b)
  | _ => (.leaf .halt, .leaf .halt)



def root : ℕ := nodes.idxOf mainT

/-- Boolean check that a table entry denotes a tree. -/
def denB (tb : List (Tg × Tg)) : Tg → IPT.T → Bool
  | .node i, .cons a b => denB tb (tb.getD i (.leaf .halt, .leaf .halt)).1 a &&
      denB tb (tb.getD i (.leaf .halt, .leaf .halt)).2 b
  | .leaf l, .leaf l' => decide (l = l')
  | .leaf .halt, .nil => true
  | _, _ => false

theorem denB_sound {P : IPTM.Prog} : ∀ (g : Tg) (u : IPT.T), denB P.tbl g u = true → Den P g u
  | .node i, .cons a b, h => by
    simp only [denB, Bool.and_eq_true] at h
    exact .node (Prod.mk.eta) (denB_sound _ a h.1) (denB_sound _ b h.2)
  | .leaf l, .leaf l', h => by
    simp only [denB, decide_eq_true_eq] at h; subst h; exact .leaf l
  | .leaf .halt, .nil, _ => .nil
  | .node _, .nil, h => by simp [denB] at h
  | .node _, .leaf _, h => by simp [denB] at h
  | .leaf _, .cons _ _, h => by simp [denB] at h
  | .leaf (.inc _), .nil, h => by simp [denB] at h
  | .leaf (.dnz _), .nil, h => by simp [denB] at h
  | .leaf (.brk _), .nil, h => by simp [denB] at h
  | .leaf (.cont _), .nil, h => by simp [denB] at h
  | .leaf .beep, .nil, h => by simp [denB] at h
  | .leaf (.exit _), .nil, h => by simp [denB] at h

/-- Check a property of all leaves with their paths. -/
def checkLeaves (f : List Bool → IPT.Lf → Bool) : IPT.T → List Bool → Bool
  | .leaf l, q => f q l
  | .nil, _ => true
  | .cons a b, q => checkLeaves f a (q ++ [false]) && checkLeaves f b (q ++ [true])

theorem checkLeaves_sound (f : List Bool → IPT.Lf → Bool) : ∀ (u : IPT.T) (p : List Bool),
    checkLeaves f u p = true → ∀ q l, IPT.sub u q = some (.leaf l) → f (p ++ q) l = true
  | .leaf l, p, h, [], l', hs => by
    simp only [IPT.sub, Option.some.injEq, IPT.T.leaf.injEq] at hs; subst hs
    simpa [checkLeaves] using h
  | .leaf _, _, _, _ :: _, _, hs => by simp [IPT.sub] at hs
  | .nil, _, _, [], _, hs => by simp [IPT.sub] at hs
  | .nil, _, _, _ :: _, _, hs => by simp [IPT.sub] at hs
  | .cons a b, p, h, [], _, hs => by simp [IPT.sub] at hs
  | .cons a b, p, h, c :: q, l, hs => by
    simp only [checkLeaves, Bool.and_eq_true] at h
    simp only [IPT.sub] at hs
    cases c
    · have := checkLeaves_sound f a (p ++ [false]) h.1 q l (by simpa using hs)
      simpa using this
    · have := checkLeaves_sound f b (p ++ [true]) h.2 q l (by simpa using hs)
      simpa using this

def runLeB (Z : ℕ) (q : List Bool) : Bool :=
  (List.range (q.length + 1)).all fun n => decide (trail (q.take n) ≤ Z)

theorem runLeB_sound {Z : ℕ} {q : List Bool} (h : runLeB Z q = true) : RunLe Z q := by
  intro n hn
  simp only [runLeB, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h n (by omega)

/-- Maximal zero run of the leaf paths, and maximal depth. -/
def maxZ : IPT.T → List Bool → ℕ
  | .leaf _, q => (List.range (q.length + 1)).foldl (fun m n => max m (trail (q.take n))) 0
  | .nil, _ => 0
  | .cons a b, q => max (maxZ a (q ++ [false])) (maxZ b (q ++ [true]))

def depthT : IPT.T → ℕ
  | .cons a b => 1 + max (depthT a) (depthT b)
  | _ => 0


/-! ## The machine data and the kernel checks -/

/-- Gap requirement: for every register leaf, path length + chain index + 3 (and path length
for control leaves) is at most `Fmin`; for the leaves of INIT at most `FI`. -/
def Fmin : ℕ := 71
def FI : ℕ := 20
/-- Gap requirement at the very start (the checked prefix of INIT). -/
def F0 : ℕ := 9

def P : IPTM.Prog where
  tbl := tbl
  root := root
  Z := 4
  kOf x := lay.length - lay.idxOf x
  cells := []

def leafB (F : ℕ) (q : List Bool) : IPT.Lf → Bool
  | .inc x => decide (q.length + (lay.length - lay.idxOf x) + 3 ≤ F) && runLeB 4 q &&
      decide (x ∈ lay)
  | .dnz x => decide (q.length + (lay.length - lay.idxOf x) + 3 ≤ F) && runLeB 4 q &&
      decide (x ∈ lay)
  | .brk _ => decide (q.length ≤ F) && runLeB 4 q
  | .cont k => decide (q.length ≤ F) && runLeB 4 q && decide (1 ≤ k) &&
      decide (k ≤ q.count true)
  | _ => true

theorem leafB_sound {F : ℕ} {q : List Bool} {l : IPT.Lf} (h : leafB F q l = true) :
    LeafOK P lay F q l := by
  cases l <;> simp only [leafB, Bool.and_eq_true, decide_eq_true_eq] at h <;>
    simp only [LeafOK] <;> first
    | exact ⟨h.1.1, runLeB_sound h.1.2, h.2, rfl⟩
    | exact ⟨h.1, runLeB_sound h.2⟩
    | exact ⟨h.1.1.1, runLeB_sound h.1.1.2, h.1.2, h.2, fun h' => by simp [P] at h'⟩
    | trivial

theorem den_main : denB P.tbl (.node P.root) mainT = true := by decide +kernel

theorem leaves_main : checkLeaves (leafB Fmin) mainT [] = true := by decide +kernel

theorem leaves_init : checkLeaves (leafB FI) initT [false] = true := by decide +kernel

/-! ## The finite state set -/

def Sx : List Q :=
  (List.range tbl.length).map .node ++ (List.range 25).map (fun k => .D false (k + 1)) ++
  (List.range 25).map (fun k => .D true (k + 1)) ++
  [.SELm, .SELg, .SELf, .SELf0, .SELa, .SELb, .SELc, .INCm, .INCg, .INCf, .INCf0,
   .DNZm, .DNZg, .Pc1, .Pd1, .C1, .C2, .C3, .WL, .WLz, .SK, .Pc2, .Pd2,
   .R1, .R1z, .R1g, .R2, .R2z, .R2g, .BRK 0, .BRK 1, .CONT 1, .SEEK] ++
  (List.range 5).map .W

def closedB : Bool := Sx.all fun q => [false, true].all fun b =>
  match (δ P q b).2.2 with
  | .inl q' => decide (q' ∈ Sx)
  | .inr _ => true

theorem closedB_true : closedB = true := by decide +kernel

def S : Finset Q := Sx.toFinset

theorem closed_S : Closed (mach P) S := by
  intro q hq b q' h
  have hc := closedB_true
  simp only [closedB, List.all_eq_true] at hc
  have := hc q (by simpa [S] using hq) b (by cases b <;> simp)
  simp only [mach] at h
  rw [h] at this
  simpa [S] using this

theorem card_S : S.card = 340 := by decide +kernel

theorem cont1_S : Q.CONT 1 ∈ S := by decide +kernel

/-! ## Abstract rounds -/

open St in
theorem abs_init (n a b e : ℕ) :
    IPT.Reach mainT ⟨[], BP7.r0 n a b e⟩ ⟨[true], BP2.canon (n + a * b ^ e) 0 0⟩ := by
  rcases IPT.compile_correct' (S := SR) ok_INIT with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h (by decide +kernel)
  · have := h mainT [false] (BP7.r0 n a b e) [true] rfl (by decide) (by simp [BP7.r0, SR, BP6.SR, BP2.SR])
    rwa [sem_INIT] at this

theorem descend_end0 : IPT.descend mainT [true, true] = (.dnz 3, [true, true, false, false]) := by
  simp [mainT, endT, IPT.descend]
theorem descend_exitF : IPT.descend mainT [true, true, true] = (.exit false, [true, true, true]) := by
  simp [mainT, endT, IPT.descend]
theorem descend_exitT :
    IPT.descend mainT [true, true, false, true] = (.exit true, [true, true, false, true]) := by
  simp [mainT, endT, IPT.descend]

/-- One round, abstractly: from the loop start to an exit leaf with the round's bit. -/
theorem abs_round (M j : ℕ) :
    IPT.Reach mainT ⟨[true], BP2.canon M j (BP2.pv M j)⟩
      ⟨if Gh.bit M j then [true, true, false, true] else [true, true, true],
        BP2.canon M (j + 1) (BP2.pv M (j + 1))⟩ := by
  set r := BP2.canon M j (BP2.pv M j)
  have h1 : IPT.Reach mainT ⟨[true], r⟩ ⟨[true, true], St.sem BP10.ROUND r⟩ := by
    rcases IPT.compile_correct' (S := SR) ok_ROUND10 with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h (by decide +kernel)
    · exact h mainT [true, false] r [true, true] rfl (by decide) (by simp [r, BP2.canon, SR, BP6.SR, BP2.SR])
  rw [sem_ROUND10] at h1
  set r1 := Function.update (BP2.canon M (j + 1) (Gh.V j M)) 3 (if Gh.V j M = BP2.pv M j then 0 else 1)
  have hbit := BP3.round_bit M j
  have hnext := BP3.round_next M j
  by_cases hf : Gh.V j M = BP2.pv M j
  · -- flag 0: quiet exit
    have hr0 : r1 3 = 0 := by simp [r1, hf]
    have hb : Gh.bit M j = false := by rw [← hbit]; simp [hf]
    have hs : IPT.step mainT ⟨[true, true], r1⟩ = some (⟨[true, true, true], r1⟩, false) := by
      simp only [IPT.step, descend_end0, hr0, ite_true]; rfl
    rw [hb]
    simp only [Bool.false_eq_true, ite_false]
    have : r1 = BP2.canon M (j + 1) (BP2.pv M (j + 1)) := by
      rw [← hnext]; simp [r1, hf]
    rw [← this]
    exact h1.trans (.single hs)
  · have hr1 : r1 3 = 1 := by simp [r1, hf]
    have hb : Gh.bit M j = true := by rw [← hbit]; simp [hf]
    have hs : IPT.step mainT ⟨[true, true], r1⟩ =
        some (⟨[true, true, false, true], Function.update r1 3 (r1 3 - 1)⟩, false) := by
      simp only [IPT.step, descend_end0, hr1, one_ne_zero, ite_false]; rfl
    rw [hb]
    simp only [ite_true]
    rw [← hnext]
    exact h1.trans (.single hs)

/-! ## Rounds of the machine -/

theorem den : Den P (.node P.root) mainT := denB_sound (P := P) _ _ den_main

theorem treeOK : TreeOK P lay Fmin mainT := fun q l h => by
  have := checkLeaves_sound (leafB Fmin) mainT [] leaves_main q l h
  exact leafB_sound (by simpa using this)

theorem initOK : ∀ q l, IPT.sub mainT q = some (.leaf l) → [false] <+: q → LeafOK P lay FI q l := by
  rintro q l h ⟨q', rfl⟩
  have h' : IPT.sub initT q' = some (.leaf l) := by simpa [mainT, IPT.sub] using h
  have := checkLeaves_sound (leafB FI) initT [false] leaves_init q' l h'
  exact leafB_sound this

/-- Path after the checked prefix of INIT (15 steps, 6 nonzero `dnz`). -/
def p13 : List Bool := [false, false, true, false, true, true]

set_option maxHeartbeats 4000000 in
theorem pre_map (n : ℕ) : (IPT.chk leafB mainT F0 15 ⟨[], BP7.r0 n 4 10 2⟩).map
    (fun x => (x.1.p, x.2)) = some (p13, 6) := by
  rfl

theorem pre_chk (n : ℕ) : ∃ c', IPT.chk leafB mainT F0 15 ⟨[], BP7.r0 n 4 10 2⟩ = some (c', 6) ∧
    c'.p = p13 := by
  have h := pre_map n
  rcases hc : IPT.chk leafB mainT F0 15 ⟨[], BP7.r0 n 4 10 2⟩ with _ | ⟨c', N⟩
  · rw [hc] at h; simp at h
  · rw [hc] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨c', by rw [h.2], h.1⟩

theorem pre_chk' (n a b e : ℕ) (hab : a = 4 ∧ b = 10 ∧ e = 2) :
    ∃ c', IPT.chk leafB mainT F0 15 ⟨[], BP7.r0 n a b e⟩ = some (c', 6) ∧ c'.p = p13 := by
  obtain ⟨rfl, rfl, rfl⟩ := hab; exact pre_chk n

/-- INIT performs at least `a * b ^ e` nonzero `dnz` steps (in `N := N + Mc`). -/
theorem cnt_init (n a b e : ℕ) :
    a * b ^ e ≤ IPT.cntLB (IPT.desugar SR (IPT.rassoc INIT)) (BP7.r0 n a b e) := by
  have hok := ok_INIT
  have hpow : BP10.POW.Ok SR := hok.1
  have hA : St.sem (IPT.desugar SR (IPT.rassoc BP10.POW)) (BP7.r0 n a b e) =
      St.sem BP10.POW (BP7.r0 n a b e) := by
    rw [IPT.sem_desugar SR _ (IPT.Ok_rassoc hpow) _ (by simp [BP7.r0, SR, BP6.SR, BP2.SR]),
      IPT.sem_rassoc]
  have hP : St.sem BP10.POW (BP7.r0 n a b e) 10 = a * b ^ e := by
    have h := BP10.sem_POW (Function.update (Function.update (fun _ => 0) 0 n) 9 b) (by simp) e a
    rw [show BP7.r0 n a b e = Function.update (Function.update (Function.update
      (Function.update (fun _ => 0) 0 n) 9 b) 17 e) 10 a by
      funext z; simp only [BP7.r0, Function.update_apply]; split_ifs <;> simp_all, h]
    simp
  have e1 : IPT.desugar SR (IPT.rassoc INIT) = .seq (IPT.desugar SR (IPT.rassoc BP10.POW))
      (.seq (.rep 10 (.inc 0)) (.rep 9 .nop)) := by
    simp [INIT, BP10.POW, IPT.rassoc, IPT.app, IPT.desugar]
  rw [e1]
  simp only [IPT.cntLB, hA, hP]
  omega

/-- Registers and loop path at the start of round `j` (round `0` also runs INIT). -/
def regsAt (n a b e : ℕ) (j : ℕ) : ℕ → ℕ :=
  if j = 0 then BP7.r0 n a b e else BP2.canon (n + a * b ^ e) j (BP2.pv (n + a * b ^ e) j)

def pathAt (j : ℕ) : List Bool := if j = 0 then [] else [true]

theorem abs_run (n a b e j : ℕ) :
    IPT.Reach mainT ⟨pathAt j, regsAt n a b e j⟩
      ⟨if Gh.bit (n + a * b ^ e) j then [true, true, false, true] else [true, true, true],
        regsAt n a b e (j + 1)⟩ := by
  have hr := abs_round (n + a * b ^ e) j
  have h1 : regsAt n a b e (j + 1) = BP2.canon (n + a * b ^ e) (j + 1) (BP2.pv (n + a * b ^ e) (j + 1)) := by
    simp [regsAt]
  rw [h1]
  by_cases hj : j = 0
  · subst hj
    have h0 : regsAt n a b e 0 = BP7.r0 n a b e := by simp [regsAt]
    rw [h0, show pathAt 0 = [] from rfl]
    rw [show BP2.pv (n + a * b ^ e) 0 = 0 from rfl] at hr
    exact (abs_init n a b e).trans hr
  · have h0 : regsAt n a b e j = BP2.canon (n + a * b ^ e) j (BP2.pv (n + a * b ^ e) j) := by
      simp [regsAt, hj]
    rw [h0, show pathAt j = [true] by simp [pathAt, hj]]
    exact hr

/-- Gap requirement at the start of round `j`: small before INIT, `Fmin` afterwards. -/
def Freq (j : ℕ) : ℕ := if j = 0 then F0 else Fmin

/-- A round boundary: the machine is about to restart the loop with `CONT 1`. -/
def Bdry (n a b e j : ℕ) (T : ℤ → Bool) (h : ℤ) : Prop :=
  ∃ pc g, T = tapeL (true :: (pc ++ (List.replicate g false ++
      fileH (lay.map (regsAt n a b e j)) lay.length))) ∧ h = pc.length ∧ RunLe 4 pc ∧
    1 ≤ pc.count true ∧ IPT.cont 1 pc = pathAt j ∧ Freq j ≤ pc.length + g

/-- The abstract part of round `j` on the machine (for `j = 0` with INIT, whose many `dnz`
steps widen the gap from `FI` to more than `Fmin`). -/
theorem abs_sim (n a b e j : ℕ) (hab : a = 4 ∧ b = 10 ∧ e = 2) {G : ℕ}
    (hF : Freq j ≤ (pathAt j).length + G) :
    ∃ k g', Reach (mach P) (.node P.root) (tpc (pathAt j) 0 G (lay.map (regsAt n a b e j))
        lay.length) 1 k (.node P.root)
      (tpc (if Gh.bit (n + a * b ^ e) j then [true, true, false, true] else [true, true, true])
        0 g' (lay.map (regsAt n a b e (j + 1))) lay.length) 1 ∧
      Fmin ≤ (if Gh.bit (n + a * b ^ e) j then [true, true, false, true]
        else [true, true, true]).length + g' := by
  set M := n + a * b ^ e
  have hr1 : regsAt n a b e (j + 1) = BP2.canon M (j + 1) (BP2.pv M (j + 1)) := by simp [regsAt, M]
  rw [hr1]
  by_cases hj : j = 0
  · subst hj
    have hK : a * b ^ e = 400 := by obtain ⟨rfl, rfl, rfl⟩ := hab; rfl
    have h0 : regsAt n a b e 0 = BP7.r0 n a b e := by simp [regsAt]
    rw [h0, show pathAt 0 = [] from rfl]
    rw [show pathAt 0 = [] from rfl, show Freq 0 = F0 from rfl] at hF
    obtain ⟨N1, hN1, hc⟩ := IPT.compile_correctC (S := SR) ok_INIT (by decide +kernel) mainT
      [false] (BP7.r0 n a b e) [true] rfl (by decide) (by simp [BP7.r0, SR, BP6.SR, BP2.SR])
    rw [sem_INIT, show IPT.norm [false] = [] by decide] at hc
    have hcnt := cnt_init n a b e
    obtain ⟨c', hpre, hp'⟩ := pre_chk' n a b e hab
    obtain ⟨M', hM', hc'⟩ := IPT.CR_chk 15 F0 _ _ _ hpre hc rfl
    obtain ⟨k0, g0', r0', h0', hv0⟩ := sim_chk (P := P) den lay_nodup
      (fun F q l h => leafB_sound h) 15 F0 _ _ _ hpre ⟨_, rfl⟩ G (by simpa using hF)
    have hFI : FI = 20 := rfl
    have hF0 : F0 = 9 := rfl
    have hl : c'.p.length = 6 := by rw [hp']; rfl
    obtain ⟨k1, g1, r1, h1⟩ := sim_reachC (P := P) den lay_nodup initOK hc' hv0 (g := g0')
      (by omega)
    have hr := abs_round M 0
    rw [show BP2.pv M 0 = 0 from rfl] at hr
    obtain ⟨k2, g2, r2, h2⟩ := sim_reach (P := P) den lay_nodup treeOK hr ⟨_, rfl⟩ (g := g1)
      (by simp only [List.length_cons, List.length_nil] at h1 ⊢
          have hFm : Fmin = 71 := rfl
          omega)
    have hFm : Fmin = 71 := rfl
    exact ⟨_, g2, (r0'.trans r1).trans r2, by
      simp only [List.length_cons, List.length_nil] at h1 h2 ⊢
      omega⟩
  · have h0 : regsAt n a b e j = BP2.canon M j (BP2.pv M j) := by simp [regsAt, hj, M]
    rw [h0, show pathAt j = [true] by simp [pathAt, hj]]
    rw [show pathAt j = [true] by simp [pathAt, hj], show Freq j = Fmin by simp [Freq, hj]] at hF
    obtain ⟨k2, g2, r2, h2⟩ := sim_reach (P := P) den lay_nodup treeOK (abs_round M j) ⟨_, rfl⟩
      (g := G) hF
    exact ⟨_, _, r2, by simp only at h2 ⊢; omega⟩

theorem tm_round (n a b e j : ℕ) (hab : a = 4 ∧ b = 10 ∧ e = 2) {T : ℤ → Bool} {h : ℤ}
    (hb : Bdry n a b e j T h) :
    ∃ k T' h', (mach P).Runs (.CONT 1) T h k (Gh.bit (n + a * b ^ e) j) T' h' ∧
      Bdry n a b e (j + 1) T' h' := by
  obtain ⟨pc, g, rfl, rfl, hR, hc, hcont, hF⟩ := hb
  set vs := lay.map (regsAt n a b e j)
  obtain ⟨n1, z, r1, hz⟩ := restart (P := P) (List.replicate g false ++ fileH vs lay.length) hR hc
    (fun h => by simp [P] at h)
  rw [hcont] at r1 hz
  have e1 : tapeL (true :: (pathAt j ++ (List.replicate z false ++ (List.replicate g false ++
      fileH vs lay.length)))) = tpc (pathAt j) 0 (z + g) vs lay.length := by
    simp [tpc, rep_merge]
  rw [e1] at r1
  obtain ⟨n2, g', r2, hF'⟩ := abs_sim n a b e j hab (G := z + g) (by omega)
  set qe := if Gh.bit (n + a * b ^ e) j then [true, true, false, true] else [true, true, true]
    with hqe
  have hdes : IPT.descend mainT qe = (.exit (Gh.bit (n + a * b ^ e) j), qe) := by
    rw [hqe]; split_ifs with hbit
    · rw [hbit]; exact descend_exitT
    · rw [Bool.not_eq_true] at hbit; rw [hbit]; exact descend_exitF
  set vs' := lay.map (regsAt n a b e (j + 1))
  obtain ⟨n3, r3⟩ := exit_run (P := P) den hdes
    (List.replicate 0 true ++ (List.replicate g' false ++ fileH vs' lay.length))
  rw [show tapeL (true :: (qe ++ (List.replicate 0 true ++ (List.replicate g' false ++
    fileH vs' lay.length)))) = tpc qe 0 g' vs' lay.length by simp [tpc]] at r3
  refine ⟨_, _, _, Reach.runs' (r1.trans r2) r3 rfl rfl, ?_⟩
  -- the next boundary
  have hqe0 : qe = qe.dropLast ++ [true] := by rw [hqe]; split_ifs <;> rfl
  have hupd : Function.update (tpc qe 0 g' vs' lay.length) (qe.length : ℤ) false =
      tapeL (true :: (qe.dropLast ++ (List.replicate (g' + 1) false ++ fileH vs' lay.length))) := by
    have := tapeL_update_mid (true :: qe.dropLast)
      (List.replicate g' false ++ fileH vs' lay.length) true false
    have hl : ((true :: qe.dropLast).length : ℤ) = qe.length := by
      conv_rhs => rw [hqe0]
      simp
    have ht : tpc qe 0 g' vs' lay.length = tapeL (true :: qe.dropLast ++ true ::
        (List.replicate g' false ++ fileH vs' lay.length)) := by
      have e2 : tpc qe 0 g' vs' lay.length = tapeL (true :: (qe ++ (List.replicate g' false ++
          fileH vs' lay.length))) := by simp [tpc]
      rw [e2]
      conv_lhs => rw [hqe0]
      simp
    rw [ht, ← hl, this, List.replicate_succ]
    simp
  refine ⟨qe.dropLast, g' + 1, hupd, ?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [hqe0]
    simp
  · rw [hqe]; split_ifs <;> exact runLeB_sound (by decide)
  · rw [hqe]; split_ifs <;> decide
  · rw [hqe]; split_ifs <;> simp [pathAt, IPT.cont, IPT.contR, IPT.norm]
  · have : qe.length = qe.dropLast.length + 1 := by conv_lhs => rw [hqe0]
                                                    simp
    show Freq (j + 1) ≤ qe.dropLast.length + (g' + 1)
    rw [show Freq (j + 1) = Fmin from rfl]
    omega

/-! ## The writer and the sequence of rounds -/

/-- Initial gap (`FI ≤ 1 + g0`; INIT widens it). -/
def g0 : ℕ := 8

/-- What the writer writes: marker, a path bit `1` (so that `CONT 1` starts at the root),
the gap, the register file with `N = n` and the constants `a, b, e`. -/
def Mw (n a b e : ℕ) : List Bool :=
  true :: ([true] ++ (List.replicate g0 false ++ encL (0 :: lay.map (BP7.r0 n a b e))))

theorem sum_r0 (n a b e : ℕ) : (lay.map (BP7.r0 n a b e)).sum = n + a + b + e := by
  simp [lay, BP7.r0]; omega

theorem Mw_length (n a b e : ℕ) : (Mw n a b e).length = n + a + b + e + 64 := by
  simp only [Mw, List.length_cons, List.length_append, List.length_singleton,
    List.length_replicate, BP3.encL_length, List.sum_cons, List.length_map]
  rw [sum_r0 n a b e]
  simp [g0, lay]; ring

theorem bdry0 (n a b e : ℕ) : Bdry n a b e 0 (tapeL (Mw n a b e)) 1 := by
  refine ⟨[true], g0, ?_, rfl, runLeB_sound (by decide), by decide, by decide, by decide⟩
  have := tapeL_fileH_end (true :: ([true] ++ List.replicate g0 false))
    (lay.map (regsAt n a b e 0))
  simp only [regsAt, ite_true, List.length_map, List.cons_append, List.append_assoc] at this ⊢
  rw [this]; rfl

/-- The sequence of round boundaries (chosen; the gaps are not explicit). -/
noncomputable def seqB (n a b e : ℕ) (hab : a = 4 ∧ b = 10 ∧ e = 2) :
    ∀ j : ℕ, {x : (ℤ → Bool) × ℤ // Bdry n a b e j x.1 x.2}
  | 0 => ⟨(tapeL (Mw n a b e), 1), bdry0 n a b e⟩
  | j + 1 =>
    let x := seqB n a b e hab j
    let h := tm_round n a b e j hab x.2
    ⟨(h.choose_spec.choose, h.choose_spec.choose_spec.choose),
      h.choose_spec.choose_spec.choose_spec.2⟩

theorem seqB_runs (n a b e : ℕ) (hab : a = 4 ∧ b = 10 ∧ e = 2) (j : ℕ) : ∃ k, (mach P).Runs (.CONT 1)
    (seqB n a b e hab j).1.1 (seqB n a b e hab j).1.2 k (Gh.bit (n + a * b ^ e) j)
    (seqB n a b e hab (j + 1)).1.1 (seqB n a b e hab (j + 1)).1.2 :=
  ⟨_, (tm_round n a b e j hab (seqB n a b e hab j).2).choose_spec.choose_spec.choose_spec.1⟩

/-! ## The final theorem -/

/-- The body: the machine restricted to its 340 reachable states, started at `CONT 1`. -/
def Body : Frag {q // q ∈ S} Bool := restrict (mach P) S closed_S (.CONT 1) cont1_S

theorem card_body : Fintype.card {q // q ∈ S} = 340 := by
  rw [Fintype.card_coe]; exact card_S

/-- The constant for `K = a * b ^ e`. -/
def cIP (a b e : ℕ) : ℕ := (a + b + e + 42) + (340 + 2)

/-- The writer's straight part: the INIT blocks `b, n, 0, e`, `a`, a spacing and the counter. -/
def Cw (n a b e : ℕ) : List Bool := IPW.Lr [b, n, 0, e] a 11 0

theorem Cw_length (n a b e : ℕ) : (Cw n a b e).length = n + a + b + e + 22 := by
  simp [Cw, IPW.Lr, BP3.encL_length]; ring

theorem r0_lay (n a b e : ℕ) :
    0 :: lay.map (BP7.r0 n a b e) = List.replicate 22 0 ++ [b, n, 0, e, a] := by
  simp [lay, BP7.r0, Function.update]

/-- The looping writer leaves exactly the tape `Mw` (plus blanks). -/
theorem writer_tape (n a b e : ℕ) :
    tapeL (true :: true :: (List.replicate 8 false ++ IPW.Lr [b, n, 0, e] a 11 11)) =
      tapeL (Mw n a b e) := by
  have h := IPW.tapeL_app_zeros (Mw n a b e) 12
  rw [← h]; congr 1
  simp only [Mw, g0, r0_lay, IPW.Lr, encL_append, List.cons_append, List.singleton_append,
    List.append_assoc]
  simp [blk, List.replicate_succ]

/-- The writer, restricted to its `n + a + b + e + 42` states. -/
def Wtr (n a b e : ℕ) : Frag {q // q ∈ IPW.SW (Cw n a b e).length} Unit :=
  restrict (IPW.wrt (Cw n a b e)) _ (IPW.closed_SW _) (.Wr 0)
    (IPW.wr0_SW _ (by rw [Cw_length]; omega))

theorem G_lt_BBB (a b e : ℕ) (hK : cIP a b e ≤ a * b ^ e) (hab : a = 4 ∧ b = 10 ∧ e = 2) :
    ∀ M ≥ a * b ^ e, G M < BBB M := by
  classical
  intro M hM
  set n := M - a * b ^ e
  have hN : n + a * b ^ e = M := by omega
  have hpos : 0 < M := by simp [cIP] at hK; omega
  obtain ⟨hfin, j1, hb1, hle⟩ := Gh.beeps (N := M) hpos
  obtain ⟨kw, hw⟩ := IPW.writer_runs [b, n, 0, e] a 11 (by norm_num)
  set d : ℤ := -(((IPW.Lr [b, n, 0, e] a 11 0).length + 10 + 4 * 11 : ℕ) - 1 : ℤ)
  rw [writer_tape] at hw
  let T : ℕ → (ℤ → Bool) × ℤ := fun j =>
    (shiftT d (seqB n a b e hab j).1.1, (seqB n a b e hab j).1.2 + d)
  choose k hk using seqB_runs n a b e hab
  have key := lt_BBB_of_body (Wtr n a b e) Body T k (Gh.bit M) kw
    (by
      have := Runs.restrict (IPW.closed_SW (Cw n a b e)) (IPW.wr0_SW _ (by rw [Cw_length]; omega))
        (IPW.wr0_SW _ (by rw [Cw_length]; omega)) hw
      have e0 : (T 0).2 = 1 + d := by show (1 : ℤ) + d = _; rfl
      rw [e0]; exact this)
    (fun j => by
      have := IPTM.Runs.shift (hk j) d
      rw [hN] at this
      exact Runs.restrict closed_S cont1_S cont1_S this)
    hfin hb1 (N := M) (by
      rw [Fintype.card_coe, IPW.card_SW, card_body, Cw_length]
      simp only [cIP] at hK; omega)
  omega

/-- The overhead for `K = 4 * 10 ^ 2 = 400`. -/
theorem cIP_value : cIP 4 10 2 = 400 := by decide

end IPS

/-- **`BBB N > BB^[BB N] N` for every `N ≥ 400`** (our convention). -/
theorem BBB_gt_iterBB_400 : ∀ N ≥ 400, BB^[BB N] N < BBB N := fun N hN =>
  IPS.G_lt_BBB 4 10 2 (by rw [IPS.cIP_value]; norm_num) ⟨rfl, rfl, rfl⟩ N (by norm_num; omega)

/-- The same in the literature convention (one-based last-beep score). -/
theorem BBBlit_gt_iterBB_400 : ∀ N ≥ 400, BB^[BB N] N < BBBlit N := fun N hN =>
  lt_of_lt_of_le (BBB_gt_iterBB_400 N hN) (BBB_le_BBBlit N)

end BBB
