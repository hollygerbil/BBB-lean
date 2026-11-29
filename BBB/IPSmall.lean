import BBB.IPTM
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

abbrev lay : List ℕ := BP6.lay
abbrev SR : ℕ := BP6.SR

def initT : IPT.T := IPT.compile SR BP7.INIT
def roundT : IPT.T := IPT.compile SR BP5.ROUND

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

def Dmax : ℕ := 61

def P : IPTM.Prog where
  tbl := tbl
  root := root
  Z := 4
  kOf x := lay.length - lay.idxOf x
  cells := []

def leafB (q : List Bool) : IPT.Lf → Bool
  | .inc x => decide (q.length ≤ Dmax) && runLeB 4 q && decide (x ∈ lay)
  | .dnz x => decide (q.length ≤ Dmax) && runLeB 4 q && decide (x ∈ lay)
  | .brk _ => decide (q.length ≤ Dmax) && runLeB 4 q
  | .cont k => decide (q.length ≤ Dmax) && runLeB 4 q && decide (1 ≤ k) && decide (k ≤ q.count true)
  | _ => true

theorem leafB_sound {q : List Bool} {l : IPT.Lf} (h : leafB q l = true) : LeafOK P lay Dmax q l := by
  cases l <;> simp only [leafB, Bool.and_eq_true, decide_eq_true_eq] at h <;>
    simp only [LeafOK] <;> first
    | exact ⟨h.1.1, runLeB_sound h.1.2, h.2, rfl⟩
    | exact ⟨h.1, runLeB_sound h.2⟩
    | exact ⟨h.1.1.1, runLeB_sound h.1.1.2, h.1.2, h.2⟩
    | trivial

theorem den_main : denB P.tbl (.node P.root) mainT = true := by decide +kernel

theorem leaves_main : checkLeaves leafB mainT [] = true := by decide +kernel

/-! ## The finite state set -/

def Sx : List Q :=
  (List.range tbl.length).map .node ++ (List.range 26).map (fun k => .D false (k + 1)) ++
  (List.range 26).map (fun k => .D true (k + 1)) ++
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

theorem card_S : S.card = 366 := by decide +kernel

theorem cont1_S : Q.CONT 1 ∈ S := by decide +kernel

/-! ## Abstract rounds -/

open St in
theorem abs_init (n a b e : ℕ) :
    IPT.Reach mainT ⟨[], BP7.r0 n a b e⟩ ⟨[true], BP2.canon (n + a * b ^ e) 0 0⟩ := by
  rcases IPT.compile_correct' (S := SR) BP7.ok_INIT with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h (by decide +kernel)
  · have := h mainT [false] (BP7.r0 n a b e) [true] rfl (by decide) (by simp [BP7.r0, SR, BP6.SR, BP2.SR])
    rwa [BP7.sem_INIT] at this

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
  have h1 : IPT.Reach mainT ⟨[true], r⟩ ⟨[true, true], St.sem BP5.ROUND r⟩ := by
    rcases IPT.compile_correct' (S := SR) BP6.ok_ROUND5 with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h (by decide +kernel)
    · exact h mainT [true, false] r [true, true] rfl (by decide) (by simp [r, BP2.canon, SR, BP6.SR, BP2.SR])
  rw [BP6.sem_ROUND5] at h1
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

theorem treeOK : TreeOK P lay Dmax mainT := fun q l h => by
  have := checkLeaves_sound leafB mainT [] leaves_main q l h
  exact leafB_sound (by simpa using this)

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

/-- A round boundary: the machine is about to restart the loop with `CONT 1`. -/
def Bdry (n a b e j : ℕ) (T : ℤ → Bool) (h : ℤ) : Prop :=
  ∃ pc g, T = tapeL (true :: (pc ++ (List.replicate g false ++
      fileH (lay.map (regsAt n a b e j)) lay.length))) ∧ h = pc.length ∧ RunLe 4 pc ∧
    1 ≤ pc.count true ∧ IPT.cont 1 pc = pathAt j ∧ Dmax + lay.length + 3 ≤ pc.length + g

theorem tm_round (n a b e j : ℕ) {T : ℤ → Bool} {h : ℤ} (hb : Bdry n a b e j T h) :
    ∃ k T' h', (mach P).Runs (.CONT 1) T h k (Gh.bit (n + a * b ^ e) j) T' h' ∧
      Bdry n a b e (j + 1) T' h' := by
  obtain ⟨pc, g, rfl, rfl, hR, hc, hcont, hF⟩ := hb
  set vs := lay.map (regsAt n a b e j)
  obtain ⟨n1, z, r1, hz⟩ := restart (P := P) (List.replicate g false ++ fileH vs lay.length) hR hc
  rw [hcont] at r1 hz
  have e1 : tapeL (true :: (pathAt j ++ (List.replicate z false ++ (List.replicate g false ++
      fileH vs lay.length)))) = tpc (pathAt j) 0 (z + g) vs lay.length := by
    simp [tpc, rep_merge]
  rw [e1] at r1
  have hv : IPT.Valid mainT (pathAt j) := by
    unfold pathAt; split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨n2, g', r2, hF'⟩ := sim_reach (P := P) den BP6.lay_nodup treeOK (abs_run n a b e j) hv
    (g := z + g) (by show Dmax + lay.length + 3 ≤ (pathAt j).length + (z + g); omega)
  simp only at r2 hF'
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
    show Dmax + lay.length + 3 ≤ qe.dropLast.length + (g' + 1)
    have h2 : (pathAt j).length + (z + g) ≤ qe.length + g' := hF'
    omega

end IPS
end BBB
