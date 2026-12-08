import BBB.V2Prog
import BBB.IPTG
import BBB.IPSmall
import BBB.Rounds0

/-!
# V2: the 242-state machine (IP backend for `V2.ROUND`)

Designed by Claude (Anthropic) under Alon Yuval's direction.
Program tree `mainT = cons (inc 1) (cons ROUND (cons (cons (dnz 3) (exit true)) (exit false)))`,
compiled with desugar temp 26 (unused: the round has no `add`); its DAG; the machine data;
the kernel checks.
-/

namespace BBB
namespace V2M

open IPT IPTM BL

/-- Register layout (shallow use first, deepest last). -/
def lay : List ℕ := [1, 15, 12, 3, 8, 9, 5, 10, 6, 0, 16, 20, 17]

theorem lay_nodup : lay.Nodup := by decide

def initT : IPT.T := IPT.compile 26 (.inc 1)
def roundT : IPT.T := IPT.compile 26 V2.ROUND
def mainT : IPT.T := .cons initT (.cons roundT IPS.endT)

def nodes : List IPT.T := IPS.nodesAux mainT []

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

/-- Static gap requirement (all leaves). -/
def Fmin : ℕ := 62
/-- Gap at the very start (written by the writer). -/
def F0 : ℕ := 17

def P : IPTM.Prog where
  tbl := tbl
  root := root
  Z := 3
  kOf x := lay.length - lay.idxOf x
  cells := []

def leafB (F : ℕ) (q : List Bool) : IPT.Lf → Bool
  | .inc x => decide (q.length + (lay.length - lay.idxOf x) + 3 ≤ F) && IPS.runLeB 3 q &&
      decide (x ∈ lay)
  | .dnz x => decide (q.length + (lay.length - lay.idxOf x) + 3 ≤ F) && IPS.runLeB 3 q &&
      decide (x ∈ lay)
  | .brk _ => decide (q.length ≤ F) && IPS.runLeB 3 q
  | .cont k => decide (q.length ≤ F) && IPS.runLeB 3 q && decide (1 ≤ k) &&
      decide (k ≤ q.count true)
  | _ => true

theorem leafB_sound {F : ℕ} {q : List Bool} {l : IPT.Lf} (h : leafB F q l = true) :
    LeafOK P lay F q l := by
  cases l <;> simp only [leafB, Bool.and_eq_true, decide_eq_true_eq] at h <;>
    simp only [LeafOK] <;> first
    | exact ⟨h.1.1, IPS.runLeB_sound h.1.2, h.2, rfl⟩
    | exact ⟨h.1, IPS.runLeB_sound h.2⟩
    | exact ⟨h.1.1.1, IPS.runLeB_sound h.1.1.2, h.1.2, h.2, fun h' => by simp [P] at h'⟩
    | trivial

theorem den_main : IPS.denB P.tbl (.node P.root) mainT = true := by decide +kernel

theorem leaves_main : IPS.checkLeaves (leafB Fmin) mainT [] = true := by decide +kernel

theorem den : Den P (.node P.root) mainT := IPS.denB_sound (P := P) _ _ den_main

theorem treeOK : TreeOK P lay Fmin mainT := fun q l h => by
  have := IPS.checkLeaves_sound (leafB Fmin) mainT [] leaves_main q l h
  exact leafB_sound (by simpa using this)

/-! ## The finite state set -/

def Sx : List Q :=
  (List.range tbl.length).map .node ++ (List.range 13).map (fun k => .D false (k + 1)) ++
  (List.range 13).map (fun k => .D true (k + 1)) ++
  [.SELm, .SELg, .SELf, .SELf0, .SELa, .SELb, .SELc, .INCm, .INCg, .INCf, .INCf0,
   .DNZm, .DNZg, .Pc1, .Pd1, .C1, .C2, .C3, .WL, .WLz, .SK, .Pc2, .Pd2,
   .R1, .R1z, .R1g, .R2, .R2z, .R2g, .BRK 0, .BRK 1, .CONT 1, .SEEK] ++
  (List.range 4).map .W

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

theorem card_S : S.card = 215 := by decide +kernel

theorem cont1_S : Q.CONT 1 ∈ S := by decide +kernel

theorem root_S : Q.node P.root ∈ S := by decide +kernel

end V2M
end BBB
