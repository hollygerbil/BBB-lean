import BBB.V2Prog
import BBB.IPSmall
open BBB IPT IPTM

namespace M
def lay : List ℕ := [1, 15, 12, 3, 8, 9, 5, 10, 6, 0, 16, 20, 17]
def initT : T := compile 26 (.inc 1)
def roundT : T := compile 26 V2.ROUND
def mainT : T := .cons initT (.cons roundT IPS.endT)
def nodes : List T := IPS.nodesAux mainT []
def tgOf (u : T) : Tg := match u with
  | .cons _ _ => .node (nodes.idxOf u) | .leaf l => .leaf l | .nil => .leaf .halt
def tbl : List (Tg × Tg) := nodes.map fun u => match u with
  | .cons a b => (tgOf a, tgOf b) | _ => (.leaf .halt, .leaf .halt)
def root : ℕ := nodes.idxOf mainT
def kOf (x : ℕ) : ℕ := lay.length - lay.idxOf x
def staticF : T → List Bool → ℕ
  | .leaf l, q => match l with
    | .inc x | .dnz x => q.length + kOf x + 3
    | .brk _ | .cont _ => q.length
    | _ => 0
  | .cons a b, q => max (staticF a (q ++ [false])) (staticF b (q ++ [true]))
  | _, _ => 0
def needT (p : List Bool) : ℕ :=
  match IPT.descend mainT p with
  | (.inc x, q) | (.dnz x, q) => q.length + kOf x + 3
  | (.brk _, q) | (.cont _, q) => q.length
  | _ => 0
def Zv : ℕ := max 2 (IPS.maxZ mainT [])
def prog : Prog := { tbl := tbl, root := root, Z := Zv, kOf := kOf, cells := [] }
partial def bfs (P : Prog) (todo : List Q) (seen : Array Q) : Array Q :=
  match todo with
  | [] => seen
  | q :: rest =>
    let nexts := [false, true].filterMap fun b => match (δ P q b).2.2 with
      | .inl q' => some q' | .inr _ => some (.CONT 1)
    let (seen, add) := nexts.foldl (fun (acc : Array Q × List Q) q' =>
      if acc.1.contains q' then acc else (acc.1.push q', acc.2 ++ [q'])) (seen, [])
    bfs P (rest ++ add) seen
end M

def main : IO Unit := do
  let Fs := M.staticF M.mainT []
  IO.println s!"DAG {M.nodes.length}, Fstat {Fs}, Z {M.Zv}, regs ok {(M.lay.all fun x => x < 26)}"
  let order := M.bfs M.prog [.node M.root] #[.node M.root]
  IO.println s!"body reachable from root: {order.size}"
  -- prefix: F0 = 17 at start (path [] ), F = 17 + 2 cnt; find first step where F >= Fs
  let mut arr : Array ℕ := Array.replicate 27 0
  let mut p : List Bool := []
  let mut cnt := 0
  let mut best := 0
  let mut steps := 0
  let mut found := false
  for _ in [0:5000000] do
    let nd := M.needT p
    if nd > best + 2 * cnt then best := nd - 2 * cnt
    if !found && 17 + 2 * cnt ≥ Fs then
      IO.println s!"F >= Fstat after {steps} steps (cnt {cnt}), path {p}, best so far {best}"
      found := true
    let gr := match IPT.descend M.mainT p with
      | (.dnz x, _) => if arr[x]! = 0 then 0 else 1
      | _ => 0
    let a0 := arr
    match IPT.step M.mainT ⟨p, fun i => a0[i]!⟩ with
    | none => break
    | some (c', _) =>
      arr := (List.range 27).toArray.map c'.r
      p := c'.p; cnt := cnt + gr; steps := steps + 1
    if found && steps > 2000 then break
  IO.println s!"best initial F over scanned prefix {best}, steps {steps}"
