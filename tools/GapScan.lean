import BBB.IPSmall
open BBB IPS

def need (L : List ℕ) (p : List Bool) : ℕ :=
  match IPT.descend mainT p with
  | (.inc x, q) | (.dnz x, q) => q.length + (L.length - L.idxOf x) + 3
  | (.brk _, q) | (.cont _, q) => q.length
  | _ => 0

/-- Minimal F0 for INIT: max over steps of need - 2·(nonzero dnz before). -/
def scan (L : List ℕ) (n a b e : ℕ) (fuel : ℕ) : ℕ × ℕ := Id.run do
  let mut arr : Array ℕ := (List.range 26).toArray.map (BP7.r0 n a b e)
  let mut p : List Bool := []
  let mut cnt := 0
  let mut best := 0
  for _ in [0:fuel] do
    if p.head? = some true then break
    let nd := need L p
    if nd > best + 2 * cnt then best := nd - 2 * cnt
    let gr := match IPT.descend mainT p with
      | (.dnz x, _) => if arr[x]! = 0 then 0 else 1
      | _ => 0
    let a0 := arr
    match IPT.step mainT ⟨p, fun i => a0[i]!⟩ with
    | none => break
    | some (c', _) =>
      arr := (List.range 26).toArray.map c'.r
      p := c'.p
      cnt := cnt + gr
  return (best, cnt)

def permsF : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | f + 1, l => if l = [] then [[]] else l.flatMap fun x => (permsF f (l.erase x)).map (x :: ·)

def perms (l : List ℕ) : List (List ℕ) := permsF l.length l

def trace (L : List ℕ) (n a b e : ℕ) (k : ℕ) : List String := Id.run do
  let mut arr : Array ℕ := (List.range 26).toArray.map (BP7.r0 n a b e)
  let mut p : List Bool := []
  let mut cnt := 0
  let mut out := []
  for i in [0:k] do
    let d := IPT.descend mainT p
    out := out ++ [s!"{i}: p={p} leaf={repr d.1} |q|={d.2.length} need={need L p} F={9 + 2*cnt}"]
    let gr := match d with
      | (.dnz x, _) => if arr[x]! = 0 then 0 else 1
      | _ => 0
    let a0 := arr
    match IPT.step mainT ⟨p, fun i => a0[i]!⟩ with
    | none => break
    | some (c', _) =>
      arr := (List.range 26).toArray.map c'.r
      p := c'.p
      cnt := cnt + gr
  return out

/-- Static FI for INIT leaves under layout L. -/
def staticFI (L : List ℕ) : ℕ :=
  let rec go : IPT.T → List Bool → ℕ
    | .leaf l, q => match l with
      | .inc x | .dnz x => q.length + (L.length - L.idxOf x) + 3
      | .brk _ | .cont _ => q.length
      | _ => 0
    | .cons a b, q => max (go a (q ++ [false])) (go b (q ++ [true]))
    | _, _ => 0
  go initT [false]

def main (args : List String) : IO Unit := do
  let a := (args.getD 0 "9").toNat!
  let b := (args.getD 1 "7").toNat!
  let e := (args.getD 2 "2").toNat!
  if args.getD 4 "" = "trace" then
    let L := [24, 3, 2, 1, 6, 7, 4, 16, 5, 8, 11, 19, 12, 18, 20, 13, 15, 22, 21, 14, 25, 9, 0, 23, 17, 10]
    IO.println s!"static FI {staticFI L}"
    for s in trace L 0 a b e 30 do IO.println s
    return
  let tailR := ((args.getD 3 "23,17,9,0,25,10").splitOn ",").map String.toNat!
  let front := lay.filter (· ∉ tailR)
  let (b0, _) := scan lay 0 a b e 10000000
  IO.println s!"current lay: F0 = {b0}"
  let mut best := 1000
  for t in perms tailR do
    let (f, _) := scan (front ++ t) 0 a b e 10000000
    if f < best then
      best := f
      IO.println s!"tail {t}: F0 = {f}"
