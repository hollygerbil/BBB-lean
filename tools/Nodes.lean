import BBB.IPSmall
open BBB IPS BP9

/-! Measure DAG node counts of variants of the round program (current: `BP9.ROUND`).
`roundW` rebuilds the round from its parts; replace a part and count `nodesAux`. -/

structure Parts where
  step : St := STEP
  upd : St := UPD
  clrs : St := CLRS
  bodyTail : St := .ifzD 6 (.seq (.clr 4) (.seq (.mv 4 8) (.seq (.dec 5) (.ifz 5 (.clr 7) SK))))
    (.seq (St.mov 5 8) (.ifzD 8 (.seq (.clr 4) (.clr 7)) SK))
  chaini : St := CHAINI
  ft : St := FT
  gha : St := GHA
  ghb : St := GHB

def roundW (p : Parts) : St :=
  let SIMLOOP' := St.rep 17 (.ifz 12 SK p.step)
  let SIM' := St.seq (.ifz 4 SK (.inc 12)) (.seq (.add 17 1) SIMLOOP')
  let BODYM' := St.seq SIM' (.seq (.ifz 12 p.upd SK) (.seq (.inc 11) p.clrs))
  let MLOOP' := St.rep 10 BODYM'
  let GH' := St.seq p.gha (.seq p.ghb (.seq POW (.seq MLOOP' (.seq (.clr 11) (.clr 9)))))
  let BODY' := St.seq GH' p.bodyTail
  let CLOOP' := St.rep 24 (.ifz 7 SK BODY')
  St.seq (.seq p.chaini CLOOP') p.ft

def count (p : Parts) : ℕ :=
  (nodesAux (.cons initT (.cons (IPT.compile SR (roundW p)) endT)) []).length

-- registers: N 0 t 1 prev 2 f 3 x 4 c 5 ph 6 w 7 y 8 B 9 Mc 10 m 11 q 12 L 13 a 14 R 15
-- cnt 16 tc 17 idx 18 dv 19 rr 20 dq 21 e 22 tmp 23 lc 24
def FT1 : St :=
  .seq (.rep 4 (.seq (.inc 21) (.ifz 2 (.inc 17) (.dec 2))))
  (.seq (.mv 17 2) (.seq (.ifzD 17 SK (.inc 3))
  (.seq (.mv 2 21) (.seq (.inc 1) (.seq (.clr 5) (.seq (.clr 6) (.clr 7)))))))
def UPD1 : St := .seq (.mv 17 8) (.seq (.rep 16 (.seq (.inc 8) (.ifz 17 SK (.dec 17)))) (.mv 8 17))

def FT2 : St :=
  .seq (.rep 4 (.seq (.inc 21) (.ifz 2 (.inc 17) (.dec 2))))
  (.seq (.mv 17 2) (.seq (.ifzD 17 SK (.inc 3))
  (.seq (.mv 2 21) (.seq (.inc 1) (.seq (.clr 5) (.dec 7))))))
def BT1 : St := .ifzD 6 (.seq (.clr 4) (.seq (.mv 4 8) (.seq (.dec 5) (.ifz 5 (.dec 7) SK))))
    (.seq (St.mov 5 8) (.ifzD 8 (.seq (.clr 4) (.dec 7)) SK))

def ren (f : ℕ → ℕ) : St → St
  | .inc x => .inc (f x) | .dec x => .dec (f x) | .clr x => .clr (f x) | .nop => .nop
  | .add x y => .add (f x) (f y) | .mv x y => .mv (f x) (f y) | .mv2 x y => .mv2 (f x) (f y)
  | .seq a b => .seq (ren f a) (ren f b) | .rep x b => .rep (f x) (ren f b)
  | .ifz x a b => .ifz (f x) (ren f a) (ren f b) | .ifzD x a b => .ifzD (f x) (ren f a) (ren f b)

def r23 : ℕ → ℕ := fun x => if x = 23 then 21 else x

def countFull (init round : St) : ℕ :=
  (nodesAux (.cons (IPT.compile SR init) (.cons (IPT.compile SR round) endT)) []).length

def needT (T : IPT.T) (L : List ℕ) (p : List Bool) : ℕ :=
  match IPT.descend T p with
  | (.inc x, q) | (.dnz x, q) => q.length + (L.length - L.idxOf x) + 3
  | (.brk _, q) | (.cont _, q) => q.length
  | _ => 0

/-- (min F0, step count until 9 + 2 cnt ≥ FI, cnt there). -/
def scanT (T : IPT.T) (L : List ℕ) (r0 : ℕ → ℕ) (FI : ℕ) : ℕ × ℕ × ℕ := Id.run do
  let mut arr : Array ℕ := (List.range 26).toArray.map r0
  let mut p : List Bool := []
  let mut cnt := 0
  let mut best := 0
  let mut steps := 0
  let mut pre := 0
  let mut preCnt := 0
  for _ in [0:10000000] do
    if p.head? = some true then break
    if pre = 0 ∧ 9 + 2 * cnt ≥ FI then pre := steps; preCnt := cnt
    let nd := needT T L p
    if nd > best + 2 * cnt then best := nd - 2 * cnt
    let gr := match IPT.descend T p with
      | (.dnz x, _) => if arr[x]! = 0 then 0 else 1
      | _ => 0
    let a0 := arr
    match IPT.step T ⟨p, fun i => a0[i]!⟩ with
    | none => break
    | some (c', _) =>
      arr := (List.range 26).toArray.map c'.r
      p := c'.p; cnt := cnt + gr; steps := steps + 1
  return (best, pre, preCnt)

def pathAtStep (T : IPT.T) (r0 : ℕ → ℕ) (k : ℕ) : List Bool := Id.run do
  let mut arr : Array ℕ := (List.range 26).toArray.map r0
  let mut p : List Bool := []
  for _ in [0:k] do
    let a0 := arr
    match IPT.step T ⟨p, fun i => a0[i]!⟩ with
    | none => break
    | some (c', _) => arr := (List.range 26).toArray.map c'.r; p := c'.p
  return p

def staticF (L : List ℕ) : IPT.T → List Bool → ℕ
  | .leaf l, q => match l with
    | .inc x | .dnz x => q.length + (L.length - L.idxOf x) + 3
    | .brk _ | .cont _ => q.length
    | _ => 0
  | .cons a b, q => max (staticF L a (q ++ [false])) (staticF L b (q ++ [true]))
  | _, _ => 0

def permsF : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | f + 1, l => if l = [] then [[]] else l.flatMap fun x => (permsF f (l.erase x)).map (x :: ·)

def main : IO Unit := do
  IO.println s!"BP9 check: {count {}} / {countFull BP7.INIT ROUND}"
  IO.println s!"FT1: {count {ft := FT1}}  FT2: {count {ft := FT2}}"
  IO.println s!"no reg 23: {countFull (ren r23 BP7.INIT) (ren r23 ROUND)}"
  IO.println s!"no reg 23 + FT1: {countFull (ren r23 BP7.INIT) (ren r23 (roundW {ft := FT1}))}"
  let initN := IPT.compile SR (ren r23 BP7.INIT)
  let mainN : IPT.T := .cons initN (.cons (IPT.compile SR (ren r23 (roundW {ft := FT1}))) endT)
  let front := [24, 3, 2, 1, 6, 7, 4, 16, 5, 8, 11, 19, 12, 18, 20, 13, 15, 22, 14, 25]
  for L in [front ++ [21, 9, 0, 17, 10], [24, 3, 2, 1, 6, 7, 4, 16, 5, 8, 11, 19, 12, 18, 20, 13, 15, 22, 14, 21, 25, 9, 0, 17, 10],
      front ++ [9, 0, 21, 17, 10], front ++ [9, 21, 0, 17, 10]] do
    let FI := staticF L initN [false]
    let (b, pre, pc) := scanT mainN L (BP7.r0 0 4 10 2) FI
    IO.println s!"{L.drop 19}: Fmin {staticF L mainN []} FI {FI} F0 {b} prefix {pre} steps cnt {pc}"
  let front' := [24, 3, 2, 1, 6, 7, 4, 16, 5, 8, 11, 19, 12, 18, 20, 13, 15, 22, 14]
  for t in permsF 6 [25, 21, 9, 0, 17, 10] do
    let L := front' ++ t
    let FI := staticF L initN [false]
    let (b, pre, pc) := scanT mainN L (BP7.r0 0 4 10 2) FI
    if b ≤ 9 then IO.println s!"{t}: FI {FI} F0 {b} prefix {pre} cnt {pc} Fmin {staticF L mainN []}"
  let L := [23, 24, 3, 2, 1, 6, 7, 4, 16, 5, 8, 11, 19, 12, 18, 20, 13, 15, 22, 14, 25, 9, 0, 21, 17, 10]
  let FI := staticF L initN [false]
  let (b, pre, pc) := scanT mainN L (BP7.r0 0 4 10 2) FI
  IO.println s!"final lay: FI {FI} Fmin {staticF L mainN []} F0 {b} prefix {pre} cnt {pc} path {pathAtStep mainN (BP7.r0 0 4 10 2) pre}"
