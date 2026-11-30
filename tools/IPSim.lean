import BBB.IPProto2
open BBB BBB.IPP

/-! Test driver for the IP prototype: one round vs `St.sem`, and beeps of the full machine. -/

def lay := BP6.lay

/-- Array interpreter mirroring `St.sem` (function registers blow up in compiled code). -/
partial def semA : St → Array ℕ → Array ℕ
  | .inc x, r => r.set! x (r[x]! + 1)
  | .nop, r => r
  | .dec x, r => r.set! x (r[x]! - 1)
  | .clr x, r => r.set! x 0
  | .add x y, r => r.set! x (r[x]! + r[y]!)
  | .mv x y, r => let v := r[y]!; (r.set! y 0).set! x (r[x]! + v)
  | .mv2 x y, r => let v := r[y]!; (r.set! y 0).set! x (r[x]! + 2 * v)
  | .seq s t, r => semA t (semA s r)
  | .rep x b, r => Id.run do
      let mut r := r
      for _ in [0:r[x]!] do
        r := semA b (r.set! x (r[x]! - 1))
      return r
  | .ifz x s t, r => if r[x]! = 0 then semA s r else semA t r
  | .ifzD x s t, r => if r[x]! = 0 then semA s r else semA t (r.set! x 0)

def arr (r : ℕ → ℕ) : Array ℕ := (List.range 26).toArray.map r
def onLay (a : Array ℕ) : List ℕ := lay.map (a[·]!)

def testR (N t p : ℕ) (fuel : ℕ) : String :=
  let r0 := BP2.canon N t p
  let M := build (T.cons (comp BP5.ROUND) (lf .halt)) lay r0
  let (c, _) := run M fuel 0
  s!"round N={N} t={t} p={p}: halted={c.q.isNone} steps={c.t} ok={c.regs == onLay (semA BP5.ROUND (arr r0))}"

/-- Rounds of the abstract program from `canon N 0 0`: list of flags. -/
def flags (N rounds : ℕ) : List Bool := Id.run do
  let mut r := arr (BP2.canon N 0 0)
  let mut out := []
  for _ in [0:rounds] do
    r := semA BP5.ROUND r
    out := out ++ [decide (0 < r[3]!)]
    r := r.set! 3 0
  return out

def tst (P : St) (r0 : ℕ → ℕ) (fuel : ℕ) : String :=
  let M := build (T.cons (comp P) (lf .halt)) lay r0
  let (c, _) := run M fuel 0
  s!"halted={c.q.isNone} steps={c.t} ok={c.regs == onLay (semA P (arr r0))} q={repr c.q}"

def tst2 (P : St) (r0 : ℕ → ℕ) (fuel g : ℕ) : String :=
  let M := IPP2.build (T.cons (comp P) (lf .halt)) lay r0 g
  let (c, _) := IPP2.run M fuel 0
  s!"halted={c.q.isNone} steps={c.t} ok={c.regs == onLay (semA P (arr r0))}"

/-- Layout with the INIT registers (N, B, Mc, tc, tmp, T) at the end. -/
def lay2 : List ℕ :=
  [24, 18, 4, 14, 21, 22, 8, 12, 13, 15, 1, 2, 3, 5, 7, 6, 11, 19, 20, 16, 0, 23, 17, 10, 9, 25]

/-- Zeros between the path end (last 1 before the file) and the file, at a halt. -/
def gapAt (c : IPP2.Cfg) : ℕ :=
  let tape := (c.L.reverse ++ c.a :: c.R).dropWhile (· = false)
  -- skip marker and path "1", count zeros
  ((tape.drop 2).takeWhile (· = false)).length

def main (args : List String) : IO Unit := do
  if args.headD "" = "full2" then
    let N := (args.getD 1 "1").toNat!
    let fl := flags N 3
    IO.println s!"abstract flags: {fl}"
    let mainT : T := .cons (comp BP7.INIT)
      (.cons (.cons (comp BP5.ROUND) (.cons (lf (.dnz 3)) (lf .beep))) (lf (.cont 1)))
    let M := IPP2.build mainT lay2 (BP7.r0 N 0 0 0) 11
    let (c, bs) := IPP2.run M ((args.getD 2 "20000000000").toNat!) 0
    IO.println s!"full machine (proto 2): beeps at {bs}, steps {c.t}"
    return
  if args.headD "" = "toy2" ∨ args.headD "" = "toy2x" then
    let lay2 := if args.headD "" = "toy2x" then [26, 27] ++ lay2 else lay2
    -- cheap round: c := c + 1; f := 1 every other round (registers 5, 6, flag 3)
    let body : St := .seq (.inc 5) (.ifz 6 (.seq (.inc 6) (.inc 3)) (.dec 6))
    let mainT : T := .cons (comp BP7.INIT)
      (.cons (.cons (comp body) (.cons (lf (.dnz 3)) (lf .beep))) (lf (.cont 1)))
    let M := IPP2.build mainT lay2 (BP7.r0 1 3 14 2) 11
    let (c, bs) := IPP2.run M ((args.getD 1 "2000000000").toNat!) 0
    IO.println s!"toy (proto 2): {bs.size} beeps, steps {c.t}, first {bs.toList.take 8}"
    -- expected: rounds 0, 2, 4, ... beep; check by abstract run
    let mut r := arr (BP7.r0 1 3 14 2)
    r := semA BP7.INIT r
    let mut fl : List Bool := []
    for _ in [0:12] do
      r := semA body r
      fl := fl ++ [decide (0 < r[3]!)]
      r := r.set! 3 0
    IO.println s!"abstract flags (first 12 rounds): {fl}"
    return
  if args.headD "" = "gap" then
    for g in [(args.getD 1 "2").toNat!:(args.getD 2 "16").toNat!] do
      let r0 := BP7.r0 1 3 14 2
      let M := IPP2.build (T.cons (comp BP7.INIT) (lf .halt)) lay2 r0 g
      let (c, _) := IPP2.run M ((args.getD 3 "300000000").toNat!) 0
      let ok := c.regs == lay2.map ((semA BP7.INIT (arr r0))[·]!)
      IO.println s!"g={g}: halted={c.q.isNone} ok={ok} steps={c.t} gap after INIT={gapAt c}"
      (← IO.getStdout).flush
    return
  if args.headD "" = "p2" then
    let g := (args.getD 1 "40").toNat!
    let r0 : ℕ → ℕ := fun i => if i = 4 then 3 else if i = 9 then 2 else if i = 0 then 5 else 0
    let r2 := Function.update (Function.update (BP2.canon 1 0 0) 4 1) 9 8
    for (nm, P, r) in [("inc", St.inc 4, r0), ("dec", .dec 4, r0), ("dec0", .dec 5, r0),
        ("clr", .clr 4, r0), ("add", .add 7 4, r0), ("mv2", .mv2 7 4, r0),
        ("ifz", .ifz 4 (.inc 8) (.inc 7), r0), ("ifz0", .ifz 5 (.inc 8) (.inc 7), r0),
        ("ifzD", .ifzD 4 (.inc 8) (.inc 7), r0), ("nest", .seq (.rep 0 (.rep 4 (.inc 8))) (.dec 8), r0),
        ("BODYM", BP5.BODYM, r2), ("MLOOP64", BP5.MLOOP, Function.update r2 10 64),
        ("GH", BP5.GH, Function.update (BP2.canon 1 0 0) 4 1)] do
      IO.println s!"{nm}: {tst2 P r 100000000 g}"
      (← IO.getStdout).flush
    let N := 1
    for t in [0:(args.getD 2 "3").toNat!] do
      let r0 := BP2.canon N t (if t = 0 then 0 else 1)
      let M := IPP2.build (T.cons (comp BP5.ROUND) (lf .halt)) lay r0 g
      let (c, _) := IPP2.run M 4000000000 0
      IO.println s!"round t={t}: halted={c.q.isNone} steps={c.t} ok={c.regs == onLay (semA BP5.ROUND (arr r0))}"
      (← IO.getStdout).flush
    return
  if args.headD "" = "pieces" then
    let r1 := Function.update (BP2.canon 1 0 0) 4 1
    let r2 := Function.update r1 9 8
    for (nm, P, r) in ([6,64].map fun k => (s!"MLOOP{k}", BP5.MLOOP, Function.update r2 10 k)) do
      IO.println s!"{nm}: {tst P r 30000000}"
      (← IO.getStdout).flush
    return
  let N := (args.headD "1").toNat!
  let R := (args.getD 1 "4").toNat!
  for t in [0:R] do
    IO.println (testR N t (if t = 0 then 0 else 1) 2000000000)
  let fl := flags N R
  IO.println s!"abstract flags: {fl}"
  -- full machine: n = N, a = b = e = 0, so N is unchanged by INIT
  let mainT : T := .cons (comp BP7.INIT)
    (.cons (.cons (comp BP5.ROUND) (.cons (lf (.dnz 3)) (lf .beep))) (lf (.cont 1)))
  let M := build mainT lay (BP7.r0 N 0 0 0)
  let (c, bs) := run M ((args.getD 2 "600000000").toNat!) 0
  IO.println s!"full machine: beeps at {bs} (expected {fl.count true}), steps {c.t}"
