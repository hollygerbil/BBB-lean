import BBB.IPProto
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

def main (args : List String) : IO Unit := do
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
