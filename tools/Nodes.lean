import BBB.IPSmall
import BBB.V3Prog
open BBB IPS BP10

/-! Measure DAG node counts of variants of the round program (current: `BP10.ROUND`).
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
  updElse : St := SK
  sim0 : St := .ifz 4 SK (.inc 12)

def roundW (p : Parts) : St :=
  let SIMLOOP' := St.rep 17 (.ifz 12 SK p.step)
  let SIM' := St.seq p.sim0 (.seq (.add 17 1) SIMLOOP')
  let BODYM' := St.seq SIM' (.seq (.ifz 12 p.upd p.updElse) (.seq (.inc 11) p.clrs))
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
  | (.brk _, q) | (.cont _, q) | (.beep, q) => q.length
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

def count10 (p : Parts) : ℕ :=
  (nodesAux (.cons initT (.cons (IPT.compile SR (roundW p)) endT)) []).length

-- y := max y cnt with mv
def UPD2 : St := .seq (.mv 17 8) (.seq (.rep 16 (.seq (.inc 8) (.ifz 17 SK (.dec 17)))) (.mv 8 17))
-- clear cnt/q only when not halted
def CLRS2 : St := .seq (.clr 13) (.seq (.clr 14) (.clr 15))
-- BODYM variant handled via upd: ifz q UPD (clr q; clr cnt)
def mainX : IO Unit := do
  IO.println s!"BP10: {count10 {}}"
  IO.println s!"UPD2: {count10 {upd := UPD2}}"
def mainOld : IO Unit := do
  IO.println s!"BP10: {count10 {}}"
  IO.println s!"UPD2: {count10 {upd := UPD2}}"
  IO.println s!"CLRS2 (+clr q, cnt in else): {count10 {clrs := CLRS2, updElse := .seq (.clr 12) (.clr 16)}}"
  IO.println s!"sim0 = inc q: {count10 {sim0 := .inc 12}}"
  IO.println s!"FT w/o clr ph: {count10 {ft := .seq (.rep 4 (.seq (.inc 21) (.ifz 2 (.inc 17) (.dec 2)))) (.seq (.mv 17 2) (.seq (.ifzD 17 SK (.inc 3)) (.seq (.mv 2 21) (.seq (.inc 1) (.seq (.clr 5) (.clr 7))))))}}"
/-! Marginal DAG cost of each part of the round (part replaced by `nop`). -/

def full : ℕ := countFull INIT ROUND
def without (p : Parts) : ℕ := full - countFull INIT (roundW p)

def standalone (s : St) : ℕ := (nodesAux (IPT.compile SR s) []).length

def mainMeasure : IO Unit := do
  IO.println s!"total DAG (INIT+ROUND+end): {full}"
  IO.println s!"INIT alone: {standalone INIT}, ROUND alone: {standalone ROUND}"
  IO.println s!"STEP: -{without {step := .nop}}  (alone {standalone STEP})"
  IO.println s!"  PRE alone {standalone PRE}, DIG alone {standalone DIG}, DEC alone {standalone DEC}, MOVE alone {standalone MOVE}"
  IO.println s!"UPD: -{without {upd := .nop}}"
  IO.println s!"CLRS: -{without {clrs := .nop}}"
  IO.println s!"bodyTail: -{without {bodyTail := .nop}}"
  IO.println s!"CHAINI: -{without {chaini := .nop}}"
  IO.println s!"FT: -{without {ft := .nop}}"
  IO.println s!"GHA: -{without {gha := .nop}}, GHB: -{without {ghb := .nop}}"
  IO.println s!"POW alone {standalone POW}"

/-! ## BP11 prototype: beep = some queried machine halts at exactly step t. -/
namespace P11
open St
-- regs: N0 t1 f3 x4 c5 y8 B9 Mc10 m11 q12 L13 a14 R15 cnt16 tc17 idx18 dv19 rr20 dq21 e22
def LASTSTEP : St := .ifz 12 SK (.seq STEP (.ifz 12 (.ifz 3 (.inc 3) SK) SK))
def SIM : St := .seq (.ifz 4 SK (.inc 12)) (.seq (.add 17 1) (.seq (.dec 17)
  (.seq (.rep 17 (.ifz 12 SK STEP)) LASTSTEP)))
def BODYM : St := .seq SIM (.seq (.ifz 12 UPD SK) (.seq (.inc 11) CLRS))
def GH : St := .seq GHA (.seq GHB (.seq POW (.seq (.rep 10 BODYM) (.seq (.clr 11) (.clr 9)))))
def CHAIN : St := .seq (.add 4 0) (.seq GH (.seq (.mv 5 8)
  (.seq (.rep 5 (.seq GH (.seq (.clr 4) (.mv 4 8)))) (.clr 4))))
def ROUND : St := .seq CHAIN (.inc 1)
def GHs : St := .ifz 8 GH SK
def CHAINs : St := .seq (.add 4 0) (.seq GHs (.seq (.mv 5 8)
  (.seq (.rep 5 (.seq GHs (.seq (.clr 4) (.mv 4 8)))) (.clr 4))))
def ROUNDs : St := .seq CHAINs (.inc 1)
def regsOf : St → List ℕ
  | .inc x | .dec x | .clr x => [x] | .nop => []
  | .add x y | .mv x y | .mv2 x y => [x, y]
  | .seq a b => regsOf a ++ regsOf b | .rep x b => x :: regsOf b
  | .ifz x a b | .ifzD x a b => x :: (regsOf a ++ regsOf b)
end P11

def mainP11 : IO Unit := do
  IO.println s!"BP10 full DAG: {countFull INIT ROUND}, regs {(P11.regsOf (.seq INIT ROUND)).dedup.length}"
  IO.println s!"P11  full DAG: {countFull INIT P11.ROUND}, regs {(P11.regsOf (.seq INIT P11.ROUND)).dedup.length}"
  IO.println s!"P11s full DAG: {countFull INIT P11.ROUNDs}"
  IO.println s!"GH alone {standalone P11.GH}, SIM alone {standalone P11.SIM}, STEP alone {standalone STEP}"

/-! ## STEP variants (q holds 2·state) -/
namespace S2
open St
def PRE : St := .seq (.inc 16) (.seq (.add 19 11) (.seq (.mv 18 12) (.seq (.mv 18 14)
  (.dec 18))))
def DEC : St := .seq (.clr 19) (.rep 20 (.ifzD 22 (.inc 22) (.ifzD 18 (.inc 18)
  (.seq (.inc 12) (.inc 12)))))
def STEP : St := .seq PRE (.seq DIG (.seq DEC MOVE))
-- orientation register 23: o; swap when dir ≠ o
def FLIP : St := .seq SWAP (.ifzD 23 SK (.inc 23))
def MOVEo : St := .seq (.ifzD 18 (.ifz 23 SK FLIP) (.ifz 23 FLIP SK)) LEFT
def STEPo : St := .seq PRE (.seq DIG (.seq DEC MOVEo))
end S2

def mainS2 : IO Unit := do
  IO.println s!"STEP {standalone STEP}  S2.STEP {standalone S2.STEP}"
  IO.println s!"PRE {standalone PRE} S2.PRE {standalone S2.PRE}  DEC {standalone DEC} S2.DEC {standalone S2.DEC}"
  IO.println s!"MOVEo {standalone S2.MOVEo} STEPo {standalone S2.STEPo}"
  IO.println s!"MOVE {standalone MOVE} LEFT {standalone LEFT} SWAP {standalone SWAP} DIG {standalone DIG}"

/-! ## P12 = P11s round with S2.STEP (q holds 2·state); tests against Gh -/
namespace P12
open St
def SIM : St := .seq (.ifz 4 SK (.seq (.inc 12) (.inc 12))) (.seq (.add 17 1) (.seq (.dec 17)
  (.seq (.rep 17 (.ifz 12 SK S2.STEP)) (.ifz 12 SK (.seq S2.STEP (.ifz 12 (.ifz 3 (.inc 3) SK) SK))))))
def BODYM : St := .seq SIM (.seq (.ifz 12 UPD SK) (.seq (.inc 11) CLRS))
def GH : St := .seq GHA (.seq GHB (.seq POW (.seq (.rep 10 BODYM) (.seq (.clr 11) (.clr 9)))))
def GHs : St := .ifz 8 GH SK
def CHAIN : St := .seq (.add 4 0) (.seq GHs (.seq (.mv 5 8)
  (.seq (.rep 5 (.seq GHs (.seq (.clr 4) (.mv 4 8)))) (.clr 4))))
def ROUND : St := .seq CHAIN (.inc 1)
end P12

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

def z : Array ℕ := Array.replicate 26 0

/-- reference: (max runtime ≤ tt, some machine halts at exactly tt), tt = max t 1. -/
def refGH (t k : ℕ) : ℕ × Bool := Id.run do
  let tt := max t 1
  let mut y := 0
  let mut f := false
  for m in [0:BBB.Bk k ^ (2 * k)] do
    let s1 := (BBB.Gh.sstep k m)^[tt - 1] (BBB.Gh.sinit k)
    let s2 := BBB.Gh.sstep k m s1
    if s2.q = 0 then y := max y s2.cnt
    if s1.q ≠ 0 ∧ s2.q = 0 then f := true
  return (y, f)

def lcg (x : ℕ) : ℕ := (x * 1103515245 + 12345) % 2147483648

def mainP12 : IO Unit := do
  IO.println s!"P12 full DAG: {countFull INIT P12.ROUND}, regs {(P11.regsOf (.seq INIT P12.ROUND)).dedup.length}"
  let mut seed := 7
  let mut bad := 0
  for _ in [0:3000] do
    seed := lcg seed; let k := seed % 4 + 1
    seed := lcg seed; let m := seed % (BBB.Bk k ^ (2 * k))
    seed := lcg seed; let q := seed % k + 1
    seed := lcg seed; let L := seed % 64
    seed := lcg seed; let R := seed % 64
    seed := lcg seed; let a := seed % 2
    let s : BBB.Gh.SS := ⟨q, L, a, R, 5⟩
    let r := ((((((z.set! 9 (BBB.Bk k)).set! 11 m).set! 12 (2*q)).set! 13 L).set! 15 R).set! 14 a).set! 16 5
    let r' := semA S2.STEP r
    let s' := BBB.Gh.sstep k m s
    let ok := r'[12]! = 2 * s'.q ∧ r'[13]! = s'.L ∧ r'[14]! = s'.a ∧ r'[15]! = s'.R ∧ r'[16]! = s'.cnt
      ∧ (List.range 26).all (fun i => i ∈ [9,11,12,13,14,15,16] ∨ r'[i]! = 0)
    if !ok then bad := bad + 1
  IO.println s!"STEP mismatches: {bad}"
  for k in [1:3] do
    for t in [0:9] do
      let r := ((z.set! 4 k).set! 1 t)
      let r' := semA P12.GH r
      let (y, f) := refGH t k
      let clean := (List.range 26).all (fun i => i ∈ [1,3,4,8] ∨ r'[i]! = 0)
      IO.println s!"k={k} t={t}: y={r'[8]!} ref={y}  f={r'[3]!} ref={f}  clean={clean}"

/-! ## CT: cyclic-tag guest in St (prototype). Registers:
 0 x, 1 t, 2 y, 3 f, 4 m, 5 Mc, 6 A, 7 G, 8 D, 9 P, 10 b, 11 ph, 12 I, 13 H, 14 cnt, 15 tc,
 16 h, 17 r, 18 tmp. Code m: first appendant = initial data, then the program; symbol = bits
 `0 c`, appendant end = bit `1` (low bits first); A = 0 inside an appendant reads as zeros. -/
namespace CT
open St
def half' (u : ℕ) : St := .seq (half u 16 17) (.mv u 16)
def SYM : St := .seq (half' 6) (.ifz 10 (.clr 17)
  (.seq (.ifzD 17 SK (.add 8 9)) (dbl 9 18)))
def ENDAPP : St := .seq (.clr 11) (.ifzD 12 SK (.add 7 6))
def APP : St := .seq (half' 6) (.ifzD 17 SYM ENDAPP)
def START : St := .seq (.dec 9) (.ifz 9 (.seq (.inc 13) (.ifz 15 (.inc 3) SK))
  (.seq (.inc 9) (.seq (half' 8) (.seq (.clr 10) (.seq (.mv 10 17) (.seq (half' 9) (.seq (.clr 17)
  (.seq (.inc 11) (.ifz 6 (.add 6 7) SK)))))))))
def MICRO : St := .seq (.inc 14) (.ifz 11 START APP)
def UPD : St := .seq (.add 15 2) (.seq (.rep 14 (.ifz 15 (.inc 2) (.dec 15))) (.clr 15))
def RUN : St := .seq (.add 6 4) (.seq (.inc 9) (.seq (.inc 10) (.seq (.inc 11) (.seq (.inc 12)
  (.seq (.add 15 1) (.seq (.rep 15 (.ifz 13 MICRO SK))
  (.seq (.ifz 13 SK UPD) (.seq (.clr 6) (.seq (.clr 7) (.seq (.clr 8) (.seq (.clr 9)
  (.seq (.clr 10) (.seq (.clr 11) (.seq (.clr 12) (.seq (.clr 13) (.clr 14))))))))))))))))
def GH : St := .seq (.inc 5) (.seq (.add 15 0) (.seq (.rep 15 (dbl 5 18))
  (.seq (.rep 5 (.seq RUN (.inc 4))) (.clr 4))))

/-- Reference: microstep semantics on lists. Returns (halted?, microsteps used). -/
def bitsOf : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: bitsOf ((n + 1) / 2)
termination_by n => n
decreasing_by omega

def refRun (m t : ℕ) : Option ℕ := Id.run do
  -- stream A over bits (then zeros); G = bits after the first appendant
  let mut A : List Bool := bitsOf m
  let mut G : List Bool := []
  let mut D : List Bool := []
  let mut b := true
  let mut ph := 1
  let mut I := true
  let mut cnt := 0
  for _ in [0:t] do
    cnt := cnt + 1
    if ph = 0 then
      match D with
      | [] => return some cnt
      | x :: rest =>
        D := rest; b := x; ph := 1
        if A.all (· == false) then A := G
    else
      let f := A.headD false; A := A.tail
      if f then
        ph := 0
        if I then G := A; I := false
      else
        let c := A.headD false; A := A.tail
        if b then D := D ++ [c]
  return none

def refGH (x t : ℕ) : ℕ × Bool := Id.run do
  let mut y := 0
  let mut f := false
  for m in [0:2 ^ x] do
    match refRun m t with
    | some r => y := max y r; if r = t then f := true
    | none => pure ()
  return (y, f)
end CT

def mainCT1 : IO Unit := do
  IO.println s!"CT.GH nodes {standalone CT.GH}, RUN {standalone CT.RUN}, MICRO {standalone CT.MICRO}, regs {(P11.regsOf CT.GH).dedup.length}"
  IO.println s!"P12.GH nodes {standalone P12.GH}"
  let mut bad := 0
  for x in [0:7] do
    for t in [1:12] do
      let r' := semA CT.GH ((z.set! 0 x).set! 1 t)
      let (y, f) := CT.refGH x t
      let clean := (List.range 26).all (fun i => i ∈ [0,1,2,3] ∨ r'[i]! = 0)
      if !(r'[2]! = y ∧ (r'[3]! ≠ 0) = f ∧ clean) then
        bad := bad + 1
        IO.println s!"x={x} t={t}: y={r'[2]!} ref={y} f={r'[3]!} ref={f} clean={clean}"
  IO.println s!"GH mismatches: {bad}"

/-! ## CT2: slack Y' = min remaining fuel at halt; no H/cnt; shared halving of A. -/
namespace CT2
open St
def half' (u : ℕ) : St := .seq (half u 16 17) (.mv u 16)
def HALFA : St := .ifz 16 (half' 6) SK
def SYM : St := .seq HALFA (.ifz 10 (.clr 17) (.seq (.ifzD 17 SK (.add 8 9)) (dbl 9 18)))
def ENDAPP : St := .seq (.clr 11) (.ifzD 12 SK (.add 7 6))
def APP : St := .seq HALFA (.ifzD 17 SYM ENDAPP)
def HALT : St := .seq (.mv 18 2) (.seq (.rep 15 (.ifz 18 SK (.seq (.dec 18) (.inc 2)))) (.seq (.clr 18)
  (.seq (.clr 6) (.seq (.clr 10) (.inc 11)))))
def START : St := .seq (.dec 9) (.ifz 9 HALT
  (.seq (.inc 9) (.seq (half' 8) (.seq (.clr 10) (.seq (.mv 10 17) (.seq (half' 9) (.seq (.clr 17)
  (.seq (.inc 11) (.ifz 6 (.add 6 7) SK)))))))))
def MICRO : St := .ifz 11 START APP
def RUN : St := .seq (.add 6 4) (.seq (.inc 9) (.seq (.inc 10) (.seq (.inc 11) (.seq (.inc 12)
  (.seq (.add 15 1) (.seq (.rep 15 MICRO)
  (.seq (.clr 6) (.seq (.clr 7) (.seq (.clr 8) (.seq (.clr 9)
  (.seq (.clr 10) (.seq (.clr 11) (.clr 12)))))))))))))
def GH : St := .seq (.add 2 1) (.seq (.inc 5) (.seq (.add 15 0) (.seq (.rep 15 (dbl 5 18))
  (.seq (.rep 5 (.seq RUN (.inc 4))) (.seq (.clr 4) (.seq (.ifz 2 (.inc 3) SK)
  (.seq (.mv 18 2) (.seq (.add 2 1) (.rep 18 (.dec 2))))))))))
end CT2

def mainCT2 : IO Unit := do
  IO.println s!"CT2.GH nodes {standalone CT2.GH}, RUN {standalone CT2.RUN}, MICRO {standalone CT2.MICRO}, START {standalone CT2.START}, APP {standalone CT2.APP}, regs {(P11.regsOf CT2.GH).dedup.length}"
  let mut bad := 0
  for x in [0:7] do
    for t in [1:12] do
      let r' := semA CT2.GH ((z.set! 0 x).set! 1 t)
      let (y, f) := CT.refGH x t
      let clean := (List.range 26).all (fun i => i ∈ [0,1,2,3] ∨ r'[i]! = 0)
      if !(r'[2]! = y ∧ (r'[3]! ≠ 0) = f ∧ clean) then
        bad := bad + 1
        IO.println s!"x={x} t={t}: y={r'[2]!} ref={y} f={r'[3]!} ref={f} clean={clean}"
  IO.println s!"GH mismatches: {bad}"

/-! ## RCT: full round with the cyclic-tag GH (prototype).
 x0 = 4; G2 = g' twice; x := G2 x twice (start value); c := G2 x; repeat c: x := G2 x.
 Extra registers: 19 two (loop of 2), 20 c. flag f (3) kept <= 1. -/
namespace RCT
open St
def GHs : St := .ifz 2 (.seq CT2.GH (.ifz 3 SK (.seq (.clr 3) (.inc 3)))) SK
def STEPX : St := .seq GHs (.seq (.clr 0) (.mv 0 2))
def G2 : St := .seq (.inc 19) (.seq (.inc 19) (.rep 19 STEPX))
def ROUND : St := .seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq (.inc 21) (.seq (.inc 21) (.seq (.rep 21 G2)
  (.seq G2 (.seq (.mv 20 0) (.seq (.add 0 20) (.seq (.rep 20 G2) (.seq (.clr 0) (.inc 1))))))))))))
end RCT

def mainRCT : IO Unit := do
  let n := countFull .nop RCT.ROUND
  let rg := (P11.regsOf RCT.ROUND).dedup.length
  IO.println s!"RCT full DAG {n}, regs {rg}; estimate total = {n} + 2*{rg} + ~38 framework + ~10 writer + 2 = {n + 2*rg + 38 + 10 + 2}"
  IO.println s!"P12 full DAG {countFull INIT P12.ROUND}"

/-! ## CT3: no G/I (wrap to the code itself; first appendant = initial data), codes enumerated
 by the counter Mc itself (descending), no m register. Regs: 0 x, 1 t, 2 Y'/y, 3 f, 5 Mc, 6 A,
 8 D, 9 P, 10 b, 11 ph, 15 tc, 16 h, 17 r, 18 tmp. -/
namespace CT3
open St
def half' (u : ℕ) : St := .seq (half u 16 17) (.mv u 16)
def HALFA : St := .ifz 16 (half' 6) SK
def SYM : St := .seq HALFA (.ifz 10 (.clr 17) (.seq (.ifzD 17 SK (.add 8 9)) (dbl 9 18)))
def APP : St := .seq HALFA (.ifzD 17 SYM (.clr 11))
def HALT : St := .seq (.mv 18 2) (.seq (.rep 15 (.ifz 18 SK (.seq (.dec 18) (.inc 2))))
  (.seq (.clr 18) (.seq (.clr 6) (.seq (.clr 10) (.inc 11)))))
def START : St := .seq (.dec 9) (.ifz 9 HALT
  (.seq (.inc 9) (.seq (half' 8) (.seq (.clr 10) (.seq (.mv 10 17) (.seq (half' 9)
  (.seq (.inc 11) (.ifz 6 (.add 6 5) SK))))))))
def MICRO : St := .ifz 11 START APP
def RUN : St := .seq (.add 6 5) (.seq (.inc 9) (.seq (.inc 10) (.seq (.inc 11)
  (.seq (.add 15 1) (.seq (.rep 15 MICRO)
  (.seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.seq (.clr 10) (.clr 11))))))))))
def GH : St := .seq (.add 2 1) (.seq (.inc 5) (.seq (.add 15 0) (.seq (.rep 15 (dbl 5 18))
  (.seq (.rep 5 RUN) (.seq (.ifz 2 (.ifz 3 (.inc 3) SK) SK)
  (.seq (.mv 18 2) (.seq (.add 2 1) (.rep 18 (.dec 2)))))))))

def bitsOf : ℕ → List Bool := CT.bitsOf
def refRun (m t : ℕ) : Option ℕ := Id.run do
  let mut A : List Bool := bitsOf m
  let mut D : List Bool := []
  let mut b := true
  let mut ph := 1
  let mut cnt := 0
  for _ in [0:t] do
    cnt := cnt + 1
    if ph = 0 then
      match D with
      | [] => return some cnt
      | x :: rest =>
        D := rest; b := x; ph := 1
        if A.all (· == false) then A := bitsOf m
    else
      let f := A.headD false; A := A.tail
      if f then ph := 0
      else
        let c := A.headD false; A := A.tail
        if b then D := D ++ [c]
  return none
def refGH (x t : ℕ) : ℕ × Bool := Id.run do
  let mut y := 0
  let mut f := false
  for m in [0:2 ^ x] do
    match refRun m t with
    | some r => y := max y r; if r = t then f := true
    | none => pure ()
  return (y, f)
end CT3

def mainCT3 : IO Unit := do
  IO.println s!"CT3.GH nodes {standalone CT3.GH}, RUN {standalone CT3.RUN}, regs {(P11.regsOf CT3.GH).dedup.length}  (CT2.GH {standalone CT2.GH})"
  let mut bad := 0
  for x in [0:8] do
    for t in [1:13] do
      let r' := semA CT3.GH ((z.set! 0 x).set! 1 t)
      let (y, f) := CT3.refGH x t
      let clean := (List.range 26).all (fun i => i ∈ [0,1,2,3] ∨ r'[i]! = 0)
      if !(r'[2]! = y ∧ (r'[3]! ≠ 0) = f ∧ clean) then
        bad := bad + 1
        if bad < 6 then IO.println s!"x={x} t={t}: y={r'[2]!} ref={y} f={r'[3]!} ref={f} clean={clean}"
  IO.println s!"GH mismatches: {bad}"

/-! ## R3: round with CT3. x := 4; repeat 4: x := g' x; c := x; repeat c: (x := g' x) twice.
 Regs: 0 x, 1 t, 2 y, 3 f, 20 c. -/
namespace R3
open St
def GHs : St := .ifz 2 CT3.GH SK
def STEPX : St := .seq GHs (.seq (.clr 0) (.mv 0 2))
def ROUND : St := .seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq (.inc 20) (.seq (.inc 20) (.seq (.inc 20) (.seq (.inc 20)
  (.seq (.rep 20 STEPX) (.seq (.add 20 0)
  (.seq (.rep 20 (.seq STEPX STEPX))
  (.seq (.clr 0) (.inc 1))))))))))))
def ref (t : ℕ) : Bool := Id.run do
  let mut f := false
  let mut x := 4
  let step := fun (x : ℕ) => CT3.refGH x t
  for _ in [0:4] do
    let (y, g) := step x; x := y; f := f || g
  let c := x
  for _ in [0:c] do
    for _ in [0:2] do
      let (y, g) := step x; x := y; f := f || g
  return f
end R3

def mainR3 : IO Unit := do
  let n := countFull .nop R3.ROUND
  let rg := (P11.regsOf R3.ROUND).dedup.length
  IO.println s!"R3 full DAG {n}, regs {rg} (+1 add temp); est. total = {n} + 2*{rg+1} + 38 + 10 + 2 = {n + 2*(rg+1) + 38 + 10 + 2}"
  let mut bad := 0
  for t in [1:11] do
    let r' := semA R3.ROUND (z.set! 1 t)
    let fl : Bool := r'[3]! != 0
    let clean := (List.range 26).all (fun i => i ∈ [1,3] ∨ r'[i]! = 0)
    let ok : Bool := fl == R3.ref t && clean && r'[1]! == t + 1
    if !ok then bad := bad + 1
    IO.println s!"t={t}: flag={fl} ref={R3.ref t} clean={clean} ok={ok}"
  IO.println s!"round mismatches: {bad}"

/-! ## R4: x := 4; twice: (c := x; repeat c: x := g'(g'(x))); f cleared at round start, may exceed 1.
 GH flag without the f <= 1 guard. -/
namespace R4
open St
def GH : St := .seq (.add 2 1) (.seq (.inc 5) (.seq (.add 15 0) (.seq (.rep 15 (dbl 5 18))
  (.seq (.rep 5 CT3.RUN) (.seq (.ifz 2 (.inc 3) SK)
  (.seq (.mv 18 2) (.seq (.add 2 1) (.rep 18 (.dec 2)))))))))
def GHs : St := .ifz 2 GH SK
def STEPX : St := .seq GHs (.seq (.clr 0) (.mv 0 2))
def ROUND : St := .seq (.clr 3) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 19) (.seq (.inc 19) (.seq (.rep 19 (.seq (.add 20 0) (.rep 20 (.seq STEPX STEPX)))) (.seq (.clr 0) (.inc 1)))))))))
def ref (t : ℕ) : Bool := Id.run do
  let mut f := false
  let mut x := 4
  for _ in [0:2] do
    let c := x
    for _ in [0:c] do
      for _ in [0:2] do
        let (y, g) := CT3.refGH x t; x := y; f := f || g
  return f
end R4

def mainR4 : IO Unit := do
  let n := countFull .nop R4.ROUND
  let rg := (P11.regsOf R4.ROUND).dedup.length
  IO.println s!"R4 full DAG {n}, regs {rg} (+1 add temp); est. total = {n + 2*(rg+1) + 38 + 10 + 2}"
  let mut bad := 0
  for t in [1:10] do
    let r' := semA R4.ROUND ((z.set! 1 t).set! 3 5)
    let fl : Bool := r'[3]! != 0
    let clean := (List.range 26).all (fun i => i ∈ [1,3] ∨ r'[i]! = 0)
    let ok : Bool := fl == R4.ref t && clean && r'[1]! == t + 1
    if !ok then bad := bad + 1
    IO.println s!"t={t}: flag={fl} ref={R4.ref t} ok={ok}"
  IO.println s!"round mismatches: {bad}"

/-! ## R5: GH leaves the slack Y' in reg 2; STEPX does x := t - Y' directly. -/
namespace R5
open St
def GH : St := .seq (.add 2 1) (.seq (.inc 5) (.seq (.add 15 0) (.seq (.rep 15 (dbl 5 18))
  (.seq (.rep 5 CT3.RUN) (.ifz 2 (.inc 3) SK)))))
def STEPX : St := .seq (.ifz 2 GH SK) (.seq (.clr 0) (.seq (.add 0 1) (.rep 2 (.dec 0))))
def ROUND : St := .seq (.clr 3) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 19) (.seq (.inc 19) (.seq (.rep 19 (.seq (.add 20 0) (.rep 20 (.seq STEPX STEPX)))) (.seq (.clr 0) (.inc 1)))))))))
end R5

def mainR5 : IO Unit := do
  let n := countFull .nop R5.ROUND
  let rg := (P11.regsOf R5.ROUND).dedup.length
  IO.println s!"R5 full DAG {n}, regs {rg} (+1 add temp); est. total = {n + 2*(rg+1) + 38 + 10 + 2}"
  let mut bad := 0
  for t in [1:10] do
    let r' := semA R5.ROUND ((z.set! 1 t).set! 3 5)
    let fl : Bool := r'[3]! != 0
    let clean := (List.range 26).all (fun i => i ∈ [1,3] ∨ r'[i]! = 0)
    let ok : Bool := fl == R4.ref t && clean && r'[1]! == t + 1
    if !ok then bad := bad + 1
  IO.println s!"round mismatches (t=1..9): {bad}"

/-! ## CT4/R6: register sharing. tmp(18) -> h(16) (zero outside halving); D's front bit goes
 straight into b (half 8 16 10); outer "twice" loop unrolled through a shared wrapper on c = 0.
 Regs: 0 x, 1 t, 2 Y', 3 f, 5 Mc, 6 A, 8 D, 9 P, 10 b, 11 ph, 15 tc, 16 h, 17 r, 20 c. -/
namespace CT4
open St
def half' (u : ℕ) : St := .seq (half u 16 17) (.mv u 16)
def HALFA : St := .ifz 16 (half' 6) SK
def SYM : St := .seq HALFA (.ifz 10 (.clr 17) (.seq (.ifzD 17 SK (.add 8 9)) (dbl 9 16)))
def APP : St := .seq HALFA (.ifzD 17 SYM (.clr 11))
def HALT : St := .seq (.mv 16 2) (.seq (.rep 15 (.ifz 16 SK (.seq (.dec 16) (.inc 2))))
  (.seq (.clr 16) (.seq (.clr 6) (.seq (.clr 10) (.inc 11)))))
def START : St := .seq (.dec 9) (.ifz 9 HALT
  (.seq (.inc 9) (.seq (.clr 10) (.seq (half 8 16 10) (.seq (.mv 8 16) (.seq (half' 9)
  (.seq (.inc 11) (.ifz 6 (.add 6 5) SK))))))))
def MICRO : St := .ifz 11 START APP
def RUN : St := .seq (.add 6 5) (.seq (.inc 9) (.seq (.inc 10) (.seq (.inc 11)
  (.seq (.add 15 1) (.seq (.rep 15 MICRO)
  (.seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.seq (.clr 10) (.clr 11))))))))))
def GH : St := .seq (.add 2 1) (.seq (.inc 5) (.seq (.add 15 0) (.seq (.rep 15 (dbl 5 16))
  (.seq (.rep 5 RUN) (.seq (.ifz 2 (.inc 3) SK)
  (.seq (.mv 16 2) (.seq (.add 2 1) (.rep 16 (.dec 2)))))))))
def STEPX : St := .seq (.ifz 2 GH SK) (.seq (.clr 0) (.mv 0 2))
def PASS : St := .ifz 20 (.seq (.add 20 0) (.rep 20 (.seq STEPX STEPX))) SK
def ROUND : St := .seq (.clr 3) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1))))))))
def ROUNDb : St := .seq (.clr 3) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq (.inc 19) (.seq (.inc 19) (.seq (.rep 19 (.seq (.add 20 0) (.rep 20 (.seq STEPX STEPX))))
  (.seq (.clr 0) (.inc 1)))))))))
end CT4

def mainCT4 : IO Unit := do
  IO.println s!"CT4b (loop twice) DAG {countFull .nop CT4.ROUNDb}, regs {(P11.regsOf CT4.ROUNDb).dedup.length}"
  let n := countFull .nop CT4.ROUND
  let rg := (P11.regsOf CT4.ROUND).dedup.length
  IO.println s!"CT4 full DAG {n}, regs {rg} (+1 add temp); est. total = {n + 2*(rg+1) + 38 + 10 + 2}"
  let mut bad := 0
  for t in [1:10] do
    let r' := semA CT4.ROUND ((z.set! 1 t).set! 3 5)
    let fl : Bool := r'[3]! != 0
    let clean := (List.range 26).all (fun i => i ∈ [1,3] ∨ r'[i]! = 0)
    let ok : Bool := fl == R4.ref t && clean && r'[1]! == t + 1
    if !ok then bad := bad + 1
  IO.println s!"round mismatches (t=1..9): {bad}"

/-! ## CT5: init through the wrap: D = [1] (D = 1, P = 2), ph = start, A = 0; the first START
 reads the dummy 1, wraps A := code, and appends appendant 0 as the data. Runtime + 1. -/
namespace CT5
open St
def RUN : St := .seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9)
  (.seq (.add 15 1) (.seq (.rep 15 CT4.MICRO)
  (.seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.seq (.clr 10) (.clr 11)))))))))
def GH : St := .seq (.add 2 1) (.seq (.inc 5) (.seq (.add 15 0) (.seq (.rep 15 (dbl 5 16))
  (.seq (.rep 5 RUN) (.seq (.ifz 2 (.inc 3) SK)
  (.seq (.mv 16 2) (.seq (.add 2 1) (.rep 16 (.dec 2)))))))))
def STEPX : St := .seq (.ifz 2 GH SK) (.seq (.clr 0) (.mv 0 2))
def PASS : St := .ifz 20 (.seq (.add 20 0) (.rep 20 (.seq STEPX STEPX))) SK
def ROUND : St := .seq (.clr 3) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1))))))))
def refRun (m t : ℕ) : Option ℕ := Id.run do
  let mut A : List Bool := []
  let mut D : List Bool := [true]
  let mut b := false
  let mut ph := 0
  let mut cnt := 0
  for _ in [0:t] do
    cnt := cnt + 1
    if ph = 0 then
      match D with
      | [] => return some cnt
      | x :: rest =>
        D := rest; b := x; ph := 1
        if A.all (· == false) then A := CT.bitsOf m
    else
      let f := A.headD false; A := A.tail
      if f then ph := 0
      else
        let c := A.headD false; A := A.tail
        if b then D := D ++ [c]
  return none
def refGH (x t : ℕ) : ℕ × Bool := Id.run do
  let mut y := 0
  let mut f := false
  for m in [0:2 ^ x] do
    match refRun m t with
    | some r => y := max y r; if r = t then f := true
    | none => pure ()
  return (y, f)
def ref (t : ℕ) : Bool := Id.run do
  let mut f := false
  let mut x := 4
  for _ in [0:2] do
    let c := x
    for _ in [0:c] do
      for _ in [0:2] do
        let (y, g) := refGH x t; x := y; f := f || g
  return f
end CT5

def mainCT5 : IO Unit := do
  let n := countFull .nop CT5.ROUND
  let rg := (P11.regsOf CT5.ROUND).dedup.length
  IO.println s!"CT5 full DAG {n}, regs {rg} (+1 add temp); est. total = {n + 2*(rg+1) + 38 + 10 + 2}"
  let mut bad := 0
  for x in [0:7] do
    for t in [1:12] do
      let r' := semA CT5.GH ((z.set! 0 x).set! 1 t)
      let (y, f) := CT5.refGH x t
      if !(r'[2]! = y ∧ (r'[3]! ≠ 0) = f) then bad := bad + 1
  IO.println s!"GH mismatches: {bad}"
  for t in [1:10] do
    let r' := semA CT5.ROUND ((z.set! 1 t).set! 3 5)
    let fl : Bool := r'[3]! != 0
    let clean := (List.range 26).all (fun i => i ∈ [1,3] ∨ r'[i]! = 0)
    let ok : Bool := fl == CT5.ref t && clean && r'[1]! == t + 1
    if !ok then bad := bad + 1
  IO.println s!"total mismatches: {bad}"

/-! ## Search: permutations of commuting statement lists in CT5 (init, cleanup, START middle). -/
namespace S5
open St
def seqL : List St → St
  | [] => .nop | [a] => a | a :: l => .seq a (seqL l)
def perms : ℕ → List St → List (List St)
  | 0, _ => [[]]
  | f + 1, l => if l = [] then [[]] else (List.range l.length).flatMap fun i =>
      match l[i]? with
      | some a => (perms f (l.eraseIdx i)).map (a :: ·)
      | none => []
def mkRound (ini cln mid : List St) : St :=
  let START := St.seq (.dec 9) (.ifz 9 CT4.HALT (seqL (.inc 9 :: mid)))
  let MICRO := St.ifz 11 START CT4.APP
  let RUN := seqL (ini ++ [.rep 15 MICRO] ++ cln)
  let GH : St := .seq (.add 2 1) (.seq (.inc 5) (.seq (.add 15 0) (.seq (.rep 15 (dbl 5 16))
    (.seq (.rep 5 RUN) (.seq (.ifz 2 (.inc 3) SK)
    (.seq (.mv 16 2) (.seq (.add 2 1) (.rep 16 (.dec 2)))))))))
  let STEPX : St := .seq (.ifz 2 GH SK) (.seq (.clr 0) (.mv 0 2))
  let PASS : St := .ifz 20 (.seq (.add 20 0) (.rep 20 (.seq STEPX STEPX))) SK
  .seq (.clr 3) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
    (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1))))))))
end S5

def mainSearch : IO Unit := do
  let ini0 : List St := [.inc 8, .inc 9, .inc 9, .add 15 1]
  let cln0 : List St := [.clr 6, .clr 8, .clr 9, .clr 10, .clr 11]
  let mid0 : List St := [.seq (.clr 10) (.seq (St.half 8 16 10) (.mv 8 16)), CT4.half' 9, .inc 11]
  let mut best := countFull .nop (S5.mkRound ini0 cln0 [.seq (.clr 10) (.seq (St.half 8 16 10) (.mv 8 16)), CT4.half' 9, .inc 11, .ifz 6 (.add 6 5) SK])
  IO.println s!"base {best}"
  for ini in S5.perms 9 ini0 do
    for cln in S5.perms 9 cln0 do
      for mid in S5.perms 9 mid0 do
        let n := countFull .nop (S5.mkRound ini cln (mid ++ [.ifz 6 (.add 6 5) SK]))
        if n < best then
          best := n
          IO.println s!"better {n}: ini {(ini.map (P11.regsOf ·))} cln {(cln.map (P11.regsOf ·))} mid {(mid.map (P11.regsOf ·))}"
  IO.println s!"best {best}"


/-! ## CT6: count microsteps up in cnt (reg 12); at HALT: flag if tc = 0, y := max(y, cnt)
 (cnt consumed); y lives in reg 2 directly (no slack, no subtraction). -/
namespace CT6
open St
def HALT : St := .seq (.ifz 15 (.inc 3) SK) (.seq (.mv 16 2)
  (.seq (.rep 12 (.seq (.ifz 16 SK (.dec 16)) (.inc 2))) (.seq (.mv 2 16)
  (.seq (.clr 6) (.seq (.clr 10) (.inc 11))))))
def START : St := .seq (.dec 9) (.ifz 9 HALT
  (.seq (.inc 9) (.seq (.clr 10) (.seq (half 8 16 10) (.seq (.mv 8 16) (.seq (CT4.half' 9)
  (.seq (.inc 11) (.ifz 6 (.add 6 5) SK))))))))
def MICRO : St := .seq (.inc 12) (.ifz 11 START CT4.APP)
def RUN : St := .seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9)
  (.seq (.add 15 1) (.seq (.rep 15 MICRO)
  (.seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.seq (.clr 10) (.seq (.clr 11) (.clr 12))))))))))
def GH : St := .seq (.inc 5) (.seq (.add 15 0) (.seq (.rep 15 (dbl 5 16)) (.rep 5 RUN)))
def STEPX : St := .seq (.ifz 2 GH SK) (.seq (.clr 0) (.mv 0 2))
def PASS : St := .ifz 20 (.seq (.add 20 0) (.rep 20 (.seq STEPX STEPX))) SK
def ROUND : St := .seq (.clr 3) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1))))))))
end CT6

def mainCT6 : IO Unit := do
  let n := countFull .nop CT6.ROUND
  let rg := (P11.regsOf CT6.ROUND).dedup.length
  IO.println s!"CT6 full DAG {n}, regs {rg} (+1 add temp); est. total = {n + 2*(rg+1) + 38 + 10 + 2}"
  let mut bad := 0
  for x in [0:7] do
    for t in [1:12] do
      let r' := semA CT6.GH ((z.set! 0 x).set! 1 t)
      let (y, f) := CT5.refGH x t
      let clean := (List.range 26).all (fun i => i ∈ [0,1,2,3] ∨ r'[i]! = 0)
      if !(r'[2]! = y ∧ (r'[3]! ≠ 0) = f ∧ clean) then bad := bad + 1
  IO.println s!"GH mismatches: {bad}"
  for t in [1:10] do
    let r' := semA CT6.ROUND ((z.set! 1 t).set! 3 5)
    let fl : Bool := r'[3]! != 0
    let clean := (List.range 26).all (fun i => i ∈ [1,3] ∨ r'[i]! = 0)
    let ok : Bool := fl == CT5.ref t && clean && r'[1]! == t + 1
    if !ok then bad := bad + 1
  IO.println s!"total mismatches: {bad}"

/-! ## CT7: GH reads x into the POW counter, clears x and accumulates the max straight into x
 (no y register, no move). Wrapper test on h (16), zero outside halving. -/
namespace CT7
open St
def HALT : St := .seq (.ifz 15 (.inc 3) SK) (.seq (.mv 16 0)
  (.seq (.rep 12 (.seq (.ifz 16 SK (.dec 16)) (.inc 0))) (.seq (.mv 0 16)
  (.seq (.clr 6) (.seq (.clr 10) (.inc 11))))))
def START : St := .seq (.dec 9) (.ifz 9 HALT
  (.seq (.inc 9) (.seq (.clr 10) (.seq (half 8 16 10) (.seq (.mv 8 16) (.seq (CT4.half' 9)
  (.seq (.inc 11) (.ifz 6 (.add 6 5) SK))))))))
def MICRO : St := .seq (.inc 12) (.ifz 11 START CT4.APP)
def RUN : St := .seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9)
  (.seq (.add 15 1) (.seq (.rep 15 MICRO)
  (.seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.seq (.clr 10) (.seq (.clr 11) (.clr 12))))))))))
def GH : St := .seq (.inc 5) (.seq (.mv 15 0) (.seq (.rep 15 (dbl 5 16)) (.rep 5 RUN)))
def STEPX : St := .ifz 16 GH SK
def PASS : St := .ifz 20 (.seq (.add 20 0) (.rep 20 (.seq STEPX STEPX))) SK
def ROUND : St := .seq (.clr 3) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1))))))))
end CT7

def mainCT7 : IO Unit := do
  let n := countFull .nop CT7.ROUND
  let rg := (P11.regsOf CT7.ROUND).dedup.length
  IO.println s!"CT7 full DAG {n}, regs {rg} (+1 add temp); est. total = {n + 2*(rg+1) + 38 + 10 + 2}"
  let mut bad := 0
  for x in [0:7] do
    for t in [1:12] do
      let r' := semA CT7.GH ((z.set! 0 x).set! 1 t)
      let (y, f) := CT5.refGH x t
      let clean := (List.range 26).all (fun i => i ∈ [0,1,3] ∨ r'[i]! = 0)
      if !(r'[0]! = y ∧ (r'[3]! ≠ 0) = f ∧ clean) then bad := bad + 1
  IO.println s!"GH mismatches: {bad}"
  for t in [1:10] do
    let r' := semA CT7.ROUND ((z.set! 1 t).set! 3 5)
    let fl : Bool := r'[3]! != 0
    let clean := (List.range 26).all (fun i => i ∈ [1,3] ∨ r'[i]! = 0)
    let ok : Bool := fl == CT5.ref t && clean && r'[1]! == t + 1
    if !ok then bad := bad + 1
  IO.println s!"total mismatches: {bad}"

/-! ## TM7: the real Turing machine for CT7 on the IP backend (prototype, straight writer).
 mainT = cons INIT (cons ROUND end), INIT = inc t (so rounds start at t = 1). -/
namespace TM7
open IPT IPTM
def SRr : ℕ := 25
def initT : T := compile SRr (.inc 1)
def roundT : T := compile SRr CT7.ROUND
def mainT : T := .cons initT (.cons roundT IPS.endT)
def nodes : List T := IPS.nodesAux mainT []
def tgOf (u : T) : Tg := match u with
  | .cons _ _ => .node (nodes.idxOf u) | .leaf l => .leaf l | .nil => .leaf .halt
def tbl : List (Tg × Tg) := nodes.map fun u => match u with
  | .cons a b => (tgOf a, tgOf b) | _ => (.leaf .halt, .leaf .halt)
def root : ℕ := nodes.idxOf mainT
/-- max depth at which each register is used -/
def useDepth : T → List Bool → List (ℕ × ℕ)
  | .leaf (.inc x), q | .leaf (.dnz x), q => [(x, q.length)]
  | .cons a b, q => useDepth a (q ++ [false]) ++ useDepth b (q ++ [true])
  | _, _ => []
def regsUsed : List ℕ := ((useDepth mainT []).map (·.1)).dedup
def maxD (x : ℕ) : ℕ := ((useDepth mainT []).filter (·.1 == x)).foldl (fun m p => max m p.2) 0
/-- layout: shallow-use registers first, deepest last (small chain index). -/
def lay : List ℕ := (regsUsed.mergeSort fun a b => maxD a ≤ maxD b)
def kOf (x : ℕ) : ℕ := lay.length - lay.idxOf x
def Fstat : ℕ := ((useDepth mainT []).map fun p => p.2 + kOf p.1 + 3).foldl max 0
def Zv : ℕ := max 2 (IPS.maxZ mainT [])
def file : List Bool := BL.encL (0 :: lay.map fun _ => 0)
def cellsOf (g : ℕ) : List Bool := (List.replicate g false ++ file).reverse ++ [true]
def prog (g : ℕ) : Prog := { tbl := tbl, root := root, Z := Zv, kOf := kOf, cells := cellsOf g }
/-- BFS over Q from Wr 0; exits counted separately. -/
partial def bfs (P : Prog) (todo : List Q) (seen : Array Q) : Array Q :=
  match todo with
  | [] => seen
  | q :: rest =>
    let nexts := [false, true].filterMap fun b => match (δ P q b).2.2 with
      | .inl q' => some q' | .inr _ => some (.CONT 1)
    let (seen, add) := nexts.foldl (fun (acc : Array Q × List Q) q' =>
      if acc.1.contains q' then acc else (acc.1.push q', acc.2 ++ [q'])) (seen, [])
    bfs P (rest ++ add) seen
end TM7

namespace TM10
open IPT IPTM
def SRr : ℕ := 25
def initT : T := compile SRr (.inc 1)
def roundT : T := compile SRr CT7.ROUND
def mainT : T := .cons initT (.cons roundT IPS.endT)
def nodes : List T := IPS.nodesAux mainT []
def tgOf (u : T) : Tg := match u with
  | .cons _ _ => .node (nodes.idxOf u) | .leaf l => .leaf l | .nil => .leaf .halt
def tbl : List (Tg × Tg) := nodes.map fun u => match u with
  | .cons a b => (tgOf a, tgOf b) | _ => (.leaf .halt, .leaf .halt)
def root : ℕ := nodes.idxOf mainT
/-- max depth at which each register is used -/
def useDepth : T → List Bool → List (ℕ × ℕ)
  | .leaf (.inc x), q | .leaf (.dnz x), q => [(x, q.length)]
  | .cons a b, q => useDepth a (q ++ [false]) ++ useDepth b (q ++ [true])
  | _, _ => []
def regsUsed : List ℕ := ((useDepth mainT []).map (·.1)).dedup
def maxD (x : ℕ) : ℕ := ((useDepth mainT []).filter (·.1 == x)).foldl (fun m p => max m p.2) 0
/-- layout: shallow-use registers first, deepest last (small chain index). -/
def lay : List ℕ := [1, 3, 15, 12, 11, 10, 5, 16, 9, 0, 20, 17, 25, 6, 8]
def kOf (x : ℕ) : ℕ := lay.length - lay.idxOf x
def Fstat : ℕ := ((useDepth mainT []).map fun p => p.2 + kOf p.1 + 3).foldl max 0
def Zv : ℕ := max 2 (IPS.maxZ mainT [])
def file : List Bool := BL.encL (0 :: lay.map fun _ => 0)
def cellsOf (g : ℕ) : List Bool := (List.replicate g false ++ file).reverse ++ [true]
def prog (g : ℕ) : Prog := { tbl := tbl, root := root, Z := Zv, kOf := kOf, cells := cellsOf g }
/-- BFS over Q from Wr 0; exits counted separately. -/
partial def bfs (P : Prog) (todo : List Q) (seen : Array Q) : Array Q :=
  match todo with
  | [] => seen
  | q :: rest =>
    let nexts := [false, true].filterMap fun b => match (δ P q b).2.2 with
      | .inl q' => some q' | .inr _ => some (.CONT 1)
    let (seen, add) := nexts.foldl (fun (acc : Array Q × List Q) q' =>
      if acc.1.contains q' then acc else (acc.1.push q', acc.2 ++ [q'])) (seen, [])
    bfs P (rest ++ add) seen
end TM10

namespace TM8
open IPT IPTM
def SRr : ℕ := 25
def initT : T := compile SRr (St.seq (.inc 1) (St.seq (.inc 16) (St.seq (.inc 16) (St.seq (.inc 16) (St.seq (.inc 16) (St.seq (.rep 16 (St.seq (.inc 17) (St.seq (.inc 17) (St.seq (.inc 17) (.inc 17))))) (.clr 17)))))))
def roundT : T := compile SRr CT7.ROUND
def mainT : T := .cons initT (.cons roundT IPS.endT)
def nodes : List T := IPS.nodesAux mainT []
def tgOf (u : T) : Tg := match u with
  | .cons _ _ => .node (nodes.idxOf u) | .leaf l => .leaf l | .nil => .leaf .halt
def tbl : List (Tg × Tg) := nodes.map fun u => match u with
  | .cons a b => (tgOf a, tgOf b) | _ => (.leaf .halt, .leaf .halt)
def root : ℕ := nodes.idxOf mainT
/-- max depth at which each register is used -/
def useDepth : T → List Bool → List (ℕ × ℕ)
  | .leaf (.inc x), q | .leaf (.dnz x), q => [(x, q.length)]
  | .cons a b, q => useDepth a (q ++ [false]) ++ useDepth b (q ++ [true])
  | _, _ => []
def regsUsed : List ℕ := ((useDepth mainT []).map (·.1)).dedup
def maxD (x : ℕ) : ℕ := ((useDepth mainT []).filter (·.1 == x)).foldl (fun m p => max m p.2) 0
/-- layout: shallow-use registers first, deepest last (small chain index). -/
def lay : List ℕ := (regsUsed.mergeSort fun a b => maxD a ≤ maxD b)
def kOf (x : ℕ) : ℕ := lay.length - lay.idxOf x
def Fstat : ℕ := ((useDepth mainT []).map fun p => p.2 + kOf p.1 + 3).foldl max 0
def Zv : ℕ := max 2 (IPS.maxZ mainT [])
def file : List Bool := BL.encL (0 :: lay.map fun _ => 0)
def cellsOf (g : ℕ) : List Bool := (List.replicate g false ++ file).reverse ++ [true]
def prog (g : ℕ) : Prog := { tbl := tbl, root := root, Z := Zv, kOf := kOf, cells := cellsOf g }
/-- BFS over Q from Wr 0; exits counted separately. -/
partial def bfs (P : Prog) (todo : List Q) (seen : Array Q) : Array Q :=
  match todo with
  | [] => seen
  | q :: rest =>
    let nexts := [false, true].filterMap fun b => match (δ P q b).2.2 with
      | .inl q' => some q' | .inr _ => some (.CONT 1)
    let (seen, add) := nexts.foldl (fun (acc : Array Q × List Q) q' =>
      if acc.1.contains q' then acc else (acc.1.push q', acc.2 ++ [q'])) (seen, [])
    bfs P (rest ++ add) seen
end TM8

namespace TM9
open IPT IPTM
def SRr : ℕ := 25
def initT : T := compile SRr (St.seq (.inc 1) (St.seq (.inc 16) (St.seq (.inc 16) (St.seq (.inc 16) (St.seq (.rep 16 (St.seq (.inc 17) (St.seq (.inc 17) (.inc 17)))) (.clr 17))))))
def roundT : T := compile SRr CT7.ROUND
def mainT : T := .cons initT (.cons roundT IPS.endT)
def nodes : List T := IPS.nodesAux mainT []
def tgOf (u : T) : Tg := match u with
  | .cons _ _ => .node (nodes.idxOf u) | .leaf l => .leaf l | .nil => .leaf .halt
def tbl : List (Tg × Tg) := nodes.map fun u => match u with
  | .cons a b => (tgOf a, tgOf b) | _ => (.leaf .halt, .leaf .halt)
def root : ℕ := nodes.idxOf mainT
/-- max depth at which each register is used -/
def useDepth : T → List Bool → List (ℕ × ℕ)
  | .leaf (.inc x), q | .leaf (.dnz x), q => [(x, q.length)]
  | .cons a b, q => useDepth a (q ++ [false]) ++ useDepth b (q ++ [true])
  | _, _ => []
def regsUsed : List ℕ := ((useDepth mainT []).map (·.1)).dedup
def maxD (x : ℕ) : ℕ := ((useDepth mainT []).filter (·.1 == x)).foldl (fun m p => max m p.2) 0
/-- layout: shallow-use registers first, deepest last (small chain index). -/
def lay : List ℕ := (regsUsed.mergeSort fun a b => maxD a ≤ maxD b)
def kOf (x : ℕ) : ℕ := lay.length - lay.idxOf x
def Fstat : ℕ := ((useDepth mainT []).map fun p => p.2 + kOf p.1 + 3).foldl max 0
def Zv : ℕ := max 2 (IPS.maxZ mainT [])
def file : List Bool := BL.encL (0 :: lay.map fun _ => 0)
def cellsOf (g : ℕ) : List Bool := (List.replicate g false ++ file).reverse ++ [true]
def prog (g : ℕ) : Prog := { tbl := tbl, root := root, Z := Zv, kOf := kOf, cells := cellsOf g }
/-- BFS over Q from Wr 0; exits counted separately. -/
partial def bfs (P : Prog) (todo : List Q) (seen : Array Q) : Array Q :=
  match todo with
  | [] => seen
  | q :: rest =>
    let nexts := [false, true].filterMap fun b => match (δ P q b).2.2 with
      | .inl q' => some q' | .inr _ => some (.CONT 1)
    let (seen, add) := nexts.foldl (fun (acc : Array Q × List Q) q' =>
      if acc.1.contains q' then acc else (acc.1.push q', acc.2 ++ [q'])) (seen, [])
    bfs P (rest ++ add) seen
end TM9

def mainTM7 : IO Unit := do
  IO.println s!"DAG nodes {TM7.nodes.length}, regs used {TM7.regsUsed.length} {TM7.regsUsed}, lay {TM7.lay}"
  IO.println s!"Z {TM7.Zv}, static gap need Fstat {TM7.Fstat}"
  let (f0, pre, cnt) := scanT TM7.mainT TM7.lay (fun _ => 0) TM7.Fstat
  IO.println s!"dynamic: initial F needed {f0} (static reached after {pre} steps, {cnt} nonzero dnz)"

/-- Gap scan over whole rounds: restart at path [true] after an exit. Returns
(initial F needed, steps scanned, rounds completed, nonzero dnz count). -/
def scanAll (T : IPT.T) (L : List ℕ) (maxSteps : ℕ) : ℕ × ℕ × ℕ × ℕ := Id.run do
  let mut arr : Array ℕ := Array.replicate 26 0
  let mut p : List Bool := []
  let mut cnt := 0
  let mut best := 0
  let mut steps := 0
  let mut rounds := 0
  for _ in [0:maxSteps] do
    let nd := needT T L p
    if nd > best + 2 * cnt then best := nd - 2 * cnt
    match IPT.descend T p with
    | (.exit _, _) =>
      rounds := rounds + 1; p := [true]
    | (l, _) =>
      let gr := match l with
        | .dnz x => if arr[x]! = 0 then 0 else 1
        | _ => 0
      let a0 := arr
      match IPT.step T ⟨p, fun i => a0[i]!⟩ with
      | none => break
      | some (c', _) =>
        arr := (List.range 26).toArray.map c'.r
        p := c'.p; cnt := cnt + gr
    steps := steps + 1
  return (best, steps, rounds, cnt)

def mainScan : IO Unit := do
  let (f0, st, rd, c) := scanAll TM7.mainT TM7.lay 3000000
  IO.println s!"whole-run scan: initial F needed {f0} over {st} steps, {rd} rounds, {c} nonzero dnz"


/-- Export the machine: lines "i b w m j x" (x = 0 normal, 1 exit false, 2 exit true). -/
def mainExport (g : ℕ) (path : String) : IO Unit := do
  let P := TM7.prog g
  let order := TM7.bfs P [.Wr 0] #[.Wr 0]
  let idx (q : IPTM.Q) : ℕ := (order.findIdx? (· == q)).getD 0
  let nW := order.toList.countP fun q => match q with | .Wr _ => true | _ => false
  IO.println s!"g0 {g}: reachable Q states {order.size} (writer Wr {nW}, body {order.size - nW}); +2 beep/back"
  let mut out := s!"{order.size} {idx (.CONT 1)}\n"
  for q in order do
    for b in [false, true] do
      let a := IPTM.δ P q b
      let (j, x) := match a.2.2 with
        | .inl q' => (idx q', 0)
        | .inr e => (idx (.CONT 1), if e then 2 else 1)
      out := out ++ s!"{idx q} {if b then 1 else 0} {if a.1 then 1 else 0} {if a.2.1 then 1 else 0} {j} {x}\n"
  IO.FS.writeFile path out


def mainPump : IO Unit := do
  for (nm, T, L) in [("TM7", TM7.mainT, TM7.lay), ("TM8 pump 4x4", TM8.mainT, TM8.lay), ("TM9 pump 3x3", TM9.mainT, TM9.lay)] do
    let (f0, st, rd, c) := scanAll T L 3000000
    IO.println s!"{nm}: nodes {(IPS.nodesAux T []).length}, initial F needed {f0} ({rd} rounds scanned)"
def mainPump2 : IO Unit := mainPump

/-- Where does the initial gap demand come from? Prints the top steps by need - 2 cnt. -/
def scanWhy (T : IPT.T) (L : List ℕ) (maxSteps : ℕ) : IO Unit := do
  let mut arr : Array ℕ := Array.replicate 26 0
  let mut p : List Bool := []
  let mut cnt := 0
  let mut best := 0
  for st in [0:maxSteps] do
    let nd := needT T L p
    if nd > best + 2 * cnt then
      best := nd - 2 * cnt
      let (l, q) := IPT.descend T p
      IO.println s!"step {st}: need {nd}, cnt {cnt}, demand {best}, leaf {repr l}, depth {q.length}"
    match IPT.descend T p with
    | (.exit _, _) => p := [true]
    | (l, _) =>
      let gr := match l with
        | .dnz x => if arr[x]! = 0 then 0 else 1
        | _ => 0
      let a0 := arr
      match IPT.step T ⟨p, fun i => a0[i]!⟩ with
      | none => break
      | some (c', _) =>
        arr := (List.range 26).toArray.map c'.r
        p := c'.p; cnt := cnt + gr
def mainWhy : IO Unit := scanWhy TM7.mainT TM7.lay 3000000

/-- Local search (pairwise swaps) on the layout to minimise the initial gap demand. -/
def layoutSearch (T : IPT.T) (L0 : List ℕ) (steps : ℕ) : IO (List ℕ × ℕ) := do
  let eval := fun (L : List ℕ) => (scanAll T L steps).1
  let mut L := L0
  let mut best := eval L
  IO.println s!"start {best}"
  let mut improved := true
  while improved do
    improved := false
    for i in [0:L.length] do
      for j in [i+1:L.length] do
        let L' := (L.set i L[j]!).set j L[i]!
        let v := eval L'
        if v < best then
          best := v; L := L'; improved := true
          IO.println s!"  {best}: {L}"
  return (L, best)

def mainLS : IO Unit := do
  let (L, b) ← layoutSearch TM7.mainT TM7.lay 200000
  let full := (scanAll TM7.mainT L 3000000).1
  IO.println s!"best layout {L}: demand {b} (200k steps), full-scan demand {full}"

/-- scanAll from a given start path and registers. -/
def scanFrom (T : IPT.T) (L : List ℕ) (p0 : List Bool) (r0 : Array ℕ) (maxSteps : ℕ) : ℕ := Id.run do
  let mut arr := r0
  let mut p := p0
  let mut cnt := 0
  let mut best := 0
  for _ in [0:maxSteps] do
    let nd := needT T L p
    if nd > best + 2 * cnt then best := nd - 2 * cnt
    match IPT.descend T p with
    | (.exit _, _) => p := [true]
    | (l, _) =>
      let gr := match l with
        | .dnz x => if arr[x]! = 0 then 0 else 1
        | _ => 0
      let a0 := arr
      match IPT.step T ⟨p, fun i => a0[i]!⟩ with
      | none => break
      | some (c', _) =>
        arr := (List.range 26).toArray.map c'.r
        p := c'.p; cnt := cnt + gr
  return best

def layoutSearchFrom (T : IPT.T) (L0 : List ℕ) (p0 : List Bool) (r0 : Array ℕ) (steps : ℕ) : IO (List ℕ × ℕ) := do
  let eval := fun (L : List ℕ) => scanFrom T L p0 r0 steps
  let mut L := L0
  let mut best := eval L
  let mut improved := true
  while improved do
    improved := false
    for i in [0:L.length] do
      for j in [i+1:L.length] do
        let L' := (L.set i L[j]!).set j L[i]!
        let v := eval L'
        if v < best then best := v; L := L'; improved := true
  return (L, best)

def mainLS2 : IO Unit := do
  let r0 := (Array.replicate 26 0).set! 1 1
  let (L, b) ← layoutSearchFrom TM7.mainT TM7.lay [true] r0 200000
  let full := scanFrom TM7.mainT L [true] r0 3000000
  IO.println s!"start at round (t=1 written): layout {L}: demand F {b}, full scan {full} -> gap g0 = F - 1"

def mainExport10 (g : ℕ) (path : String) : IO Unit := do
  let P := TM10.prog g
  let order := TM10.bfs P [.Wr 0] #[.Wr 0]
  let idx (q : IPTM.Q) : ℕ := (order.findIdx? (· == q)).getD 0
  let nW := order.toList.countP fun q => match q with | .Wr _ => true | _ => false
  IO.println s!"TM10 g0 {g}: reachable {order.size} (writer {nW}, body {order.size - nW}); total with beep/back {order.size + 2}"
  let mut out := s!"{order.size} {idx (.CONT 1)}
"
  for q in order do
    for b in [false, true] do
      let a := IPTM.δ P q b
      let (j, x) := match a.2.2 with
        | .inl q' => (idx q', 0)
        | .inr e => (idx (.CONT 1), if e then 2 else 1)
      out := out ++ s!"{idx q} {if b then 1 else 0} {if a.1 then 1 else 0} {if a.2.1 then 1 else 0} {j} {x}
"
  IO.FS.writeFile path out

/-! ## CT8: no phase register. START runs inline when an appendant ends (and once before the
 fuel loop). Microstep = one appendant item (symbol pair or end mark); an end mark also does the
 next data read (or halts). Regs: 0 x, 1 t, 3 f, 5 Mc, 6 A, 8 D, 9 P, 10 b, 12 cnt, 15 tc,
 16 h, 17 r, 20 c (+ add temp 25). -/
namespace CT8
open St
def HALT : St := .seq (.ifz 15 (.inc 3) SK) (.seq (.mv 16 0)
  (.seq (.rep 12 (.seq (.ifz 16 SK (.dec 16)) (.inc 0))) (.seq (.mv 0 16)
  (.seq (.clr 6) (.clr 10)))))
def START : St := .seq (.dec 9) (.ifz 9 HALT
  (.seq (.inc 9) (.seq (.clr 10) (.seq (half 8 16 10) (.seq (.mv 8 16) (.seq (CT4.half' 9)
  (.ifz 6 (.add 6 5) SK)))))))
def STARTs : St := .ifz 16 START SK
def APP : St := .seq CT4.HALFA (.ifzD 17 CT4.SYM STARTs)
def MICRO : St := .seq (.inc 12) APP
def RUN : St := .seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9) (.seq STARTs
  (.seq (.add 15 1) (.seq (.rep 15 MICRO)
  (.seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.seq (.clr 10) (.clr 12))))))))))
def GH : St := .seq (.inc 5) (.seq (.mv 15 0) (.seq (.rep 15 (dbl 5 16)) (.rep 5 RUN)))
def STEPX : St := .ifz 16 GH SK
def PASS : St := .ifz 20 (.seq (.add 20 0) (.rep 20 (.seq STEPX STEPX))) SK
def ROUND : St := .seq (.clr 3) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1))))))))
def refRun (m t : ℕ) : Option ℕ := Id.run do
  let mut A : List Bool := CT.bitsOf m   -- initial START: dummy bit 1 read, wrap
  let mut D : List Bool := []
  let mut b := true
  let mut cnt := 0
  for _ in [0:t] do
    cnt := cnt + 1
    let f := A.headD false; A := A.tail
    if f then
      match D with
      | [] => return some cnt
      | x :: rest =>
        D := rest; b := x
        if A.all (· == false) then A := CT.bitsOf m
    else
      let c := A.headD false; A := A.tail
      if b then D := D ++ [c]
  return none
def refGH (x t : ℕ) : ℕ × Bool := Id.run do
  let mut y := 0
  let mut f := false
  for m in [0:2 ^ x] do
    match refRun m t with
    | some r => y := max y r; if r = t then f := true
    | none => pure ()
  return (y, f)
def ref (t : ℕ) : Bool := Id.run do
  let mut f := false
  let mut x := 4
  for _ in [0:2] do
    let c := x
    for _ in [0:c] do
      for _ in [0:2] do
        let (y, g) := refGH x t; x := y; f := f || g
  return f
end CT8


namespace TM12
open IPT IPTM
def SRr : ℕ := 25
def initT : T := compile SRr (.inc 1)
def roundT : T := compile SRr CT8.ROUND
def mainT : T := .cons initT (.cons roundT IPS.endT)
def nodes : List T := IPS.nodesAux mainT []
def tgOf (u : T) : Tg := match u with
  | .cons _ _ => .node (nodes.idxOf u) | .leaf l => .leaf l | .nil => .leaf .halt
def tbl : List (Tg × Tg) := nodes.map fun u => match u with
  | .cons a b => (tgOf a, tgOf b) | _ => (.leaf .halt, .leaf .halt)
def root : ℕ := nodes.idxOf mainT
/-- max depth at which each register is used -/
def useDepth : T → List Bool → List (ℕ × ℕ)
  | .leaf (.inc x), q | .leaf (.dnz x), q => [(x, q.length)]
  | .cons a b, q => useDepth a (q ++ [false]) ++ useDepth b (q ++ [true])
  | _, _ => []
def regsUsed : List ℕ := ((useDepth mainT []).map (·.1)).dedup
def maxD (x : ℕ) : ℕ := ((useDepth mainT []).filter (·.1 == x)).foldl (fun m p => max m p.2) 0
/-- layout: shallow-use registers first, deepest last (small chain index). -/
def lay0 : List ℕ := (regsUsed.mergeSort fun a b => maxD a ≤ maxD b)
variable (lay : List ℕ)
def kOf (x : ℕ) : ℕ := lay.length - lay.idxOf x

def Zv : ℕ := max 2 (IPS.maxZ mainT [])
def file : List Bool := BL.encL (0 :: lay.map fun _ => 0)
def cellsOf (g : ℕ) : List Bool := (List.replicate g false ++ file lay).reverse ++ [true]
def prog (g : ℕ) : Prog := { tbl := tbl, root := root, Z := Zv, kOf := kOf lay, cells := cellsOf lay g }
/-- BFS over Q from Wr 0; exits counted separately. -/
partial def bfs (P : Prog) (todo : List Q) (seen : Array Q) : Array Q :=
  match todo with
  | [] => seen
  | q :: rest =>
    let nexts := [false, true].filterMap fun b => match (δ P q b).2.2 with
      | .inl q' => some q' | .inr _ => some (.CONT 1)
    let (seen, add) := nexts.foldl (fun (acc : Array Q × List Q) q' =>
      if acc.1.contains q' then acc else (acc.1.push q', acc.2 ++ [q'])) (seen, [])
    bfs P (rest ++ add) seen
end TM12

def mainCT8 : IO Unit := do
  let n := countFull .nop CT8.ROUND
  let rg := (P11.regsOf CT8.ROUND).dedup.length
  IO.println s!"CT8 full DAG {n}, regs {rg} (+1 add temp)  [CT7: 158, 14]"
  let mut bad := 0
  for x in [0:7] do
    for t in [1:12] do
      let r' := semA CT8.GH ((z.set! 0 x).set! 1 t)
      let (y, f) := CT8.refGH x t
      let clean := (List.range 26).all (fun i => i ∈ [0,1,3] ∨ r'[i]! = 0)
      if !(r'[0]! = y ∧ (r'[3]! ≠ 0) = f ∧ clean) then bad := bad + 1
  IO.println s!"GH mismatches: {bad}"
  for t in [1:9] do
    let r' := semA CT8.ROUND ((z.set! 1 t).set! 3 5)
    let fl : Bool := r'[3]! != 0
    let clean := (List.range 26).all (fun i => i ∈ [1,3] ∨ r'[i]! = 0)
    let ok : Bool := fl == CT8.ref t && clean && r'[1]! == t + 1
    if !ok then bad := bad + 1
  IO.println s!"total mismatches: {bad}"

def exportProg (P : IPTM.Prog) (path : String) : IO Nat := do
  let order := TM12.bfs P [.Wr 0] #[.Wr 0]
  let idx (q : IPTM.Q) : ℕ := (order.findIdx? (· == q)).getD 0
  let nW := order.toList.countP fun q => match q with | .Wr _ => true | _ => false
  let mut out := s!"{order.size} {idx (.CONT 1)}
"
  for q in order do
    for b in [false, true] do
      let a := IPTM.δ P q b
      let (j, x) := match a.2.2 with
        | .inl q' => (idx q', 0)
        | .inr e => (idx (.CONT 1), if e then 2 else 1)
      out := out ++ s!"{idx q} {if b then 1 else 0} {if a.1 then 1 else 0} {if a.2.1 then 1 else 0} {j} {x}
"
  IO.FS.writeFile path out
  IO.FS.writeFile (path ++ ".names") (String.intercalate "
" (order.toList.map fun q => s!"{repr q}"))
  IO.println s!"exported: reachable {order.size} (writer {nW}, body {order.size - nW}), BEEP index {(order.findIdx? (· == .BEEP))}"
  return nW

def mainTM12 : IO Unit := do
  let L0 := TM12.lay0
  let (L, b) ← layoutSearch TM12.mainT L0 200000
  let full := (scanAll TM12.mainT L 3000000).1
  IO.println s!"TM12: DAG {TM12.nodes.length}, layout {L}, gap demand {b} / full {full}, Z {TM12.Zv}"
  let nW ← exportProg (TM12.prog L full) "C:/Users/User/AppData/Local/Temp/claude/26308d707d2ce903/01e5e2f4-4902-4207-a0ba-b90839efb17d/scratchpad/tm12.txt"
  IO.println s!"nW {nW} blocks needed {L.length + 1}"

/-- Leaves whose path has a zero run ≥ k: print path and leaf. -/
def zrun (q : List Bool) : ℕ := Id.run do
  let mut m := 0; let mut c := 0
  for b in q do
    if b then c := 0 else c := c + 1; m := max m c
  return m
def longZ : IPT.T → List Bool → ℕ → List (List Bool × IPT.Lf)
  | .leaf l, q, k => if zrun q ≥ k then [(q, l)] else []
  | .cons a b, q, k => longZ a (q ++ [false]) k ++ longZ b (q ++ [true]) k
  | _, _, _ => []

def mainZ : IO Unit := do
  for (q, l) in (longZ TM12.mainT [] 4).take 20 do
    IO.println s!"{q.map (fun b => if b then '1' else '0') |>.asString} {repr l}"

/-! ## Generic exact evaluator: round -> (DAG, regs, layout, gap, body, writer K, total). -/
namespace EV
open IPT IPTM
def mainOfS (S : ℕ) (R : St) : T := .cons (compile S (.inc 1)) (.cons (compile S R) IPS.endT)
def mainOf (R : St) : T := mainOfS 25 R
def tblOf (M : T) : List (Tg × Tg) × ℕ :=
  let ns := IPS.nodesAux M []
  let tg := fun (u : T) => match u with
    | .cons _ _ => Tg.node (ns.idxOf u) | .leaf l => .leaf l | .nil => .leaf .halt
  (ns.map fun u => match u with | .cons a b => (tg a, tg b) | _ => (.leaf .halt, .leaf .halt),
   ns.idxOf M)
def regsOf (M : T) : List ℕ := ((TM7.useDepth M []).map (·.1)).dedup
def lay0 (M : T) : List ℕ :=
  let ud := TM7.useDepth M []
  let md := fun x => (ud.filter (·.1 == x)).foldl (fun m p => max m p.2) 0
  (regsOf M).mergeSort fun a b => md a ≤ md b
def progOf (M : T) (L : List ℕ) (g : ℕ) : Prog :=
  let (tb, rt) := tblOf M
  { tbl := tb, root := rt, Z := max 2 (IPS.maxZ M []), kOf := fun x => L.length - L.idxOf x,
    cells := (List.replicate g false ++ BL.encL (0 :: L.map fun _ => 0)).reverse ++ [true] }
end EV

def evalRound (name : String) (R : St) (steps : ℕ := 200000) (S : ℕ := 25) : IO Unit := do
  let M := EV.mainOfS S R
  let (L, _) ← layoutSearch M (EV.lay0 M) steps
  let g := (scanAll M L 3000000).1
  let P := EV.progOf M L g
  let order := TM12.bfs P [.Wr 0] #[.Wr 0]
  let nW := order.toList.countP fun q => match q with | .Wr _ => true | _ => false
  let body := order.size - nW
  let K := max (L.length + 1) (g - 3)
  let _ ← exportProg P ("C:/Users/User/AppData/Local/Temp/claude/0dd015fa95ad6eee/87c5a1a4-8373-497e-b140-d386dfd6e677/scratchpad/ev_" ++ (name.takeWhile (· != ' ')) ++ ".txt")
  IO.println s!"layout {L}, writer K {K}"
  IO.println s!"{name}: DAG {(IPS.nodesAux M []).length}, regs {L.length}, gap {g}, body {body}, writer {3 + K + 8} (K {K}), TOTAL {body + 3 + K + 8 + 2}"

namespace V
open St
-- (a) f saturated in GH, no clr f at round start
def HALTa : St := .seq (.ifz 15 (.ifz 3 (.inc 3) SK) SK) (.seq (.mv 16 0)
  (.seq (.rep 12 (.seq (.ifz 16 SK (.dec 16)) (.inc 0))) (.seq (.mv 0 16)
  (.seq (.clr 6) (.clr 10)))))
def STARTa : St := .seq (.dec 9) (.ifz 9 HALTa
  (.seq (.inc 9) (.seq (.clr 10) (.seq (half 8 16 10) (.seq (.mv 8 16) (.seq (CT4.half' 9)
  (.ifz 6 (.add 6 5) SK)))))))
def STARTsa : St := .ifz 16 STARTa SK
def APPa : St := .seq CT4.HALFA (.ifzD 17 CT4.SYM STARTsa)
def RUNa : St := .seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9) (.seq STARTsa
  (.seq (.add 15 1) (.seq (.rep 15 (.seq (.inc 12) APPa))
  (.seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.seq (.clr 10) (.clr 12))))))))))
def GHa : St := .seq (.inc 5) (.seq (.mv 15 0) (.seq (.rep 15 (dbl 5 16)) (.rep 5 RUNa)))
def PASSa : St := .ifz 20 (.seq (.add 20 0) (.rep 20 (.seq (.ifz 16 GHa SK) (.ifz 16 GHa SK)))) SK
def ROUNDa : St := .seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq PASSa (.seq PASSa (.seq (.clr 0) (.inc 1)))))))
-- (b) like CT8 but c := 2x and a single GH per loop iteration (no wrapper)
def PASSb : St := .ifz 20 (.seq (.add 20 0) (.seq (dbl 20 16) (.rep 20 CT8.GH))) SK
def ROUNDb : St := .seq (.clr 3) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq PASSb (.seq PASSb (.seq (.clr 0) (.inc 1))))))))
end V

def mainEval1 : IO Unit := do
  evalRound "CT8 (base)" CT8.ROUND
  evalRound "a: f saturated, no clr f" V.ROUNDa
  evalRound "b: c := 2x, one GH per iteration" V.ROUNDb

def mainExpA : IO Unit := do
  let M := EV.mainOf V.ROUNDa
  let L := [1, 15, 12, 3, 8, 9, 5, 10, 16, 6, 25, 20, 0, 17]
  let g := (scanAll M L 3000000).1
  let _ ← exportProg (EV.progOf M L g) "C:/Users/User/AppData/Local/Temp/claude/26308d707d2ce903/01e5e2f4-4902-4207-a0ba-b90839efb17d/scratchpad/tm13.txt"
  IO.println s!"gap {g}"

def mainA16 : IO Unit := do
  evalRound "a with add temp = h (16)" V.ROUNDa (S := 16)
  -- semantic check of the desugared program with S = 16 (array interpreter on desugared St)
  let mut bad := 0
  for t in [1:7] do
    let r' := semA (IPT.desugar 16 V.ROUNDa) ((z.set! 1 t))
    let fl : Bool := r'[3]! != 0
    let ok : Bool := fl == CT8.ref t && r'[1]! == t + 1 && (List.range 26).all (fun i => i == 1 || i == 3 || r'[i]! == 0)
    if !ok then bad := bad + 1
  IO.println s!"desugared(S=16) round mismatches t=1..6: {bad}"

namespace V
def ROUND5 : St := .seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq PASSa (.seq PASSa (.seq (.clr 0) (.inc 1))))))))
def ref5 (t : ℕ) : Bool := Id.run do
  let mut f := false
  let mut x := 5
  for _ in [0:2] do
    let c := x
    for _ in [0:c] do
      for _ in [0:2] do
        let (y, g) := CT8.refGH x t; x := y; f := f || g
  return f
end V

def mainX5 : IO Unit := do
  evalRound "x5h nested" V.ROUND5 (S := 16)
  let mut bad := 0
  for t in [1:7] do
    let r' := semA (IPT.desugar 16 V.ROUND5) ((z.set! 1 t))
    let fl : Bool := r'[3]! != 0
    let ok : Bool := fl == V.ref5 t && r'[1]! == t + 1 && (List.range 26).all (fun i => i == 1 || i == 3 || r'[i]! == 0)
    if !ok then bad := bad + 1
  IO.println s!"round mismatches t=1..6: {bad}; ref flags {(List.range 6).map fun t => V.ref5 (t+1)}"

namespace V
open St
-- GH over codes of length <= 2^x: Mc := 2^(2^x) (POW applied twice through one shared loop)
def POWs : St := .ifz 16 (.rep 15 (dbl 5 16)) SK
def GHe : St := .seq (.inc 5) (.seq (.mv 15 0) (.seq POWs (.seq (.mv 15 5) (.seq (.inc 5)
  (.seq POWs (.rep 5 RUNa))))))
def PASSe : St := .ifz 20 (.seq (.add 20 0) (.rep 20 (.ifz 16 GHe SK))) SK
def ROUNDe : St := .seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq PASSe (.seq PASSe (.seq (.clr 0) (.inc 1))))))))
-- variant without wrappers where not needed
def GHe2 : St := .seq (.inc 5) (.seq (.mv 15 0) (.seq (.rep 15 (dbl 5 16)) (.seq (.mv 15 5) (.seq (.inc 5)
  (.seq (.rep 15 (dbl 5 16)) (.rep 5 RUNa))))))
def PASSe2 : St := .ifz 20 (.seq (.add 20 0) (.rep 20 GHe2)) SK
def ROUNDe2 : St := .seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq PASSe2 (.seq PASSe2 (.seq (.clr 0) (.inc 1))))))))
end V

def mainE : IO Unit := do
  evalRound "e1 shared-POW" V.ROUNDe (S := 16)
  evalRound "e2 plain" V.ROUNDe2 (S := 16)

namespace V
def ROUNDe3 : St := .seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq PASSe2 (.seq PASSe2 (.seq (.clr 0) (.inc 1))))))
/-- reference for GHe2: max halting microstep over codes < 2^(2^x) -/
def refGHe (x t : ℕ) : ℕ × Bool := CT8.refGH (2 ^ x) t
end V

def mainE3 : IO Unit := do
  evalRound "e3 x0=3" V.ROUNDe3 (S := 16)
  let mut bad := 0
  for x in [0:4] do
    for t in [1:10] do
      let r' := semA (IPT.desugar 16 V.GHe2) ((z.set! 0 x).set! 1 t)
      let (y, f) := V.refGHe x t
      let clean := (List.range 26).all (fun i => i ∈ [0,1,3] ∨ r'[i]! = 0)
      if !(r'[0]! = y ∧ (r'[3]! ≠ 0) = f ∧ clean) then bad := bad + 1
  IO.println s!"GHe2 vs reference (x <= 3, t <= 9): mismatches {bad}"

def mainSteps : IO Unit := do
  for n in [100000, 1000000, 10000000] do
    let (_, st, rd, c) := scanAll (EV.mainOfS 16 V.ROUNDe3) [1, 15, 12, 3, 8, 9, 5, 10, 6, 0, 16, 20, 17] n
    IO.println s!"abstract steps {st}: rounds completed {rd}, nonzero dnz {c}"

/-! ## W: Ok-compliant variant: a code register m (4) counts up; A := m, wrap A := m. -/
namespace W
open St
def addh (x y : ℕ) : St := .seq (.rep y (.seq (.inc x) (.inc 16))) (.rep 16 (.inc y))
def half' (u : ℕ) : St := .seq (half u 16 17) (.mv u 16)
def HALFA : St := .ifz 16 (half' 6) SK
def SYM : St := .seq HALFA (.ifz 10 (.clr 17) (.seq (.ifzD 17 SK (addh 8 9)) (dbl 9 16)))
def HALT : St := .seq (.ifz 15 (.ifz 3 (.inc 3) SK) SK) (.seq (.mv 16 0)
  (.seq (.rep 12 (.seq (.ifz 16 SK (.dec 16)) (.inc 0))) (.seq (.mv 0 16)
  (.seq (.clr 6) (.clr 10)))))
def START : St := .seq (.dec 9) (.ifz 9 HALT
  (.seq (.inc 9) (.seq (.clr 10) (.seq (half 8 16 10) (.seq (.mv 8 16) (.seq (half' 9)
  (.ifz 6 (addh 6 4) SK)))))))
def STARTs : St := .ifz 16 START SK
def APP : St := .seq HALFA (.ifzD 17 SYM STARTs)
def RUN : St := .seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9) (.seq STARTs
  (.seq (addh 15 1) (.seq (.rep 15 (.seq (.inc 12) APP))
  (.seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.seq (.clr 10) (.seq (.clr 12) (.inc 4)))))))))))
def GH : St := .seq (.inc 5) (.seq (.mv 15 0) (.seq (.rep 15 (dbl 5 16)) (.seq (.mv 15 5)
  (.seq (.inc 5) (.seq (.rep 15 (dbl 5 16)) (.seq (.rep 5 RUN) (.clr 4)))))))
def PASS : St := .ifz 20 (.seq (addh 20 0) (.rep 20 GH)) SK
def ROUND : St := .seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0)
  (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1))))))
end W

def mainW : IO Unit := do
  IO.println s!"okB 26 (W.ROUND) = {St.okB 26 W.ROUND}, okB 26 (V.ROUNDe3) = {St.okB 26 V.ROUNDe3}"
  evalRound "w m-register" W.ROUND (S := 26)
  let mut bad := 0
  for t in [1:5] do
    let r' := semA W.ROUND ((z.set! 1 t))
    let r2 := semA (IPT.desugar 16 V.ROUNDe3) ((z.set! 1 t))
    if !(r'[3]! == r2[3]! && r'[1]! == r2[1]! && (List.range 26).all (fun i => i == 1 || i == 3 || r'[i]! == 0)) then bad := bad + 1
  IO.println s!"W vs e3 rounds t=1..4: mismatches {bad}"

/-- Subterms violating `okB S` locally (prints constructor and registers). -/
def badOk (S : ℕ) : St → List String
  | .rep x b => (if St.wB b x then [s!"rep {x}: body writes {x}"] else []) ++ badOk S b
  | .ifzD x s t => (if St.wB t x then [s!"ifzD {x}: else-branch writes {x}"] else []) ++ badOk S s ++ badOk S t
  | .ifz _ s t => badOk S s ++ badOk S t
  | .seq a b => badOk S a ++ badOk S b
  | _ => []

/-! ## X: Ok-compliant 242 candidate (no m register):
 * flag after the fuel loop: halted at the last microstep <=> cnt = 0 (HALT consumes cnt,
   the spin re-increments it);
 * START halves P first (remainder into b, always 0), then D (remainder into b);
 * the wrap A := code reads the loop counter Mc (5): addh 6 5 inside rep 5 -- still a violation,
   kept to measure; see badOk. -/
namespace X
open St
def addh := W.addh
def half' := W.half'
def HALFA := W.HALFA
def SYM := W.SYM
def HALT : St := .seq (.mv 16 0)
  (.seq (.rep 12 (.seq (.ifz 16 SK (.dec 16)) (.inc 0))) (.seq (.mv 0 16)
  (.seq (.clr 6) (.clr 10))))
def START (src : ℕ) : St := .seq (.dec 9) (.ifz 9 HALT
  (.seq (.inc 9) (.seq (.clr 10) (.seq (half 9 16 10) (.seq (.mv 9 16)
  (.seq (half 8 16 10) (.seq (.mv 8 16) (.ifz 6 (addh 6 src) SK))))))))
def STARTs (src : ℕ) : St := .ifz 16 (START src) SK
def APP (src : ℕ) : St := .seq HALFA (.ifzD 17 SYM (STARTs src))
def RUNm (src : ℕ) (tail : St) : St := .seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9) (.seq (STARTs src)
  (.seq (addh 15 1) (.seq (.rep 15 (.seq (.inc 12) (APP src)))
  (.seq (.ifz 12 (.ifz 3 (.inc 3) SK) SK)
  (.seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.seq (.clr 10) (.seq (.clr 12) tail)))))))))))
-- (a) code = loop counter 5 (violates Ok at rep 5)
def GHa : St := .seq (.inc 5) (.seq (.mv 15 0) (.seq (.rep 15 (dbl 5 16)) (.seq (.mv 15 5)
  (.seq (.inc 5) (.seq (.rep 15 (dbl 5 16)) (.rep 5 (RUNm 5 .nop)))))))
-- (b) code register 4 counting up
def GHb : St := .seq (.inc 5) (.seq (.mv 15 0) (.seq (.rep 15 (dbl 5 16)) (.seq (.mv 15 5)
  (.seq (.inc 5) (.seq (.rep 15 (dbl 5 16)) (.seq (.rep 5 (RUNm 4 (.inc 4))) (.clr 4)))))))
def ROUNDof (GH : St) : St :=
  let PASS : St := .ifz 20 (.seq (addh 20 0) (.rep 20 GH)) SK
  .seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1))))))
end X

def mainXab : IO Unit := do
  IO.println s!"Xa violations {(badOk 26 (X.ROUNDof X.GHa)).eraseDups}; Xb violations {(badOk 26 (X.ROUNDof X.GHb)).eraseDups}, okB Xb {St.okB 26 (X.ROUNDof X.GHb)}"
  let mut bad := 0
  for x in [0:4] do
    for t in [1:10] do
      for G in [X.GHa, X.GHb] do
        let r' := semA G ((z.set! 0 x).set! 1 t)
        let (y, f) := V.refGHe x t
        let clean := (List.range 26).all (fun i => i ∈ [0,1,3] ∨ r'[i]! = 0)
        if !(r'[0]! = y ∧ (r'[3]! ≠ 0) = f ∧ clean) then bad := bad + 1
  IO.println s!"GH vs reference: mismatches {bad}"
  evalRound "Xa" (X.ROUNDof X.GHa) (S := 26)
  evalRound "Xb" (X.ROUNDof X.GHb) (S := 26)

namespace X
open St
/-- copy with an explicit clear of the temporary: restores y for every register state -/
def addc (x y : ℕ) : St := .seq (.clr 16) (W.addh x y)
def STARTc : St := .seq (.dec 9) (.ifz 9 HALT
  (.seq (.inc 9) (.seq (.clr 10) (.seq (half 9 16 10) (.seq (.mv 9 16)
  (.seq (half 8 16 10) (.seq (.mv 8 16) (.ifz 6 (addc 6 5) SK))))))))
def RUNc : St :=
  let STs : St := .ifz 16 STARTc SK
  let AP : St := .seq HALFA (.ifzD 17 SYM STs)
  .seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9) (.seq STs
  (.seq (addh 15 1) (.seq (.rep 15 (.seq (.inc 12) AP))
  (.seq (.ifz 12 (.ifz 3 (.inc 3) SK) SK)
  (.seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.seq (.clr 10) (.clr 12)))))))))))
def GHc : St := .seq (.inc 5) (.seq (.mv 15 0) (.seq (.rep 15 (dbl 5 16)) (.seq (.mv 15 5)
  (.seq (.inc 5) (.seq (.rep 15 (dbl 5 16)) (.rep 5 RUNc))))))
end X

def mainXc : IO Unit := do
  let mut bad := 0
  for x in [0:4] do
    for t in [1:10] do
      let r' := semA X.GHc ((z.set! 0 x).set! 1 t)
      let (y, f) := V.refGHe x t
      let clean := (List.range 26).all (fun i => i ∈ [0,1,3] ∨ r'[i]! = 0)
      if !(r'[0]! = y ∧ (r'[3]! ≠ 0) = f ∧ clean) then bad := bad + 1
  IO.println s!"GHc vs reference: mismatches {bad}; violations {(badOk 26 (X.ROUNDof X.GHc)).eraseDups}"
  evalRound "Xc" (X.ROUNDof X.GHc) (S := 26)

/-! ## 2026-12-02: variants of the 242 round (X.ROUNDof X.GHa = V2.ROUND) -/
namespace Y
open St
-- HALT variants
def HALTmax : St := X.HALT
/-- S1: x := x + cnt (sum instead of max), consuming cnt -/
def HALTsum : St := .seq (.rep 12 (.inc 0)) (.seq (.clr 6) (.clr 10))
/-- S3: no stop of the guest (it may re-halt; not tested against a reference) -/
def HALTsum3 : St := .rep 12 (.inc 0)
def START (H : St) : St := .seq (.dec 9) (.ifz 9 H
  (.seq (.inc 9) (.seq (.clr 10) (.seq (half 9 16 10) (.seq (.mv 9 16)
  (.seq (half 8 16 10) (.seq (.mv 8 16) (.ifz 6 (X.addh 6 5) SK))))))))
def RUN (H : St) (flagD : Bool) : St :=
  let STs : St := .ifz 16 (START H) SK
  let AP : St := .seq X.HALFA (.ifzD 17 X.SYM STs)
  let fl : St := if flagD then .ifzD 12 (.ifz 3 (.inc 3) SK) SK else .ifz 12 (.ifz 3 (.inc 3) SK) SK
  let cl : St := if flagD then .seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.clr 10)))
    else .seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.seq (.clr 10) (.clr 12))))
  .seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9) (.seq STs
  (.seq (X.addh 15 1) (.seq (.rep 15 (.seq (.inc 12) AP)) (.seq fl cl))))))
def GH (H : St) (flagD : Bool) : St := .seq (.inc 5) (.seq (.mv 15 0) (.seq (.rep 15 (dbl 5 16))
  (.seq (.mv 15 5) (.seq (.inc 5) (.seq (.rep 15 (dbl 5 16)) (.rep 5 (RUN H flagD)))))))
def ROUND (H : St) (flagD : Bool) : St := X.ROUNDof (GH H flagD)

def refGHs (sum : Bool) (x t : ℕ) : ℕ × Bool := Id.run do
  let mut y := 0
  let mut f := false
  for m in [0:2 ^ 2 ^ x] do
    match CT8.refRun m t with
    | some r => y := if sum then y + r else max y r; if r = t then f := true
    | none => pure ()
  return (y, f)
def ref (sum : Bool) (t : ℕ) : Bool := Id.run do
  let mut f := false
  let mut x := 3
  for _ in [0:2] do
    let c := x
    for _ in [0:c] do
      let (y, g) := refGHs sum x t; x := y; f := f || g
  return f
end Y

def testGH (name : String) (G : St) (sum : Bool) : IO Unit := do
  let mut bad := 0
  for x in [0:4] do
    for t in [1:10] do
      let r' := semA G ((z.set! 0 x).set! 1 t)
      let (y, f) := Y.refGHs sum x t
      let clean := (List.range 26).all (fun i => i ∈ [0,1,3] ∨ r'[i]! = 0)
      if !(r'[0]! = y ∧ (r'[3]! ≠ 0) = f ∧ clean) then bad := bad + 1
  IO.println s!"{name}: GH mismatches {bad}"

def refRun3 (m t : ℕ) : List ℕ := Id.run do
  -- halting events: first halt, then every END token read from the rest of A (no wrap)
  let mut A : List Bool := CT.bitsOf m
  let mut D : List Bool := []
  let mut b := true
  let mut cnt := 0
  let mut ev : List ℕ := []
  let mut halted := false
  for _ in [0:t] do
    cnt := cnt + 1
    let f := A.headD false; A := A.tail
    if f then
      if halted then ev := ev ++ [cnt]
      else match D with
      | [] => ev := ev ++ [cnt]; halted := true
      | x :: rest =>
        D := rest; b := x
        if A.all (· == false) then A := CT.bitsOf m
    else
      let c := A.headD false; A := A.tail
      if b && !halted then D := D ++ [c]
  return ev
def refGH3 (x t : ℕ) : ℕ × Bool := Id.run do
  let mut y := 0
  let mut f := false
  for m in [0:2 ^ 2 ^ x] do
    let ev := refRun3 m t
    y := y + ev.getLastD 0
    if ev.contains t then f := true
  return (y, f)

namespace Z
open St
structure Cfg where
  halt : St := Y.HALTsum
  fuelCount : Bool := false   -- rep 1 (inc 15; inc 12; APP); mv 1 15  instead of addh 15 1
  flagSat : Bool := true
  pow : ℕ := 0                 -- 0 base, 1 shared wrapper, 2 loop twice (counter 12)
  noCnt : Bool := false        -- no register 12: HALT flags on t-counter = 0, x += 15 (copy)
def HALTq : St := .seq (.ifz 1 (.inc 3) SK) (.seq (X.addh 0 15) (.seq (.clr 6) (.clr 10)))
def HALTq3 : St := .seq (.ifz 1 (.inc 3) SK) (X.addh 0 15)
def RUNq (c : Cfg) : St :=
  let STs : St := .ifz 16 (Y.START (if c.flagSat then HALTq else HALTq3)) SK
  let AP : St := .seq X.HALFA (.ifzD 17 X.SYM STs)
  let cl : St := .seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.clr 10)))
  .seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9) (.seq STs
    (.seq (.rep 1 (.seq (.inc 15) AP)) (.seq (.mv 1 15) cl)))))
def RUN (c : Cfg) : St := if c.noCnt then RUNq c else
  let STs : St := .ifz 16 (Y.START c.halt) SK
  let AP : St := .seq X.HALFA (.ifzD 17 X.SYM STs)
  let fl : St := if c.flagSat then .ifzD 12 (.ifz 3 (.inc 3) SK) SK else .ifzD 12 (.inc 3) SK
  let cl : St := .seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.clr 10)))
  let loop : St := if c.fuelCount then .seq (.rep 1 (.seq (.inc 15) (.seq (.inc 12) AP))) (.mv 1 15)
    else .seq (X.addh 15 1) (.rep 15 (.seq (.inc 12) AP))
  .seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9) (.seq STs (.seq loop (.seq fl cl)))))
def POW (c : Cfg) : St :=
  match c.pow with
  | 1 =>
    let W : St := .ifz 16 (.rep 15 (dbl 5 16)) SK
    .seq (.inc 5) (.seq (.mv 15 0) (.seq W (.seq (.mv 15 5) (.seq (.inc 5) W))))
  | 2 => .seq (.mv 5 0) (.seq (.inc 12) (.seq (.inc 12)
      (.rep 12 (.seq (.mv 15 5) (.seq (.inc 5) (.rep 15 (dbl 5 16)))))))
  | _ => .seq (.inc 5) (.seq (.mv 15 0) (.seq (.rep 15 (dbl 5 16))
      (.seq (.mv 15 5) (.seq (.inc 5) (.rep 15 (dbl 5 16))))))
def GH (c : Cfg) : St := .seq (POW c) (.rep 5 (RUN c))
def ROUND (c : Cfg) : St := X.ROUNDof (GH c)
end Z

def testZ (name : String) (c : Z.Cfg) : IO Unit := do
  let mut bad := 0
  for x in [0:4] do
    for t in [1:10] do
      let r' := semA (Z.GH c) ((z.set! 0 x).set! 1 t)
      let (y, f) := Y.refGHs true x t
      let clean := (List.range 26).all (fun i => i ∈ [0,1,3] ∨ r'[i]! = 0)
      if !(r'[0]! = y ∧ (r'[3]! ≠ 0) = f ∧ clean ∧ r'[1]! = t) then bad := bad + 1
  IO.println s!"{name}: GH mismatches {bad}, DAG {(IPS.nodesAux (.cons (IPT.compile 26 (.inc 1)) (.cons (IPT.compile 26 (Z.ROUND c)) IPS.endT)) []).length}, okB violations {(badOk 26 (Z.ROUND c)).eraseDups}"

/-- direct beep: leaf `inc 25` becomes a `beep` leaf; the round loop restarts by `cont 1`. -/
def beepify : IPT.T → IPT.T
  | .leaf (.inc 25) => .leaf .beep
  | .cons a b => .cons (beepify a) (beepify b)
  | u => u
def mainDB (R : St) : IPT.T :=
  .cons (IPT.compile 26 (.inc 1)) (.cons (beepify (IPT.compile 26 R)) (.leaf (.cont 1)))

def evalTree (name : String) (M : IPT.T) (extra : ℕ) (steps : ℕ := 200000) : IO Unit := do
  let (L, _) ← layoutSearch M (EV.lay0 M) steps
  let g := (scanAll M L 3000000).1
  let P := EV.progOf M L g
  let order := TM12.bfs P [.Wr 0] #[.Wr 0]
  let nW := order.toList.countP fun q => match q with | .Wr _ => true | _ => false
  let body := order.size - nW
  let K := max (L.length + 1) (g - 3)
  let _ ← exportProg P ("C:/Users/User/AppData/Local/Temp/claude/0dd015fa95ad6eee/87c5a1a4-8373-497e-b140-d386dfd6e677/scratchpad/ev_" ++ (name.takeWhile (· != ' ')) ++ ".txt")
  IO.println s!"layout {L}, writer K {K}"
  IO.println s!"{name}: DAG {(IPS.nodesAux M []).length}, regs {L.length}, gap {g}, body {body}, writer {3 + K + 8} (K {K}), TOTAL {body + 3 + K + 8 + extra}"

namespace DB
open St
/-- HALT with a direct beep (placeholder inc 25) when the fuel counter is 0. -/
def HALT1 : St := .seq (.ifz 1 (.inc 25) SK) (.seq (X.addh 0 15) (.seq (.clr 6) (.clr 10)))
def HALT3 : St := .seq (.ifz 1 (.inc 25) SK) (X.addh 0 15)
def RUN (H : St) : St :=
  let STs : St := .ifz 16 (Y.START H) SK
  let AP : St := .seq X.HALFA (.ifzD 17 X.SYM STs)
  let cl : St := .seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.clr 10)))
  .seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9) (.seq STs
    (.seq (.rep 1 (.seq (.inc 15) AP)) (.seq (.mv 1 15) cl)))))
def GH (H : St) : St := .seq (Z.POW {}) (.rep 5 (RUN H))
def ROUND (H : St) : St := X.ROUNDof (GH H)
end DB

namespace E
open St
structure Cfg where
  startHalf : Bool := false  -- START: halve P first, empty iff P becomes 0
  symFuse : Bool := false    -- SYM: D += P fused with P := 2P (shared second loop)
  initDirect : Bool := false -- RUN init: inc 10; inc 9; WRAPc  (no dummy START)
  noClrB : Bool := false     -- cleanup without clr 10 (b >= 1 counts as 1)
  passMv : Bool := false     -- PASS: rep 0 (inc 20; inc 15) instead of addh 20 0
  stop : Bool := false       -- DB1-style HALT (stop the guest)
def BEEPH : St := .ifz 1 (.inc 25) SK
def HALT (c : Cfg) : St := if c.stop then .seq BEEPH (.seq (X.addh 0 15) (.seq (.clr 6) (.clr 10)))
  else .seq BEEPH (X.addh 0 15)
def WRAPc : St := .ifz 6 (X.addh 6 5) SK
def START (c : Cfg) : St :=
  if c.startHalf then
    .seq (.clr 10) (.seq (half 9 16 10) (.seq (.mv 9 16) (.ifz 9 (HALT c)
      (.seq (half 8 16 10) (.seq (.mv 8 16) WRAPc)))))
  else Y.START (HALT c)
def SYM (c : Cfg) : St :=
  if c.symFuse then
    .seq X.HALFA (.ifz 10 (.clr 17) (.seq (.ifzD 17 (.rep 9 (.inc 16)) (.rep 9 (.seq (.inc 8) (.inc 16))))
      (.rep 16 (.seq (.inc 9) (.inc 9)))))
  else X.SYM
def RUN (c : Cfg) : St :=
  let STs : St := .ifz 16 (START c) SK
  let AP : St := .seq X.HALFA (.ifzD 17 (SYM c) STs)
  let cl : St := if c.noClrB then .seq (.clr 6) (.seq (.clr 8) (.clr 9))
    else .seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.clr 10)))
  let ini : St := if c.initDirect then .seq (.inc 10) (.seq (.inc 9) WRAPc)
    else .seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9) STs))
  .seq ini (.seq (.rep 1 (.seq (.inc 15) AP)) (.seq (.mv 1 15) cl))
def GH (c : Cfg) : St := .seq (Z.POW {}) (.rep 5 (RUN c))
def ROUND (c : Cfg) : St :=
  let G := GH c
  let PASS : St := if c.passMv then .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 G)) SK
    else .ifz 20 (.seq (X.addh 20 0) (.rep 20 G)) SK
  .seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1))))))
def dag (c : Cfg) : ℕ := (IPS.nodesAux (mainDB (ROUND c)) []).length
end E

/-- GH test against the event reference (stop = false: refRun3 events; stop = true: first halt). -/
def testE (name : String) (c : E.Cfg) : IO Unit := do
  let mut bad := 0
  for x in [0:4] do
    for t in [1:12] do
      -- GH input: x in register 0 (POW starts with inc 5; mv 15 0)
      let r' := semA (E.GH c) ((z.set! 0 x).set! 1 t)
      let mut y := 0
      let mut h := 0
      for m in [0:2 ^ 2 ^ x] do
        let ev := refRun3 m t
        let ev := if c.stop then ev.take 1 else ev
        y := y + ev.foldl (· + ·) 0
        h := h + ev.count t
      let clean := (List.range 26).all (fun i => i ∈ [0,1,25,10] ∨ r'[i]! = 0)
      if !(r'[0]! = y ∧ r'[25]! = h ∧ clean ∧ r'[1]! = t) then bad := bad + 1
  IO.println s!"{name}: GH mismatches {bad}, DAG {E.dag c}"

namespace E
open St
def PASSof (c : Cfg) : St := .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 (GH c))) SK
def TAIL : St := .seq (.inc 1) (.seq (.inc 0) (.seq (.inc 0) (.inc 0)))
/-- round starting with the passes; x := 3 and t := t + 1 at the end (also the INIT) -/
def ROUND2 (c : Cfg) : St := .seq (PASSof c) (.seq (PASSof c) (.seq (.clr 0) TAIL))
def main2 (c : Cfg) : IPT.T :=
  .cons (IPT.compile 26 TAIL) (.cons (beepify (IPT.compile 26 (ROUND2 c))) (.leaf (.cont 1)))
end E

def zruns : IPT.T → List Bool → List (List Bool × String)
  | .leaf l, q => if IPS.maxZ (.leaf l) q ≥ 3 then [(q, s!"{repr l}")] else []
  | .cons a b, q => zruns a (q ++ [false]) ++ zruns b (q ++ [true])
  | _, _ => []
namespace E
open St
def ROUND3 (c : Cfg) : St := .seq TAIL (.seq (PASSof c) (.seq (PASSof c) (.clr 0)))
def main3 (c : Cfg) : IPT.T := .cons (beepify (IPT.compile 26 (ROUND3 c))) (.leaf (.cont 1))
end E
namespace E
open St
def ROUND4 (c : Cfg) : St := .seq (.ifz 16 TAIL SK) (.seq (PASSof c) (.seq (PASSof c) (.clr 0)))
def main4 (c : Cfg) : IPT.T := .cons (beepify (IPT.compile 26 (ROUND4 c))) (.leaf (.cont 1))
-- E3c-like but INIT = TAIL and ROUND = PASS; PASS; clr 0; inc 1; inc 0 x3 with the first PASS
-- reached through a cont-free spine: main = cons TAIL (cons ROUND (cont 1))
end E
namespace NR
open St
/-- read A's low bit by toggling b (register 10); no register r -/
def H : St := .ifz 16 (.seq (half 6 16 10) (.mv 6 16)) SK
def START (stop : Bool) : St := E.START (E.Cfg.mk true false true true true stop)
def STs (stop : Bool) : St := .ifz 16 (START stop) SK
def AP (stop : Bool) : St := .ifz 10
  (.seq H (.ifzD 10 (.seq H (.clr 10)) (STs stop)))
  (.seq H (.ifz 10 (STs stop) (.seq H (.seq (.ifz 10 (.seq (X.addh 8 9) (.inc 10)) SK) (dbl 9 16)))))
def RUN (stop : Bool) : St :=
  let cl : St := .seq (.clr 6) (.seq (.clr 8) (.clr 9))
  let ini : St := .seq (.inc 10) (.seq (.inc 9) E.WRAPc)
  .seq ini (.seq (.rep 1 (.seq (.inc 15) (AP stop))) (.seq (.mv 1 15) cl))
def GH (stop : Bool) : St := .seq (Z.POW {}) (.rep 5 (RUN stop))
def PASS (stop : Bool) : St := .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 (GH stop))) SK
def ROUND2 (stop : Bool) : St := .seq (PASS stop) (.seq (PASS stop) (.seq (.clr 0) E.TAIL))
def main2 (stop : Bool) : IPT.T :=
  .cons (IPT.compile 26 E.TAIL) (.cons (beepify (IPT.compile 26 (ROUND2 stop))) (.leaf (.cont 1)))
end NR

def testGHg (name : String) (G : St) (stop : Bool) : IO Unit := do
  let mut bad := 0
  for x in [0:4] do
    for t in [1:12] do
      let r' := semA G ((z.set! 0 x).set! 1 t)
      let mut y := 0
      let mut h := 0
      for m in [0:2 ^ 2 ^ x] do
        let ev := refRun3 m t
        let ev := if stop then ev.take 1 else ev
        y := y + ev.foldl (· + ·) 0
        h := h + ev.count t
      let clean := (List.range 26).all (fun i => i ∈ [0,1,25,10] ∨ r'[i]! = 0)
      if !(r'[0]! = y ∧ r'[25]! = h ∧ clean ∧ r'[1]! = t) then bad := bad + 1
  IO.println s!"{name}: GH mismatches {bad}"

namespace E
open St
def TAIL2 : St := .seq (.inc 1) (.seq (.inc 0) (.inc 0))
def main5 (c : Cfg) : IPT.T :=
  .cons (IPT.compile 26 TAIL2) (.cons (beepify (IPT.compile 26
    (.seq (PASSof c) (.seq (PASSof c) (.seq (.clr 0) TAIL2))))) (.leaf (.cont 1)))
end E
namespace E
open St
/-- INIT without t := 1 (round 0 has no fuel: quiet) -/
def main6 (c : Cfg) : IPT.T :=
  .cons (IPT.compile 26 (.seq (.inc 0) (.inc 0))) (.cons (beepify (IPT.compile 26
    (.seq (PASSof c) (.seq (PASSof c) (.seq (.clr 0) TAIL2))))) (.leaf (.cont 1)))
end E
namespace E
open St
def main7 (c : Cfg) : IPT.T := .cons (beepify (IPT.compile 26
    (.seq TAIL2 (.seq (PASSof c) (.seq (PASSof c) (.clr 0)))))) (.leaf (.cont 1))
def main8 (c : Cfg) : IPT.T := .cons (beepify (IPT.compile 26
    (.seq (.inc 0) (.seq (.inc 0) (.seq (PASSof c) (.seq (PASSof c) (.seq (.clr 0) (.inc 1)))))))) (.leaf (.cont 1))
end E
namespace E
open St
/-- first pass set up directly (c = 15 = 2), no ifz wrapper; the GH loop is shared -/
def main9 (c : Cfg) : IPT.T := .cons (beepify (IPT.compile 26
    (.seq (.inc 20) (.seq (.inc 20) (.seq (.inc 15) (.seq (.inc 15) (.seq (.rep 20 (GH c))
     (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.seq (.rep 20 (GH c)) (.seq (.clr 0) (.inc 1))))))))))) (.leaf (.cont 1))
end E
/-- layout search with swaps and insertions, from several starts -/
def layoutSearch2 (T : IPT.T) (starts : List (List ℕ)) (steps : ℕ) : IO (List ℕ × ℕ) := do
  let eval := fun (L : List ℕ) => (scanAll T L steps).1
  let mut gbest := 1000
  let mut gL : List ℕ := []
  for L0 in starts do
    let mut L := L0
    let mut best := eval L
    let mut improved := true
    while improved do
      improved := false
      for i in [0:L.length] do
        for j in [0:L.length] do
          if i != j then
            let x := L[i]!
            let L' := (L.eraseIdx i).insertIdx j x
            let v := eval L'
            if v < best then
              best := v; L := L'; improved := true
    IO.println s!"  start {L0} -> {best}: {L}"
    if best < gbest then gbest := best; gL := L
  return (gL, gbest)

def evalTree2 (name : String) (M : IPT.T) (steps : ℕ := 200000) : IO Unit := do
  let L0 := EV.lay0 M
  let starts := [L0, L0.reverse, (L0.drop 5) ++ (L0.take 5), (L0.drop 3) ++ (L0.take 3)]
  let (L, _) ← layoutSearch2 M starts steps
  let g := (scanAll M L 3000000).1
  let P := EV.progOf M L g
  let order := TM12.bfs P [.Wr 0] #[.Wr 0]
  let nW := order.toList.countP fun q => match q with | .Wr _ => true | _ => false
  let body := order.size - nW
  let K := max (L.length + 1) (g - 3)
  IO.println s!"{name}: DAG {(IPS.nodesAux M []).length}, regs {L.length}, gap {g}, body {body}, writer {3 + K + 8}, TOTAL {body + 3 + K + 8}, layout {L}"

def profile (T : IPT.T) (L : List ℕ) (maxSteps lim : ℕ) : IO Unit := do
  let mut arr : Array ℕ := Array.replicate 26 0
  let mut p : List Bool := []
  let mut cnt := 0
  for st in [0:maxSteps] do
    let nd := needT T L p
    if nd > lim + 2 * cnt then
      let (l, q) := IPT.descend T p
      IO.println s!"step {st}: need {nd}, cnt {cnt}, need-2cnt {nd - 2*cnt}, leaf {repr l}, depth {q.length}"
    match IPT.descend T p with
    | (.exit _, _) => p := [true]
    | (l, _) =>
      let gr := match l with
        | .dnz x => if arr[x]! = 0 then 0 else 1
        | _ => 0
      let a0 := arr
      match IPT.step T ⟨p, fun i => a0[i]!⟩ with
      | none => break
      | some (c', _) =>
        arr := (List.range 26).toArray.map c'.r
        p := c'.p; cnt := cnt + gr
partial def substSt (a b : St) : St → St := fun s =>
  if s == a then b else match s with
  | .seq x y => .seq (substSt a b x) (substSt a b y)
  | .rep x y => .rep x (substSt a b y)
  | .ifz x y z => .ifz x (substSt a b y) (substSt a b z)
  | .ifzD x y z => .ifzD x (substSt a b y) (substSt a b z)
  | s => s
def roundI (c : E.Cfg) : St :=
  .seq (.inc 0) (.seq (.inc 0) (.seq (E.PASSof c) (.seq (E.PASSof c) (.seq (.clr 0) (.inc 1)))))
def dagR (R : St) : ℕ := (IPS.nodesAux (.cons (beepify (IPT.compile 26 R)) (.leaf (.cont 1))) []).length
namespace NR2
open St
def H : St := NR.H
def STs (stop : Bool) : St := NR.STs stop
def SKIPM (stop : Bool) : St := .seq H (.ifzD 10 (.seq H (.clr 10)) (STs stop))
def APPM (stop : Bool) : St := .seq (.clr 10) (.seq H (.ifz 10
  (.seq H (.seq (.ifz 10 (.inc 10) (X.addh 8 9)) (dbl 9 16))) (STs stop)))
def AP (stop : Bool) : St := .ifz 10 (SKIPM stop) (APPM stop)
def RUN (stop : Bool) : St :=
  let cl : St := .seq (.clr 6) (.seq (.clr 8) (.clr 9))
  let ini : St := .seq (.inc 10) (.seq (.inc 9) E.WRAPc)
  .seq ini (.seq (.rep 1 (.seq (.inc 15) (AP stop))) (.seq (.mv 1 15) cl))
def GH (stop : Bool) : St := .seq (Z.POW {}) (.rep 5 (RUN stop))
def PASS (stop : Bool) : St := .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 (GH stop))) SK
def main8 (stop : Bool) : IPT.T := .cons (beepify (IPT.compile 26
    (.seq (.inc 0) (.seq (.inc 0) (.seq (PASS stop) (.seq (PASS stop) (.seq (.clr 0) (.inc 1)))))))) (.leaf (.cont 1))
end NR2
namespace NR3
open St
def H : St := NR.H
def STs (stop : Bool) : St := NR.STs stop
def APPM (stop : Bool) : St := .seq H (.ifz 10
  (.seq H (.seq (.ifz 10 (.inc 10) (X.addh 8 9)) (dbl 9 16))) (STs stop))
def AP (stop : Bool) : St := .ifzD 10 (NR2.SKIPM stop) (APPM stop)
def RUN (stop : Bool) : St :=
  let cl : St := .seq (.clr 6) (.seq (.clr 8) (.clr 9))
  let ini : St := .seq (.inc 10) (.seq (.inc 9) E.WRAPc)
  .seq ini (.seq (.rep 1 (.seq (.inc 15) (AP stop))) (.seq (.mv 1 15) cl))
def GH (stop : Bool) : St := .seq (Z.POW {}) (.rep 5 (RUN stop))
def PASS (stop : Bool) : St := .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 (GH stop))) SK
def main8 (stop : Bool) : IPT.T := .cons (beepify (IPT.compile 26
    (.seq (.inc 0) (.seq (.inc 0) (.seq (PASS stop) (.seq (PASS stop) (.seq (.clr 0) (.inc 1)))))))) (.leaf (.cont 1))
end NR3
namespace NR4
open St
def H : St := NR.H
def HALT (stop : Bool) : St := E.HALT (E.Cfg.mk true false true true true stop)
/-- START without clr b (b = 0 at every call) -/
def START (stop : Bool) : St := .seq (half 9 16 10) (.seq (.mv 9 16) (.ifz 9 (HALT stop)
      (.seq (half 8 16 10) (.seq (.mv 8 16) E.WRAPc))))
def STs (stop : Bool) : St := .ifz 16 (START stop) SK
def SKIPM (stop : Bool) : St := .seq H (.ifzD 10 (.seq H (.clr 10)) (STs stop))
def APPM (stop : Bool) : St := .seq H (.ifzD 10
  (.seq H (.seq (.ifz 10 (.inc 10) (X.addh 8 9)) (dbl 9 16))) (STs stop))
def AP (stop : Bool) : St := .ifzD 10 (SKIPM stop) (APPM stop)
def RUN (stop : Bool) : St :=
  let cl : St := .seq (.clr 6) (.seq (.clr 8) (.clr 9))
  let ini : St := .seq (.inc 10) (.seq (.inc 9) E.WRAPc)
  .seq ini (.seq (.rep 1 (.seq (.inc 15) (AP stop))) (.seq (.mv 1 15) cl))
def GH (stop : Bool) : St := .seq (Z.POW {}) (.rep 5 (RUN stop))
def PASS (stop : Bool) : St := .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 (GH stop))) SK
def ROUND (stop : Bool) : St :=
  .seq (.inc 0) (.seq (.inc 0) (.seq (PASS stop) (.seq (PASS stop) (.seq (.clr 0) (.inc 1)))))
def main8 (stop : Bool) : IPT.T := .cons (beepify (IPT.compile 26 (ROUND stop))) (.leaf (.cont 1))
end NR4
namespace NR5
open St
def POWa : St := .seq (.mv 0 15) (.seq (.inc 15) (.seq (.rep 0 (dbl 15 16)) (.seq (.inc 5) (.rep 15 (dbl 5 16)))))
def POWb : St := .seq (.inc 15) (.seq (.rep 0 (dbl 15 16)) (.seq (.inc 5) (.rep 15 (dbl 5 16))))
def GH (P : St) : St := .seq P (.rep 5 (NR4.RUN false))
def ROUNDa : St :=
  let PASS : St := .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 (GH POWa))) SK
  .seq (.inc 0) (.seq (.inc 0) (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1)))))
def ROUNDb : St :=
  let PASS : St := .ifz 20 (.seq (X.addh 20 0) (.rep 20 (GH POWb))) SK
  .seq (.inc 0) (.seq (.inc 0) (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1)))))
end NR5
namespace NR6
open St
def POW1 : St := .seq (.inc 5) (.seq (.mv 15 0) (.rep 15 (dbl 5 16)))
def GH : St := .seq POW1 (.rep 5 (NR4.RUN false))
def ROUND : St :=
  let PASS : St := .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 GH)) SK
  .seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1)))))))
def main8 : IPT.T := .cons (beepify (IPT.compile 26 ROUND)) (.leaf (.cont 1))
end NR6
namespace NR7
open St
def G : St := NR4.GH false
def ROUNDj : St := .seq (.inc 20) (.seq (.inc 20) (.seq (.inc 15) (.seq (.inc 15) (.seq (.rep 20 G)
     (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.seq (.rep 20 G) (.seq (.clr 0) (.inc 1))))))))
-- variant: t incremented first
def ROUNDk : St := .seq (.inc 1) (.seq (.inc 20) (.seq (.inc 15) (.seq (.inc 20) (.seq (.inc 15) (.seq (.rep 20 G)
     (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.seq (.rep 20 G) (.clr 0))))))))
def mk (R : St) : IPT.T := .cons (beepify (IPT.compile 26 R)) (.leaf (.cont 1))
end NR7
namespace NR8
open St
/-- RUN with a provable init (every RUN restores Mc for all register states) -/
def RUNi (ini : St) : St :=
  let cl : St := .seq (.clr 6) (.seq (.clr 8) (.clr 9))
  .seq ini (.seq (.rep 1 (.seq (.inc 15) (NR4.AP false))) (.seq (.mv 1 15) cl))
def iniA : St := .seq (.inc 10) (.seq (.inc 9) (.seq (.mv 6 16) E.WRAPc))
def iniB : St := .seq (.inc 6) (.seq (.inc 8) (.seq (.inc 9) (.inc 9)))
def iniC : St := .seq (.inc 8) (.seq (.inc 9) (.seq (.inc 9) (NR4.STs false)))
def GH (ini : St) : St := .seq (Z.POW {}) (.rep 5 (RUNi ini))
def ROUND (ini : St) : St :=
  let PASS : St := .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 (GH ini))) SK
  .seq (.inc 0) (.seq (.inc 0) (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1)))))
def mk (ini : St) : IPT.T := .cons (beepify (IPT.compile 26 (ROUND ini))) (.leaf (.cont 1))
end NR8

/-- GH test with events shifted by `d` microsteps (dummy first microstep) -/
def testGHd (name : String) (G : St) (d : ℕ) : IO Unit := do
  let mut bad := 0
  for x in [0:4] do
    for t in [1:12] do
      let r' := semA G ((z.set! 0 x).set! 1 t)
      let mut y := 0
      let mut h := 0
      for m in [0:2 ^ 2 ^ x] do
        let ev := (refRun3 m (t - d)).map (· + d)
        y := y + ev.foldl (· + ·) 0
        h := h + ev.count t
      let clean := (List.range 26).all (fun i => i ∈ [0,1,25,10] ∨ r'[i]! = 0)
      if !(r'[0]! = y ∧ r'[25]! = h ∧ clean ∧ r'[1]! = t) then bad := bad + 1
  IO.println s!"{name}: GH mismatches {bad}"

namespace NR9
open St
def ROUND3 : St :=
  let PASS : St := .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 (NR8.GH NR8.iniA))) SK
  .seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1))))))
/-- x0 = 2 with three passes -/
def ROUNDp3 : St :=
  let PASS : St := .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 (NR8.GH NR8.iniA))) SK
  .seq (.inc 0) (.seq (.inc 0) (.seq PASS (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1))))))
def mk (R : St) : IPT.T := .cons (beepify (IPT.compile 26 R)) (.leaf (.cont 1))
end NR9
namespace NRA
open St
def H : St := NR.H
def START : St := NR4.START false
def STs : St := .ifz 16 START SK
def SKIPM : St := .seq H (.ifzD 10 (.seq H (.clr 10)) STs)
def APPMa : St := .seq H (.ifzD 10
  (.seq H (.seq (.ifz 10 (.inc 10) (X.addh 8 9)) (dbl 9 16))) STs)
def APPMb : St := .seq H (.ifzD 10
  (.seq H (.seq (.rep 10 (X.addh 8 9)) (.seq (.inc 10) (dbl 9 16)))) STs)
def APPMc : St := .seq H (.ifzD 10
  (.seq H (.seq (.ifzD 10 SK (X.addh 8 9)) (.seq (.inc 10) (dbl 9 16)))) STs)
def RUN (APPM : St) : St :=
  let AP : St := .ifzD 10 SKIPM APPM
  .seq (.inc 10) (.seq (.inc 9) (.seq (.mv 6 16) (.seq E.WRAPc (.seq (.rep 1 (.seq (.inc 15) AP))
    (.seq (.mv 1 15) (.seq (.clr 6) (.seq (.clr 8) (.clr 9))))))))
def GH (APPM : St) : St := .seq (Z.POW {}) (.rep 5 (RUN APPM))
def ROUND (APPM : St) : St :=
  let PASS : St := .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 (GH APPM))) SK
  .seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq PASS (.seq PASS (.seq (.clr 0) (.inc 1))))))
end NRA
def staticFB (L : List ℕ) : IPT.T → List Bool → ℕ
  | .leaf l, q => match l with
    | .inc x | .dnz x => q.length + (L.length - L.idxOf x) + 3
    | .brk _ | .cont _ => q.length
    | .beep => q.length + 1
    | _ => 0
  | .cons a b, q => max (staticFB L a (q ++ [false])) (staticFB L b (q ++ [true]))
  | _, _ => 0
def needB (T : IPT.T) (L : List ℕ) (p : List Bool) : ℕ :=
  match IPT.descend T p with
  | (.inc x, q) | (.dnz x, q) => q.length + (L.length - L.idxOf x) + 3
  | (.brk _, q) | (.cont _, q) => q.length
  | (.beep, q) => q.length + 1
  | _ => 0
def mainOldNRA : IO Unit := do
  let M := NR9.mk BBB.V3.ROUND
  let L := [10, 6, 8, 1, 16, 5, 9, 20, 15, 0]
  let Fs := staticFB L M []
  IO.println s!"Fstat {Fs}, Z {IPS.maxZ M []}, DAG {(IPS.nodesAux M []).length}"
  let mut arr : Array ℕ := Array.replicate 27 0
  let mut p : List Bool := []
  let mut cnt := 0
  let mut ok := true
  for st in [0:100000] do
    let F := 14 + 2 * cnt
    if F ≥ Fs then
      IO.println s!"F >= Fstat after {st} steps, cnt {cnt}, path {p}, ok {ok}"
      break
    if needB M L p > F then ok := false
    let gr := match IPT.descend M p with
      | (.dnz x, _) => if arr[x]! = 0 then 0 else 1
      | _ => 0
    let a0 := arr
    match IPT.step M ⟨p, fun i => a0[i]!⟩ with
    | none => IO.println "stuck"; break
    | some (c', b) =>
      if b then IO.println s!"beep at step {st}"
      arr := (List.range 27).toArray.map c'.r
      p := c'.p; cnt := cnt + gr

namespace Prof
open BBB.V3
def cnt (s : St) : ℕ := (IPS.nodesAux (IPT.compile 26 s) []).length
def mainProf : IO Unit := do
  for (n, s) in [("H", BBB.V3.H), ("WRAP", BBB.V3.WRAP), ("HALT", BBB.V3.HALT), ("START", BBB.V3.START), ("STs", BBB.V3.STs),
      ("SKIPM", BBB.V3.SKIPM), ("APPM", BBB.V3.APPM), ("AP", BBB.V3.AP), ("MICRO", BBB.V3.MICRO), ("RUN", BBB.V3.RUN),
      ("POW", BBB.V3.POW), ("GH", BBB.V3.GH), ("PASS", BBB.V3.PASS), ("ROUND", BBB.V3.ROUND)] do
    IO.println s!"{n}: {cnt s}"
end Prof

namespace G1
open St
abbrev SK := BBB.V3.SK
abbrev WRAP := BBB.V3.WRAP
abbrev HALT := BBB.V3.HALT
abbrev HH := BBB.V3.H
abbrev POW := BBB.V3.POW
def sq : List St → St
  | [] => .nop | [a] => a | a :: l => .seq a (sq l)
-- g register 11: 0 skip/f, 1 append/f, 2 skip/c, 3 append/c
def START : St := sq [half 9 16 11, .mv 9 16, .ifz 9 HALT (sq [half 8 16 11, .mv 8 16, WRAP])]
def S0 : St := .ifzD 10 (sq [.inc 11, .inc 11]) START
def S1 : St := .ifzD 10 (sq [.inc 11, .inc 11, .inc 11]) START
def S2 : St := .ifzD 10 SK SK
def S3 : St := sq [.ifzD 10 SK (BBB.V2.addh 8 9), dbl 9 16, .inc 11]
def MICRO : St := sq [.inc 15, HH, .ifzD 11 S0 (.ifzD 11 S1 (.ifzD 11 S2 S3))]
def RUN : St := sq [.inc 11, .inc 9, .mv 6 16, WRAP, .rep 1 MICRO, .mv 1 15, .clr 6, .clr 8, .clr 9, .clr 11]
def GH : St := .seq POW (.rep 5 RUN)
def PASS : St := .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 GH)) SK
def ROUND : St := sq [.inc 0, .inc 0, .inc 0, PASS, PASS, .clr 0, .inc 1]
end G1
namespace G2
open St
abbrev SK := BBB.V3.SK
abbrev WRAP := BBB.V3.WRAP
abbrev HALT := BBB.V3.HALT
abbrev HH := BBB.V3.H
abbrev POW := BBB.V3.POW
def sq := G1.sq
def incs (r n : Nat) : St := sq (List.replicate n (.inc r))
-- counter-machine guest: u 8, v 9, skip k 11, mode m 12
def F : St := .ifzD 10 (incs 12 1) (incs 12 2)
def RI : St := .ifzD 10 (.inc 8) (.inc 9)
def RD : St := .ifzD 10 (.ifzD 8 (incs 12 3) (incs 12 4)) (.ifzD 9 (incs 12 3) (incs 12 4))
def C : St := .ifzD 10 (.ifz 11 HALT SK) (sq [.inc 11, incs 12 3])
def S : St := .ifzD 10 SK (incs 12 4)
def MODE : St := .ifzD 12 F (.ifzD 12 RI (.ifzD 12 RD (.ifzD 12 C S)))
def MICRO : St := sq [.inc 15, WRAP, HH, .ifzD 11 MODE (.clr 10)]
def RUN : St := sq [.mv 6 16, .rep 1 MICRO, .mv 1 15, .clr 6, .clr 8, .clr 9, .clr 11, .clr 12]
def GH : St := .seq POW (.rep 5 RUN)
def PASS : St := .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 GH)) SK
def ROUND : St := sq [.inc 0, .inc 0, .inc 0, PASS, PASS, .clr 0, .inc 1]
end G2
namespace G3
open St
-- pc-dispatched fixed register program: pc 12 (unary, consumed by the dispatch), regs 30..37
-- instr i: (.inl (r, next)) = inc r; goto next | (.inr (r, nz, z)) = dec r: nz / zero
def setpc (j : Nat) : St := G1.sq (List.replicate j (.inc 12))
def body : (Nat × Nat) ⊕ (Nat × Nat × Nat) → St
  | .inl (r, j) => .seq (.inc r) (setpc j)
  | .inr (r, a, b) => .ifzD r (setpc b) (setpc a)
def disp : List ((Nat × Nat) ⊕ (Nat × Nat × Nat)) → St
  | [] => .nop | [i] => body i | i :: l => .ifzD 12 (body i) (disp l)
-- a 22-instruction program with 8 registers (shape of Korec's U22; targets pseudo-random)
def prog : List ((Nat × Nat) ⊕ (Nat × Nat × Nat)) :=
  (List.range 22).map fun i =>
    if i % 3 = 0 then .inl (30 + i % 8, (7 * i + 3) % 22)
    else .inr (30 + (i * 5) % 8, (i + 1) % 22, (11 * i + 5) % 22)
def MICRO : St := G1.sq [.inc 15, disp prog]
end G3
namespace G4
open St
abbrev SK := BBB.V3.SK
def sq := G1.sq
-- native ops (placeholders for DAG counting): halfB u z o = halve u, branch on the remainder
def halfB (u : Nat) (z o : St) : St := .ifzD (100 + u) z o
def dblN (u : Nat) : St := .inc (200 + u)
def addh := BBB.V2.addh
def WRAP : St := .ifz 6 (addh 6 5) SK
def HALT : St := .seq (.ifz 1 (.inc 25) SK) (addh 0 15)
def START : St := halfB 9 (.ifz 9 HALT (sq [halfB 8 SK (.inc 10), WRAP])) HALT
def SKIPM : St := halfB 6 (halfB 6 SK SK) START
def APPM : St := halfB 6 (sq [halfB 6 SK (addh 8 9), .inc 10, dblN 9]) START
def AP : St := .ifzD 10 SKIPM APPM
def MICRO : St := .seq (.inc 15) AP
def RUN : St := sq [.inc 10, .inc 9, .mv 6 16, WRAP, .rep 1 MICRO, .mv 1 15, .clr 6, .clr 8, .clr 9]
def POW : St := sq [.inc 5, .mv 15 0, .rep 15 (dblN 5), .mv 15 5, .inc 5, .rep 15 (dblN 5)]
def GH : St := .seq POW (.rep 5 RUN)
def PASS : St := .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 GH)) SK
def ROUND : St := sq [.inc 0, .inc 0, .inc 0, PASS, PASS, .clr 0, .inc 1]
end G4
namespace G5
open St BBB.V3
def HALT2 : St := .ifz 1 (.seq (.inc 25) (BBB.V2.addh 0 15)) (BBB.V2.addh 0 15)
def HALTb : St := .seq (BBB.V2.addh 0 15) (.ifz 1 (.inc 25) BBB.V3.SK)
def dag (R : St) : Nat := (IPS.nodesAux (NR9.mk R) []).length
partial def beepPaths : IPT.T → List Bool → List (List Bool)
  | .leaf .beep, q => [q]
  | .cons a b, q => beepPaths a (q ++ [false]) ++ beepPaths b (q ++ [true])
  | _, _ => []
end G5
namespace G6
open St
-- mode m = 10 (persistent), read bit b = 11 (0 between microsteps)
abbrev SK := BBB.V3.SK
abbrev WRAP := BBB.V3.WRAP
abbrev HALT := BBB.V3.HALT
def sq := G1.sq
def H : St := .ifz 16 (.seq (half 6 16 11) (.mv 6 16)) SK
def START : St := sq [.clr 10, half 9 16 10, .mv 9 16, .ifz 9 HALT (sq [half 8 16 10, .mv 8 16, WRAP])]
def STs : St := .ifz 16 START SK
def C : St := sq [H, .ifz 10 (.clr 11) (sq [.ifzD 11 SK (BBB.V2.addh 8 9), dbl 9 16])]
def MICRO : St := sq [.inc 15, H, .ifzD 11 C STs]
def RUN : St := sq [.inc 10, .inc 9, .mv 6 16, WRAP, .rep 1 MICRO, .mv 1 15, .clr 6, .clr 8, .clr 9]
def GH : St := .seq BBB.V3.POW (.rep 5 RUN)
def PASS : St := .ifz 20 (.seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 GH)) SK
def ROUND : St := sq [.inc 0, .inc 0, .inc 0, PASS, PASS, .clr 0, .inc 1]
end G6
namespace G7
open St
abbrev SK := BBB.V3.SK
def H0 : St := .seq (half 6 16 10) (.mv 6 16)
def R1 : St := substSt BBB.V3.H H0 BBB.V3.ROUND
def R2 : St := substSt BBB.V3.STs BBB.V3.START BBB.V3.ROUND
def R3 : St := substSt BBB.V3.STs BBB.V3.START R1
def G1' : St := substSt BBB.V3.H H0 BBB.V3.GH
def G3' : St := substSt BBB.V3.STs BBB.V3.START G1'
end G7
namespace G8
open St
def sq := G1.sq
def PASSng : St := .seq (.rep 0 (.seq (.inc 20) (.inc 15))) (.rep 20 BBB.V3.GH)
def RUNa : St := sq [.inc 9, .inc 10, .mv 6 16, BBB.V3.WRAP, .rep 1 BBB.V3.MICRO, .mv 1 15, .clr 6, .clr 8, .clr 9]
def RUNb : St := sq [.mv 6 16, BBB.V3.WRAP, .inc 10, .inc 9, .rep 1 BBB.V3.MICRO, .mv 1 15, .clr 6, .clr 8, .clr 9]
def RUNc : St := sq [.inc 10, .inc 9, .mv 6 16, BBB.V3.WRAP, .rep 1 BBB.V3.MICRO, .mv 1 15, .clr 9, .clr 8, .clr 6]
def RUNd : St := sq [.inc 10, .inc 9, .mv 6 16, BBB.V3.WRAP, .rep 1 BBB.V3.MICRO, .mv 1 15, .clr 8, .clr 6, .clr 9]
def SKIPMa : St := .seq BBB.V3.H (.ifzD 10 (.seq BBB.V3.H (.ifzD 10 BBB.V3.SK BBB.V3.SK)) BBB.V3.STs)
def ROUNDa : St := sq [.inc 0, .inc 0, .inc 0, BBB.V3.PASS, BBB.V3.PASS, .inc 1, .clr 0]
def vars : List (String × St) := [
  ("PASSnoguard", substSt BBB.V3.PASS PASSng BBB.V3.ROUND),
  ("RUNa", substSt BBB.V3.RUN RUNa BBB.V3.ROUND), ("RUNb", substSt BBB.V3.RUN RUNb BBB.V3.ROUND),
  ("RUNc", substSt BBB.V3.RUN RUNc BBB.V3.ROUND), ("RUNd", substSt BBB.V3.RUN RUNd BBB.V3.ROUND),
  ("SKIPMa", substSt BBB.V3.SKIPM SKIPMa BBB.V3.ROUND), ("ROUNDa", ROUNDa)]
end G8
namespace G9
open St
partial def subs : St → List St
  | s@(.seq a b) => s :: (subs a ++ subs b)
  | s@(.rep x b) => s :: subs b
  | s@(.ifz x a b) => s :: (subs a ++ subs b)
  | s@(.ifzD x a b) => s :: (subs a ++ subs b)
  | s => [s]
def size : St → Nat
  | .seq a b => size a + size b + 1 | .rep _ b => size b + 1
  | .ifz _ a b => size a + size b + 1 | .ifzD _ a b => size a + size b + 1 | _ => 1
def cands (R : St) : List St :=
  let l := subs R
  (l.filter fun x => size x ≥ 3 && l.count x ≥ 2).eraseDups
def guard (x : St) : St := .ifz 16 x BBB.V3.SK
def run : IO Unit := do
  let R := BBB.V3.ROUND
  let base := G5.dag R
  IO.println s!"base {base}, candidates {(cands R).length}"
  for x in cands R do
    let R' := substSt x (guard x) R
    let d := G5.dag R'
    if d < base + 1 then IO.println s!"{d} (count {(subs R).count x}, size {size x}) {(subs R).idxOf x}"
end G9
namespace G10
partial def z3 : IPT.T → List Bool → List (List Bool)
  | .leaf _, q => if (List.range (q.length + 1)).any (fun n => IPTM.trail (q.take n) ≥ 3) then [q] else []
  | .cons a b, q => z3 a (q ++ [false]) ++ z3 b (q ++ [true])
  | _, _ => []
def run : IO Unit := do
  let M := NR9.mk BBB.V3.ROUND
  IO.println s!"maxZ {IPS.maxZ M []}"
  let l := z3 M []
  IO.println s!"leaves with a 000 run: {l.length}"
  -- shortest prefixes ending in 000
  let pre := (l.map fun q => Id.run do
      let mut r := q
      for n in [0:q.length+1] do
        if IPTM.trail (q.take n) ≥ 3 then r := q.take n; break
      return r).eraseDups
  for q in pre do IO.println s!"{q.length}: {q}"
end G10
namespace G11
open St
def zOf (x : St) : Nat := IPS.maxZ (IPT.compile 26 x) [true]
def pr : St → String
  | .inc x => s!"inc {x}" | .dec x => s!"dec {x}" | .clr x => s!"clr {x}" | .nop => "nop"
  | .add x y => s!"add {x} {y}" | .mv x y => s!"mv {x} {y}" | .mv2 x y => s!"mv2 {x} {y}"
  | .seq a b => s!"({pr a}; {pr b})" | .rep x b => s!"rep {x} [{pr b}]"
  | .ifz x a b => s!"ifz {x} [{pr a}] [{pr b}]" | .ifzD x a b => s!"ifzD {x} [{pr a}] [{pr b}]"
def run : IO Unit := do
  let l := (G9.subs BBB.V3.ROUND).eraseDups
  -- minimal subterms with a 000 run (no proper subterm has one)
  for x in l do
    if zOf x ≥ 3 then
      let kids := (G9.subs x).tail
      if kids.all (fun y => zOf y < 3) then
        IO.println s!"size {G9.size x}: {pr x}"
end G11
def main : IO Unit := do
  G11.run
  if true then return
  G10.run
  if true then return
  G9.run
  if true then return
  IO.println s!"base {G5.dag BBB.V3.ROUND}"
  evalTree2 "PASSnoguard" (NR9.mk (substSt BBB.V3.PASS G8.PASSng BBB.V3.ROUND))
  if true then return
  testGHg "G7-3" G7.G3' false
  IO.println s!"noguardH {G5.dag G7.R1} noguardSTs {G5.dag G7.R2} both {G5.dag G7.R3}"

  for (nm, R) in [("a", BBB.V3.ROUND), ("b", substSt BBB.V3.HALT G5.HALTb BBB.V3.ROUND), ("c", substSt BBB.V3.HALT G5.HALT2 BBB.V3.ROUND)] do
   IO.println s!"{nm}: DAG {G5.dag R}"
   for q in G5.beepPaths (NR9.mk R) [] do
    IO.println s!"beep path len {q.length} last3 {q.drop (q.length - 3)}"
  IO.println s!"base DAG {G5.dag BBB.V3.ROUND}  HALT2 DAG {G5.dag (substSt BBB.V3.HALT G5.HALT2 BBB.V3.ROUND)}"
  Prof.mainProf
  IO.println s!"G4 RUN {Prof.cnt G4.RUN} POW {Prof.cnt G4.POW} ROUND {Prof.cnt G4.ROUND} full {(IPS.nodesAux (.cons (beepify (IPT.compile 26 G4.ROUND)) (.leaf (.cont 1))) []).length}"
  IO.println s!"G3 MICRO {Prof.cnt G3.MICRO}"
  IO.println s!"G2 MICRO {Prof.cnt G2.MICRO} RUN {Prof.cnt G2.RUN} ROUND {Prof.cnt G2.ROUND}"
  IO.println s!"G1 RUN {Prof.cnt G1.RUN} ROUND {Prof.cnt G1.ROUND}"

