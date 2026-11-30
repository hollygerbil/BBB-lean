import BBB.IPSmall
import BBB.BProg8
open BBB IPS BP5

def cnt (s : St) : ℕ := (nodesAux (IPT.compile SR s) []).length

/-- The round program with a replaced `STEP`. -/
def roundWith (step : St) : St :=
  let SIMLOOP' := St.rep 17 (.ifz 12 SK step)
  let SIM' := St.seq (.ifz 4 SK (.inc 12)) (.seq (.add 17 1) SIMLOOP')
  let BODYM' := St.seq SIM' (.seq (.ifz 12 UPD SK) (.seq (.inc 11) CLRS))
  let MLOOP' := St.rep 10 BODYM'
  let GH' := St.seq GHA (.seq GHB (.seq POW (.seq MLOOP' (.seq (.clr 11) (.clr 9)))))
  let BODY' := St.seq GH' (.ifzD 6 (.seq (.clr 4) (.seq (.mv 4 8) (.seq (.dec 5) (.ifz 5 (.clr 7) SK))))
    (.seq (St.mov 5 8) (.ifzD 8 (.seq (.clr 4) (.clr 7)) SK)))
  let CLOOP' := St.rep 24 (.ifz 7 SK BODY')
  St.seq (.seq CHAINI CLOOP') FT

def mainWith (step : St) : IPT.T :=
  .cons initT (.cons (IPT.compile SR (roundWith step)) endT)

def SWAP : St := .seq (.mv 23 13) (.seq (.mv 13 15) (.mv 15 23))

def divmodN (u B q e rm : ℕ) : St :=
  .seq (.add e B) (.seq (.rep u (.seq (.dec e) (.seq (.inc rm)
    (.ifz e (.seq (.inc q) (.seq (.clr rm) (.add e B))) .nop)))) (.clr e))

def DIGN : St := .rep 18 (.seq (.clr 20) (.seq (divmodN 19 9 21 22 20) (.mv 19 21)))
-- LEFT without the redundant `clr L`
def LEFTN : St := .seq (St.dbl 15 23) (.seq (.mv 15 22) (.seq (.clr 14) (.seq (St.half 13 21 14) (.mv 13 21))))
def RIGHTN : St := .seq (St.dbl 13 23) (.seq (.mv 13 22) (.seq (.clr 14) (.seq (St.half 15 21 14) (.mv 15 21))))
def PREN : St := .seq (.inc 16) (.seq (.add 19 11) (.seq (.add 18 12)
  (.seq (St.dbl 18 23) (.seq (.add 18 14) (.dec 18)))))

def mk (pre dig lr : St) : St := .seq pre (.seq dig (.seq DEC lr))
def lrS (l : St) : St := .seq (.ifz 18 SK SWAP) (.seq l (.ifzD 18 SK SWAP))

def PRE2 : St := .seq (.inc 16) (.seq (.add 19 11) (.seq (.mv 18 12)
  (.seq (St.dbl 18 23) (.seq (.mv 18 14) (.dec 18)))))
def DEC2 : St := .seq (.clr 19) (.seq (St.half 20 21 22) (St.half 21 12 18))
def LEFT2 : St := .seq (St.dbl 15 23) (.seq (.mv 15 22) (.seq (St.half 13 21 14) (.mv 13 21)))
def SWAPb : St := .seq (.mv 23 13) (.seq (.mv 13 15) (.mv 15 23))
def mk2 (pre dec l : St) : St :=
  .seq pre (.seq BP8.DIG (.seq dec (.seq (.ifz 18 SK SWAPb) (.seq l (.ifzD 18 SK SWAPb)))))

def main : IO Unit := do
  IO.println s!"BP8 now: {(nodesAux (mainWith BP8.STEP) []).length}"
  for (nm, st) in [("pre2", mk2 PRE2 BP8.DEC BP8.LEFT), ("dec2+pre2", mk2 PRE2 DEC2 BP8.LEFT),
      ("all", mk2 PRE2 DEC2 LEFT2)] do
    IO.println s!"{nm}: {(nodesAux (mainWith st) []).length}"
