import BBB.V2Prog
import BBB.IPSmall
/-! Marginal DAG cost of each part of `V2.ROUND` (part replaced by `nop`). Measurement only. -/
open BBB IPT IPTM V2 St

namespace VP
def dag (round : St) : ℕ :=
  let mainT : T := .cons (compile 26 (.inc 1)) (.cons (compile 26 round) IPS.endT)
  (IPS.nodesAux mainT []).length
def alone (s : St) : ℕ := (IPS.nodesAux (compile 26 s) []).length

-- parametrised copy of V2Prog with hooks
structure H where
  halfa : St := HALFA
  sym : St := SYM
  halt : St := HALT
  wrap : St := WRAP
  app : Option St := none
  start : Option St := none
  runInit : St := .seq (.inc 8) (.seq (.inc 9) (.inc 9))
  runFlag : St := .ifz 12 (.ifz 3 (.inc 3) SK) SK
  runClr : St := .seq (.clr 6) (.seq (.clr 8) (.seq (.clr 9) (.seq (.clr 10) (.clr 12))))
  fuel : St := addh 15 1
  pow : St := .seq (.inc 5) (.seq (.mv 15 0) (.seq (.rep 15 (dbl 5 16)) (.seq (.mv 15 5)
     (.seq (.inc 5) (.rep 15 (dbl 5 16))))))
  passHead : St := addh 20 0
  roundTail : St := .seq (.clr 0) (.inc 1)

def build (h : H) : St :=
  let SYM' := h.sym
  let START' := h.start.getD (.seq (.dec 9) (.ifz 9 h.halt
    (.seq (.inc 9) (.seq (.clr 10) (.seq (half 9 16 10) (.seq (.mv 9 16)
    (.seq (half 8 16 10) h.wrap)))))))
  let STARTs := St.ifz 16 START' SK
  let APP' := h.app.getD (.seq h.halfa (.ifzD 17 SYM' STARTs))
  let RUN' := St.seq h.runInit (.seq STARTs (.seq h.fuel (.seq (.rep 15 (.seq (.inc 12) APP'))
    (.seq h.runFlag h.runClr))))
  let GH' := St.seq h.pow (.rep 5 RUN')
  let PASS' := St.ifz 20 (.seq h.passHead (.rep 20 GH')) SK
  .seq (.inc 0) (.seq (.inc 0) (.seq (.inc 0) (.seq PASS' (.seq PASS' h.roundTail))))
end VP

open VP in
def main : IO Unit := do
  let base := dag (build {})
  IO.println s!"V2.ROUND dag {dag ROUND}, rebuilt {base}"
  let parts : List (String × H) := [
    ("HALFA", {halfa := .nop}), ("SYM", {sym := .nop}), ("HALT", {halt := .nop}),
    ("WRAP", {wrap := .nop}), ("APP(all)", {app := some .nop}),
    ("START(all)", {start := some .nop}), ("runInit", {runInit := .nop}),
    ("runFlag", {runFlag := .nop}), ("runClr", {runClr := .nop}), ("fuel addh", {fuel := .nop}),
    ("POW", {pow := .nop}), ("passHead addh", {passHead := .nop}),
    ("roundTail", {roundTail := .nop})]
  for (n, h) in parts do
    IO.println s!"{n}: marginal {base - dag (build h)}"
  IO.println s!"standalone: HALFA {alone HALFA} SYM {alone SYM} HALT {alone HALT} WRAP {alone WRAP} START {alone START} APP {alone APP} RUN {alone RUN} GH {alone GH} PASS {alone PASS}"
  IO.println s!"prims: addh {alone (addh 15 1)} dbl {alone (dbl 5 16)} half' {alone (half' 6)} half {alone (half 9 16 10)} mv {alone (.mv 9 16)} clr {alone (.clr 6)}"
