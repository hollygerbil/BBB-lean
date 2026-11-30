import BBB.IPSmall
open BBB IPS BP5

def cnt (s : St) : ℕ := (nodesAux (IPT.compile SR s) []).length

def main : IO Unit := do
  IO.println s!"mainT {nodes.length}; INIT {(nodesAux initT []).length}; ROUND {(nodesAux roundT []).length}"
  for (nm, s) in [("STEP", STEP), ("PRE", PRE), ("DIG", DIG), ("DEC", DEC), ("LEFT", LEFT),
      ("RIGHT", RIGHT), ("LEFT+RIGHT ifzD", St.ifzD 18 LEFT RIGHT), ("SIMLOOP", SIMLOOP),
      ("SIM", SIM), ("UPD", UPD), ("CLRS", CLRS), ("BODYM", BODYM), ("MLOOP", MLOOP),
      ("MULB", MULB), ("POW", POW), ("GHA", GHA), ("GHB", GHB), ("GH", GH), ("BODY", BODY),
      ("CHAIN", CHAIN), ("FT", FT), ("ROUND", ROUND), ("INIT", BP7.INIT)] do
    IO.println s!"{nm}: {cnt s}"
