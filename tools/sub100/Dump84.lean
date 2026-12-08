import BBB.SubMach
/-! Print the transition table of the Lean machine `BBB.Sub.Mm` in the format read by
`isocheck.py`: one line per state `q`, then for symbol 0 and 1 `<write><R|L><target>`.
Usage (from the repository root): `lake env lean tools/sub100/Dump84.lean > tools/sub100/lean84.dump`.
The start state is `Mm.start`, the beep state `qb`. -/
open BBB Sub

def cell (a : Bool × Bool × Option (Fin 84)) : String :=
  s!"{if a.1 then 1 else 0}{if a.2.1 then "R" else "L"}{match a.2.2 with | some j => toString j.val | none => "H"}"

#eval do
  for i in List.range 84 do
    if h : i < 84 then
      let q : Fin 84 := ⟨i, h⟩
      IO.println s!"{i} {cell (Mm.δ q false)} {cell (Mm.δ q true)}"
#eval IO.eprintln s!"start {Mm.start.val} beep {qb.val}"
