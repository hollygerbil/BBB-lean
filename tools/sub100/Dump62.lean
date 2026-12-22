import BBB.SubMach
/-! Print the transition table of the Lean machine `BBB.Sub.Mm` in the format read by
`isocheck.py`: one line per state `q`, then for symbol 0 and 1 `<write><R|L><target>`.
Usage (from the repository root): `lake env lean tools/sub100/Dump62.lean > tools/sub100/lean62.dump`.
The start state is `Mm.start`, the beep state `qb`. -/
open BBB Sub

def cell (a : Bool × Bool × Option (Fin 62)) : String :=
  s!"{if a.1 then 1 else 0}{if a.2.1 then "R" else "L"}{match a.2.2 with | some j => toString j.val | none => "H"}"

#eval do
  for i in List.range 62 do
    if h : i < 62 then
      let q : Fin 62 := ⟨i, h⟩
      IO.println s!"{i} {cell (Mm.δ q false)} {cell (Mm.δ q true)}"
#eval IO.eprintln s!"start {Mm.start.val} beep {qb.val}"
