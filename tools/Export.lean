import BBB.IPSmall
open BBB BBB.IPTM

/-! Export the 400-state beeping machine `topM (Wtr 0 4 10 2) Body` (N = 400, n = 0) of
`IPS.G_lt_BBB` as a plain transition table. State order: writer states (start first),
body states (`IPS.Sx`), then the beep state and the back state. -/

def Cw : List Bool := IPS.Cw 0 4 10 2
def Wl : List Q := (List.range Cw.length).map .Wr ++ (List.range 20).map (.D false)
def Bl : List Q := IPS.Sx

/-- Global states: 0 = writer q, 1 = body q, 2 = beep, 3 = back. -/
inductive G | w (q : Q) | b (q : Q) | beep | back

def idx : G → ℕ
  | .w q => Wl.idxOf q
  | .b q => Wl.length + Bl.idxOf q
  | .beep => Wl.length + Bl.length
  | .back => Wl.length + Bl.length + 1

def all : List G := Wl.map .w ++ Bl.map .b ++ [.beep, .back]

def trG : G → Bool → Bool × Bool × G
  | .w q, s => let a := IPW.δW Cw q s
    (a.1, a.2.1, match a.2.2 with | .inl q' => .w q' | .inr _ => .b (.CONT 1))
  | .b q, s => let a := IPTM.δ IPS.P q s
    (a.1, a.2.1, match a.2.2 with
      | .inl q' => .b q' | .inr false => .b (.CONT 1) | .inr true => .beep)
  | .beep, s => (s, true, .back)
  | .back, s => (s, false, .b (.CONT 1))

/-- bbchallenge-style name: A..Z, then AA, AB, ... (base 26, bijective). -/
partial def name (i : ℕ) : String :=
  let c := Char.ofNat (65 + i % 26)
  if i < 26 then c.toString else name (i / 26 - 1) ++ c.toString

def cell (t : Bool × Bool × G) : String :=
  s!"{if t.1 then 1 else 0}{if t.2.1 then "R" else "L"}{name (idx t.2.2)}"

def main (args : List String) : IO Unit := do
  let n := all.length
  -- sanity: indices are a bijection onto 0..n-1, all targets in range
  let ok := (List.range n).all fun i => (all.map idx).contains i
  let tgt := all.all fun g => [false, true].all fun s => idx (trG g s).2.2 < n
  IO.eprintln s!"states {n}, bijective {ok}, targets ok {tgt}, beep state {name (idx .beep)} (index {idx .beep})"
  let tbl : Array (Array (Bool × Bool × ℕ)) := (all.map fun g =>
    #[false, true].map fun s => let t := trG g s; (t.1, t.2.1, idx t.2.2)).toArray
  if args.headD "" = "sim" then
    let fuel := (args.getD 1 "100000000").toNat!
    let mut tape : Std.HashMap Int Bool := {}
    let mut h : Int := 0
    let mut q := 0
    let mut beeps : Array ℕ := #[]
    for t in [0:fuel] do
      if q = idx .beep then beeps := beeps.push t
      let s := tape.getD h false
      let act := (tbl.getD q #[]).getD (if s then 1 else 0) (false, false, 0)
      tape := tape.insert h act.1
      h := if act.2.1 then h + 1 else h - 1
      q := act.2.2
    IO.println s!"beeps (times in beep state) within {fuel} steps: {beeps.size}, first {beeps.toList.take 10}"
    return
  IO.println (String.intercalate "_" (all.map fun g =>
    cell (trG g false) ++ cell (trG g true)))
