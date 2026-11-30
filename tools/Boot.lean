import BBB.IPProto2
open BBB

/-! Prototype: a looping writer (bootstrap). Writes, right to left,
`encL Sfx`, then `m·B` zero blocks by a loop with a unary counter right of the file
(consumed to zeros), then the gap and the marker. Not part of the proof. -/

namespace Boot

inductive WQ where
  | S (i : ℕ) | f | g | X (j : ℕ) | a | b | c | d | e | e' | f' | g' | H (i : ℕ) | M1 | M2
  deriving DecidableEq, Repr, Hashable

structure W where
  cells : Array Bool   -- straight part, right to left
  B : ℕ                -- blocks per loop body
  gap : ℕ

/-- `none` = hand over to `node root` (head moves right). -/
def δ (w : W) : WQ → Bool → Bool × Bool × Option WQ
  | .S i, _ => (w.cells[i]!, false, some (if i + 1 < w.cells.size then .S (i + 1) else .f))
  | .f, true => (true, false, some .f)
  | .f, false => (false, false, some .g)
  | .g, true => (true, false, some .f)
  | .g, false => if w.B = 1 then (true, true, some .a) else (true, false, some (.X 0))
  | .X j, _ =>
      if j + 1 = 2 * (w.B - 1) then (true, true, some .a)
      else (j % 2 == 1, false, some (.X (j + 1)))
  | .a, s => (s, true, some (if s then .a else .b))
  | .b, s => (s, true, some (if s then .a else .c))
  | .c, false => (false, true, some .c)
  | .c, true => (false, true, some .d)
  | .d, s => (s, false, some (if s then .e else .e'))
  | .e, false => (false, false, some .e)
  | .e, true => (true, false, some .f)
  | .e', false => (false, false, some .e')
  | .e', true => (true, false, some .f')
  | .f', true => (true, false, some .f')
  | .f', false => (false, false, some .g')
  | .g', true => (true, false, some .f')
  | .g', false => (false, false, some (if w.gap ≤ 2 then .M1 else .H 0))
  | .H i, _ => (false, false, some (if i + 3 ≥ w.gap then .M1 else .H (i + 1)))
  | .M1, _ => (true, false, some .M2)
  | .M2, _ => (true, true, none)

/-- Run the writer; returns tape (as list from leftmost written cell), head offset, steps. -/
def run (w : W) (fuel : ℕ) : Option (List Bool × ℕ × ℕ) := Id.run do
  let mut L : List Bool := []
  let mut a := false
  let mut R : List Bool := []
  let mut q : Option WQ := some (.S 0)
  let mut t := 0
  for _ in [0:fuel] do
    match q with
    | none => break
    | some s =>
      let (wr, dir, q') := δ w s a
      if dir then
        match R with
        | [] => L := wr :: L; a := false; R := []
        | x :: R' => L := wr :: L; a := x; R := R'
      else
        match L with
        | [] => R := wr :: R; a := false; L := []
        | x :: L' => R := wr :: R; a := x; L := L'
      q := q'; t := t + 1
  if q.isSome then return none
  let tape := L.reverse ++ a :: R
  -- drop leading blanks (left of the marker)
  let lead := (tape.takeWhile (· = false)).length
  let tape' := tape.drop lead
  -- trailing zeros removed for comparison
  let trimmed := (tape'.reverse.dropWhile (· = false)).reverse
  return some (trimmed, L.length - lead, t)

def reachW (w : W) : ℕ := Id.run do
  let mut seen : Std.HashSet WQ := {}
  let mut todo : List WQ := [.S 0]
  for _ in [0:100000] do
    match todo with
    | [] => break
    | q :: rest =>
      todo := rest
      if seen.contains q then continue
      seen := seen.insert q
      for s in [false, true] do
        if let (_, _, some q') := δ w q s then todo := q' :: todo
  return seen.size

end Boot

open Boot

def layS : List ℕ :=
  [24, 3, 2, 1, 6, 7, 4, 16, 5, 8, 11, 19, 12, 18, 20, 13, 15, 22, 21, 14, 25, 9, 0, 23, 17, 10]

def main (args : List String) : IO Unit := do
  let m := (args.getD 0 "6").toNat!
  let B := (args.getD 1 "4").toNat!
  let g := (args.getD 2 "16").toNat!
  for (n, a, b, e) in [(0, 9, 7, 2), (5, 9, 7, 2), (40, 3, 2, 7), (0, 0, 0, 0)] do
    let vs := 0 :: layS.map (BP7.r0 n a b e)
    let Z := (vs.takeWhile (· = 0)).length
    let sfx := vs.drop Z
    let straight := BL.encL sfx ++ [false] ++ List.replicate m true
    let w : W := ⟨straight.reverse.toArray, B, g⟩
    -- expected: old tape with the zero prefix padded to m·B blocks
    let extra := m * B - Z
    let expect := [true, true] ++ List.replicate g false ++
      BL.encL (List.replicate (Z + extra) 0 ++ sfx)
    let expectT := (expect.reverse.dropWhile (· = false)).reverse
    match run w 100000000 with
    | none => IO.println s!"n={n}: did not finish"
    | some (tape, hd, t) =>
      let old := n + a + b + e + 72
      IO.println s!"n={n} a={a} b={b} e={e}: Z={Z} extra={extra} ok={tape == expectT} head={hd} steps={t} states={reachW w} (old writer {old}, saving {old - reachW w})"
