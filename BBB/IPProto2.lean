import BBB.IPProto

/-!
# Prototype 2: register selection by a hole (after Wade's TMBuilder)

Same program trees and DAG as `IPProto`. New register machinery:

* Register file: a dummy block `1 0` (never selected), then the blocks `1^(v+1) 0`.
  The *selected* register is marked by a hole: an extra `0` before its block. "No
  selection" is the natural `00` at the end of the file.
* A leaf for register with chain index `k` (k = number of registers from the end) makes
  `k` passes of `SEL` (move the hole one block to the left), counted in unary on the
  tape right after the path, and then performs the operation on the selected register:
  * `inc`: fill the hole with a 1 (no shifting);
  * `dnz`: shift everything left of the hole one cell to the right (2-state loop), which
    removes the hole; if the register is nonzero, remove its first 1 and shift again.
* Every `dnz` moves the register file one or two cells to the right, so the gap between
  path and file grows over time.

States per register: 2 (one chain state per operation).
-/

namespace BBB
namespace IPP2

open IPP

inductive Q where
  | node (i : ℕ)
  | D (op : Bool) (k : ℕ)               -- selection chain (op: false = inc, true = dnz)
  | SELm | SELg | SELf | SELf0 | SELa | SELb | SELc
  | INCm | INCg | INCf | INCf0
  | DNZm | DNZg | Pc1 | Pd1 | C1 | C2 | C3 | WL | WLz | SK | Pc2 | Pd2
  | R1 | R1z | R1g | R2 | R2z | R2g
  | BRK (k : ℕ) | CONT (k : ℕ) | W (i : ℕ) | SEEK | BEEP
  | Wr (i : ℕ)
  deriving DecidableEq, Repr, Hashable, Inhabited

structure Mach where
  tbl : Array (Tg × Tg)
  root : ℕ
  lay : List ℕ
  Z : ℕ
  cells : Array Bool

abbrev Act := Bool × Bool × Option Q

def brkT (k : ℕ) (b : Bool) : Act :=
  if b then (false, false, some (.BRK k))
  else if k = 0 then (true, false, some (.W 0)) else (false, false, some (.BRK (k - 1)))

def contT (k : ℕ) (b : Bool) : Act :=
  let nx : ℕ → Q := fun j => if j = 0 then .W 0 else .CONT j
  if b then (false, false, some (nx (k - 1))) else (false, false, some (nx k))

/-- Chain index: registers from the end of the file (last register = 1). -/
def Mach.k (M : Mach) (x : ℕ) : ℕ := M.lay.length - M.lay.idxOf x

def Mach.into (M : Mach) (b : Bool) : Tg → Act
  | .node j => (b, true, some (.node j))
  | .leaf (.inc x) => (b, true, some (.D false (M.k x)))
  | .leaf (.dnz x) => (b, true, some (.D true (M.k x)))
  | .leaf .beep => (b, true, some .BEEP)
  | .leaf (.brk k) => brkT k b
  | .leaf (.cont k) => contT k b
  | .leaf .halt => (b, true, none)

def opStart (op : Bool) : Q := if op then .DNZm else .INCm

def Mach.δ (M : Mach) : Q → Bool → Act
  | .node i, b => let (c0, c1) := M.tbl[i]!; M.into b (if b then c1 else c0)
  -- selection chain: a 1 is a pass already done, a 0 means "do one more pass"
  | .D op k, true => (true, true, some (if k ≤ 1 then opStart op else .D op (k - 1)))
  | .D _ _, false => (false, true, some .SELm)
  -- SEL: move the hole one block to the left: `S0 1^m S1 X` → `S0 X' 1^m S1'`
  | .SELm, _ => (true, true, some .SELg)                 -- end mark
  | .SELg, false => (false, true, some .SELg)            -- skip the gap
  | .SELg, true => (true, true, some .SELf)
  | .SELf, true => (true, true, some .SELf)              -- scan for `00`
  | .SELf, false => (false, true, some .SELf0)
  | .SELf0, true => (true, true, some .SELf)
  | .SELf0, false => (false, false, some .SELa)          -- at the hole X
  | .SELa, _ => (true, false, some .SELb)                -- S1 := 1
  | .SELb, true => (true, false, some .SELb)
  | .SELb, false => (false, true, some .SELc)            -- at S0, go to R1
  | .SELc, _ => (false, false, some .R1)                 -- R1 := 0
  -- INC: fill the hole
  | .INCm, _ => (true, true, some .INCg)
  | .INCg, false => (false, true, some .INCg)
  | .INCg, true => (true, true, some .INCf)
  | .INCf, true => (true, true, some .INCf)
  | .INCf, false => (false, true, some .INCf0)
  | .INCf0, true => (true, true, some .INCf)
  | .INCf0, false => (true, false, some .R1)
  -- DNZ: pass 1 shifts the left part right by one (removing the hole)
  | .DNZm, _ => (true, true, some .DNZg)
  | .DNZg, false => (false, true, some .DNZg)
  | .DNZg, true => (false, true, some .Pc1)
  | .Pc1, true => (true, true, some .Pc1)
  | .Pc1, false => (true, true, some .Pd1)
  | .Pd1, true => (false, true, some .Pc1)
  | .Pd1, false => (false, true, some .C1)               -- at the old hole: now a separator
  | .C1, s => (s, true, some .C2)                        -- first 1 of the register
  | .C2, false => (false, false, some .R2)               -- value 0: done, zero exit
  | .C2, true => (true, false, some .C3)
  | .C3, _ => (false, false, some .WL)                   -- remove the first 1: new hole
  | .WL, true => (true, false, some .WL)                 -- back to the gap
  | .WL, false => (false, false, some .WLz)
  | .WLz, true => (true, false, some .WL)
  | .WLz, false => (false, true, some .SK)
  | .SK, false => (false, true, some .SK)
  | .SK, true => (false, true, some .Pc2)                -- pass 2
  | .Pc2, true => (true, true, some .Pc2)
  | .Pc2, false => (true, true, some .Pd2)
  | .Pd2, true => (false, true, some .Pc2)
  | .Pd2, false => (false, false, some .R1)
  -- returns: left to the gap (`00`), then to the end mark
  | .R1, true => (true, false, some .R1)
  | .R1, false => (false, false, some .R1z)
  | .R1z, true => (true, false, some .R1)
  | .R1z, false => (false, false, some .R1g)
  | .R1g, false => (false, false, some .R1g)
  | .R1g, true => (false, false, some (.BRK 0))
  | .R2, true => (true, false, some .R2)
  | .R2, false => (false, false, some .R2z)
  | .R2z, true => (true, false, some .R2)
  | .R2z, false => (false, false, some .R2g)
  | .R2g, false => (false, false, some .R2g)
  | .R2g, true => (false, false, some (.BRK 1))
  -- path updates and the walk to the root
  | .BRK k, b => brkT k b
  | .CONT k, b => contT k b
  | .W _, true => (true, false, some (.W 0))
  | .W i, false => if i + 1 > M.Z then (false, true, some .SEEK) else (false, false, some (.W (i + 1)))
  | .SEEK, false => (false, true, some .SEEK)
  | .SEEK, true => (true, true, some (.node M.root))
  | .BEEP, _ => (false, false, some (.BRK 0))
  | .Wr i, _ =>
      if i + 1 < M.cells.size then (M.cells[i]!, false, some (.Wr (i + 1)))
      else (true, true, some (.node M.root))

/-- Writer output (right to left): marker, gap, dummy block, register blocks
(the final `0` of the last block is blank anyway). -/
def cellsOf (vs : List ℕ) (g : ℕ) : Array Bool :=
  (([true] ++ List.replicate g false ++ [true, false] ++ (BL.encL vs).dropLast).reverse).toArray

def build (main : T) (lay : List ℕ) (r0 : ℕ → ℕ) (g : ℕ) : Mach :=
  let (tg, tbl, _) := dag main #[] {}
  let root := match tg with | .node i => i | _ => 0
  { tbl, root, lay, Z := leftRun main 0 + 1, cells := cellsOf (lay.map r0) g }

/-! ## Simulator -/

structure Cfg where
  q : Option Q
  L : List Bool
  a : Bool
  R : List Bool
  t : ℕ

def Cfg.step (M : Mach) (c : Cfg) : Cfg :=
  match c.q with
  | none => c
  | some q =>
    let (w, d, q') := M.δ q c.a
    if d then
      match c.R with
      | [] => ⟨q', w :: c.L, false, [], c.t + 1⟩
      | x :: R => ⟨q', w :: c.L, x, R, c.t + 1⟩
    else
      match c.L with
      | [] => ⟨q', [], false, w :: c.R, c.t + 1⟩
      | x :: L => ⟨q', L, x, w :: c.R, c.t + 1⟩

def run (M : Mach) (fuel : ℕ) (maxBeeps : ℕ) : Cfg × Array ℕ := Id.run do
  let mut c : Cfg := ⟨some (.Wr 0), [], false, [], 0⟩
  let mut beeps : Array ℕ := #[]
  for _ in [0:fuel] do
    if c.q = none ∨ (maxBeeps > 0 ∧ beeps.size ≥ maxBeeps) then break
    if c.q = some .BEEP then beeps := beeps.push c.t
    c := c.step M
  return (c, beeps)

/-- Register values at a halt: blocks after the gap, without the dummy block. -/
def Cfg.regs (c : Cfg) : List ℕ :=
  let tape := c.L.reverse ++ c.a :: c.R
  let rec blocks : List Bool → ℕ → List ℕ
    | [], n => if n = 0 then [] else [n - 1]
    | true :: xs, n => blocks xs (n + 1)
    | false :: xs, n => if n = 0 then [] else (n - 1) :: blocks xs 0
  let rec dropGap : List Bool → ℕ → List Bool
    | [], _ => []
    | false :: xs, z => dropGap xs (z + 1)
    | true :: xs, z => if z ≥ 2 then true :: xs else dropGap xs 0
  (blocks (dropGap (tape.dropWhile (· = false)) 0) 0).drop 1

partial def reach (M : Mach) : Std.HashSet Q :=
  let rec go (todo : List Q) (seen : Std.HashSet Q) : Std.HashSet Q :=
    match todo with
    | [] => seen
    | q :: rest =>
      if seen.contains q then go rest seen else
      let succ := [M.δ q false, M.δ q true].filterMap (·.2.2)
      go (succ ++ rest) (seen.insert q)
  go [.Wr 0] {}

end IPP2
end BBB
