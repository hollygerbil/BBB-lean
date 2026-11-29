import BBB.Small6

/-!
# Prototype of the instruction-pointer / shared-DAG backend (executable, no proofs)

Design: `notes/ip-backend.md`. Everything here is meant to be run with `#eval`:
the program tree, its shared DAG, the complete transition table of the Turing machine,
a simulator, and tests against `St.sem`.

Tape (left to right): `0^∞ 1 [path] [end mark] 0 ... 0 | register file (BL blocks) 0^∞`.
-/

namespace BBB
namespace IPP

/-! ## Program trees -/

inductive Lf where
  | inc (x : ℕ) | dnz (x : ℕ) | brk (k : ℕ) | cont (k : ℕ) | beep | halt
  deriving DecidableEq, Repr, Hashable, Inhabited

inductive T where
  | nil | leaf (l : Lf) | cons (a b : T)
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- `cons` dropping empty parts. -/
def T.c : T → T → T
  | .nil, b => b
  | a, .nil => a
  | a, b => .cons a b

def lf (l : Lf) : T := .leaf l

/-- `while x ≠ 0 do (x := x - 1; b)`. -/
def loopT (x : ℕ) (b : T) : T :=
  match b with
  | .nil => .cons (lf (.dnz x)) (lf (.cont 1))
  | b => .cons (lf (.dnz x)) (.cons b (lf (.cont 2)))

/-- `if x = 0 then s else (pre; t)`, where `dnz x` has already decremented `x`. -/
def branchT (x : ℕ) (pre s t : T) : T :=
  match s with
  | .nil => .cons (lf (.dnz x)) (T.c pre t)
  | s => .cons (.cons (lf (.dnz x)) (T.c (T.c pre t) (lf (.brk 1)))) s

/-- Temporary register of `add` (same as the block backend). -/
def tmpR : ℕ := BP6.SR

/-- The elements of a `seq` chain (nops dropped). -/
def flat : St → List St
  | .seq s t => flat s ++ flat t
  | .nop => []
  | s => [s]

/-- Association of a sequence: 0 = right-nested, 1 = left-nested, 2 = balanced. -/
def join (m : ℕ) (ts : List T) : T :=
  match m with
  | 0 => ts.foldr T.c .nil
  | 1 => ts.foldl T.c .nil
  | _ =>
    let rec bal (n : ℕ) (ts : List T) : T :=
      match n, ts with
      | _, [] => .nil
      | _, [t] => t
      | 0, ts => ts.foldr T.c .nil
      | n + 1, ts => T.c (bal n (ts.take (ts.length / 2))) (bal n (ts.drop (ts.length / 2)))
    bal ts.length ts

partial def compM (m : ℕ) : St → T
  | .inc x => lf (.inc x)
  | .nop => .nil
  | .dec x => .cons (lf (.dnz x)) (lf (.brk 0))
  | .clr x => loopT x .nil
  | .add x y => T.c (loopT y (T.c (lf (.inc x)) (lf (.inc tmpR)))) (loopT tmpR (lf (.inc y)))
  | .mv x y => loopT y (lf (.inc x))
  | .mv2 x y => loopT y (T.c (lf (.inc x)) (lf (.inc x)))
  | .seq s t => join m ((flat (.seq s t)).map (compM m))
  | .rep x b => loopT x (compM m b)
  | .ifz x s t => branchT x (lf (.inc x)) (compM m s) (compM m t)
  | .ifzD x s t => branchT x (loopT x .nil) (compM m s) (compM m t)

def comp : St → T := compM 0

def depth : T → ℕ
  | .cons a b => 1 + max (depth a) (depth b)
  | _ => 0

/-- Longest run of left steps on a root-to-node path (bounds the zero runs of paths). -/
def leftRun : T → ℕ → ℕ
  | .cons a b, r => max (leftRun a (r + 1)) (leftRun b 0)
  | _, r => r

/-! ## Shared DAG -/

inductive Tg where
  | node (i : ℕ) | leaf (l : Lf)
  deriving DecidableEq, Repr, Inhabited

/-- Hash-consing: table of distinct cons nodes (children as targets). -/
partial def dag (t : T) (tbl : Array (Tg × Tg)) (m : Std.HashMap T ℕ) :
    Tg × Array (Tg × Tg) × Std.HashMap T ℕ :=
  match t with
  | .nil => (.leaf .halt, tbl, m)
  | .leaf l => (.leaf l, tbl, m)
  | .cons a b =>
    match m.get? t with
    | some i => (.node i, tbl, m)
    | none =>
      let (ta, tbl, m) := dag a tbl m
      let (tb, tbl, m) := dag b tbl m
      (.node tbl.size, tbl.push (ta, tb), m.insert t tbl.size)

/-! ## The machine -/

inductive Q where
  | node (i : ℕ)
  | F (op : Bool) (p : ℕ)      -- op: false = inc, true = dnz; write end mark
  | G (op : Bool) (p : ℕ)      -- skip the gap
  | S (op : Bool) (j : ℕ)      -- skip j more blocks
  | Ai (k : ℕ)                 -- inc automaton (BL `incB` phase states)
  | Ad (k : ℕ)                 -- test-and-decrement automaton (BL `tdB` phase states)
  | R1a | R1b | R2a | R2b      -- back to the end mark, then advance / break 1
  | BRK (k : ℕ) | CONT (k : ℕ) | W (i : ℕ) | SEEK | BEEP
  | Wr (i : ℕ)                 -- writer
  deriving DecidableEq, Repr, Hashable, Inhabited

structure Mach where
  tbl : Array (Tg × Tg)
  root : ℕ
  lay : List ℕ
  Z : ℕ                        -- zero-run bound of paths
  cells : Array Bool           -- writer output, right to left

abbrev Act := Bool × Bool × Option Q

def tgtOp (op : Bool) (j : ℕ) : Q := if j = 0 then (if op then .Ad 0 else .Ai 0) else .S op j

def brkT (k : ℕ) (b : Bool) : Act :=
  if b then (false, false, some (.BRK k))
  else if k = 0 then (true, false, some (.W 0)) else (false, false, some (.BRK (k - 1)))

def contT (k : ℕ) (b : Bool) : Act :=
  let nx : ℕ → Q := fun j => if j = 0 then .W 0 else .CONT j
  if b then (false, false, some (nx (k - 1))) else (false, false, some (nx k))

/-- BL `incB` phase states; exit `none` here means "go to `R1a`". -/
def incA : ℕ → Bool → Act
  | 0, true => (true, true, some (.Ai 0))
  | 0, false => (true, true, some (.Ai 1))
  | 1, true => (false, true, some (.Ai 2))
  | 1, false => (false, false, some (.Ai 3))
  | 2, true => (true, true, some (.Ai 2))
  | 2, false => (true, true, some (.Ai 1))
  | 3, true => (true, false, some (.Ai 3))
  | 3, false => (false, false, some (.Ai 4))
  | 4, true => (true, false, some (.Ai 3))
  | 4, false => (false, true, some (.Ai 5))
  | _, s => (s, true, some .R1a)

/-- BL `tdB` phase states. -/
def tdA : ℕ → Bool → Act
  | 0, s => (s, true, some (.Ad 1))
  | 1, true => (true, true, some (.Ad 3))
  | 1, false => (false, false, some (.Ad 12))
  | 2, s => (s, true, some (.Ad 3))
  | 3, true => (true, false, some (.Ad 4))
  | 3, false => (false, false, some (.Ad 5))
  | 4, _ => (true, true, some (.Ad 2))
  | 5, _ => (false, true, some (.Ad 6))
  | 6, s => (s, true, some (.Ad 7))
  | 7, true => (true, false, some (.Ad 4))
  | 7, false => (false, false, some (.Ad 8))
  | 8, s => (s, false, some (.Ad 9))
  | 9, true => (true, false, some (.Ad 9))
  | 9, false => (false, false, some (.Ad 10))
  | 10, true => (true, false, some (.Ad 9))
  | 10, false => (false, true, some (.Ad 11))
  | 11, s => (s, true, some .R1a)
  | 12, true => (true, false, some (.Ad 12))
  | 12, false => (false, false, some (.Ad 13))
  | 13, true => (true, false, some (.Ad 12))
  | 13, false => (false, true, some (.Ad 14))
  | _, s => (s, true, some .R2a)

def Mach.pos (M : Mach) (x : ℕ) : ℕ := M.lay.idxOf x

def Mach.into (M : Mach) (b : Bool) : Tg → Act
  | .node j => (b, true, some (.node j))
  -- a right child needs no end mark: on the way back its own bit 1 plays that role
  | .leaf (.inc x) => (b, true, some (if b then .G false (M.pos x) else .F false (M.pos x)))
  | .leaf (.dnz x) => (b, true, some (if b then .G true (M.pos x) else .F true (M.pos x)))
  | .leaf .beep => (b, true, some .BEEP)
  | .leaf (.brk k) => brkT k b
  | .leaf (.cont k) => contT k b
  | .leaf .halt => (b, true, none)

def Mach.δ (M : Mach) : Q → Bool → Act
  | .node i, b => let (c0, c1) := M.tbl[i]!; M.into b (if b then c1 else c0)
  | .F op p, _ => (true, true, some (.G op p))
  | .G op p, false => (false, true, some (.G op p))
  | .G op p, true =>
      if p = 0 then (if op then tdA 0 true else incA 0 true) else (true, true, some (.S op p))
  | .S op j, true => (true, true, some (.S op j))
  | .S op j, false => (false, true, some (tgtOp op (j - 1)))
  | .Ai k, s => incA k s
  | .Ad k, s => tdA k s
  | .R1a, s => (s, false, some .R1b)
  | .R1b, false => (false, false, some .R1b)
  | .R1b, true => (false, false, some (.BRK 0))
  | .R2a, s => (s, false, some .R2b)
  | .R2b, false => (false, false, some .R2b)
  | .R2b, true => (false, false, some (.BRK 1))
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

/-! ## Building a machine -/

/-- Writer output for register values `vs` (in layout order) and gap `g`, right to left. -/
def cellsOf (vs : List ℕ) (g : ℕ) : Array Bool :=
  (([true] ++ List.replicate g false ++ BL.encL vs).reverse).toArray

def build (main : T) (lay : List ℕ) (r0 : ℕ → ℕ) : Mach :=
  let (tg, tbl, _) := dag main #[] {}
  let root := match tg with | .node i => i | _ => 0
  { tbl, root, lay, Z := leftRun main 0 + 1, cells := cellsOf (lay.map r0) (depth main + 3) }

/-! ## Simulator (zipper tape) -/

structure Cfg where
  q : Option Q
  L : List Bool          -- cells left of the head, nearest first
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

/-- Run until halt or `fuel` steps; record the times spent in `BEEP`. -/
def run (M : Mach) (fuel : ℕ) (maxBeeps : ℕ) : Cfg × Array ℕ := Id.run do
  let mut c : Cfg := ⟨some (.Wr 0), [], false, [], 0⟩
  let mut beeps : Array ℕ := #[]
  for _ in [0:fuel] do
    if c.q = none ∨ (maxBeeps > 0 ∧ beeps.size ≥ maxBeeps) then break
    if c.q = some .BEEP then beeps := beeps.push c.t
    c := c.step M
  return (c, beeps)

/-- Register values read from the tape: blocks after the last `00` gap. -/
def Cfg.regs (c : Cfg) : List ℕ :=
  let tape := c.L.reverse ++ c.a :: c.R
  -- find the start of the register file: after the end of the gap following the path
  let rec blocks : List Bool → ℕ → List ℕ
    | [], _ => []
    | true :: xs, n => blocks xs (n + 1)
    | false :: xs, n => if n = 0 then [] else (n - 1) :: blocks xs 0
  let rec dropGap : List Bool → ℕ → List Bool
    | [], _ => []
    | false :: xs, z => dropGap xs (z + 1)
    | true :: xs, z => if z ≥ 2 then true :: xs else dropGap xs 0
  -- skip leading zeros and the marker/path, then the gap
  let t1 := tape.dropWhile (· = false)
  blocks (dropGap t1 0) 0

/-! ## State count -/

/-- All states reachable from the writer start (BFS over the transition table). -/
partial def reach (M : Mach) : Std.HashSet Q :=
  let rec go (todo : List Q) (seen : Std.HashSet Q) : Std.HashSet Q :=
    match todo with
    | [] => seen
    | q :: rest =>
      if seen.contains q then go rest seen else
      let succ := [M.δ q false, M.δ q true].filterMap (·.2.2)
      go (succ ++ rest) (seen.insert q)
  go [.Wr 0] {}

end IPP
end BBB
