# Design: an instruction-pointer / shared-DAG backend for the BBB beeper

Status: design (2026-11-29). Replaces the inlining block-layout backend (`BL`, `BLS`), whose
cost is `p + 6 ... p + 15` states per operation (p = register position), 3945 states for
the round program. Model: the NQL / TMBuilder machines (see `zf-machines.md`).

## 1. Measured size (prototype, `#eval` on `BP5.ROUND` + flag test)

Compiling `St` into a binary tree (scheme in section 3) gives

| | value |
|---|---|
| cons nodes, no sharing | 316 |
| **distinct cons nodes (shared DAG)** | **258** |
| depth | 42 |
| distinct leaves (op, register) | 62 |

Estimated total: DAG 258 + register chains ~70 + shared automata and IP walking ~40 +
INIT ~40 + writer (registers 52 + gap ~45 + constants) ~ 120  =>  **N0 ~ 550** (now 4312).

## 2. Tape layout

```
0^∞  1  b_1 b_2 ... b_d  [1]  0 0 ... 0  |  R_0  R_1  ...  R_25  0^∞
     ^marker  path (IP)  ^end mark       ^ cell 0: register file (BL blocks 1^(v+1) 0)
```

* The **path** `b_1 ... b_d` is the position in the program tree: bit `b_i` says which child
  (0 = left, 1 = right) of the i-th cons node on the way down. Cells after the path are 0,
  so a path is implicitly extended by zeros (= leftmost descent).
* The **end mark** is a 1 written right after the path while a leaf is being executed, so
  the way back from the register file can find the end of the path.
* The gap between the path and cell 0 holds at least `depth + 3` cells, so at least two
  zeros always precede cell 0. That is the condition the `BL` home walk needs.
* The register file is exactly the current `BL` encoding. Its left end stays at cell 0,
  because insert and delete only shift the part to the right of the register. So the
  existing lemmas `reach_carry`, `reach_del` and `runs_home` are reused.

## 3. Program trees

```
Leaf ::= inc r | dec r | dnz r | brk k | cont k | beep
Tree ::= leaf Leaf | cons Tree Tree
```

One TM state per **cons node**: it reads the current path bit and moves right into the
left or right child. Reaching a leaf means jumping into the shared framework, so leaves
cost no states of their own.

* `inc r`, `dec r` (saturating): perform the operation, then **advance**.
* `dnz r` (decrement-if-nonzero): nonzero, so decrement and advance; zero, so **break 1**.
* `brk k`: finish k extra enclosing left subtrees, then advance.
* `cont k`: clear the path back k right-steps (restart a loop), then go to the root.
* `beep`: one transition through the designated beep state, then advance.

Path updates, done by walking left from the end mark:

* **advance** (= `brk 0`): turn trailing 1s into 0, then the first 0 into 1. This is binary
  increment with truncation: the next leaf in left-to-right order.
* **break k**: clear 1s; at a 0, clear it and do `break (k-1)`.
* **continue k**: clear cells until k ones have been cleared, then walk to the root.

All of these are position-independent, which is what makes sharing sound: a subtree means
the same thing wherever it occurs.

Compilation from `St` (as measured in section 1):

| `St` | tree |
|---|---|
| `seq s t` | `cons (C s) (C t)` (`nop` dropped) |
| `rep x b` | `cons (dnz x) (cons (C b) (cont 2))`, for `b = nop`: `cons (dnz x) (cont 1)` |
| `clr x` | `rep x nop` |
| `ifz x s t` | `cons (cons (dnz x) (inc x ; C t ; brk 1)) (C s)` |
| `ifzD x s t` | `cons (cons (dnz x) (C t ; brk 1)) (C s)` |
| `add`, `mv`, `mv2` | the usual loops (temporary register for `add`) |

Whole program: `main = cons INIT (loop forever (ROUND ; ifz f nop (dec f ; beep)))`.
INIT runs once, the round loop never exits, and there is no IP overflow and no Frag exit.

## 4. The framework (shared states)

1. **Leaf entry.** Write the end mark, then walk right over the zeros of the gap to cell 0.
2. **Register chains.** For every operation type and every register index i, one state:
   skip one block and go to the state for i-1. At index 0, enter the shared automaton.
   About 3 states per register, shared by all instructions. This replaces the `p` states
   that every single operation pays today.
3. **Shared automata:** `inc` = BL carry insert, `dec` and `dnz` = BL look-ahead delete
   with zero test (two exits).
4. **Home and back to the IP:** BL home walk to cell 0, then left over the gap zeros to the
   end mark, then erase it.
5. **Path update** (advance / break k / continue k), then **return to root**: walk left to
   the marker and step right into the root node's state. Two ways to find the marker:
   (a) the NQL trick, where valid paths contain no run of more than Z zeros, so the walk
   stops after Z+1 zeros and goes back to the first 1 (Z + 2 states); or (b) count.

## 5. Proof plan (Lean files)

* `IPT.lean`: syntax `Leaf`, `Tree`. Abstract machine: configuration = (path, registers),
  step = dispatch the path in the tree, execute the leaf, update the path. Big-step lemmas
  for seq, loops and branches, proved once for any position (context = list of ancestors).
* `IPC.lean`: compiler `St → Tree`, theorem: from the start of `C s` the abstract machine
  reaches "advance out of `C s`" with registers `St.sem s r` (under the `St.Ok` hypotheses).
* `IPDag.lean`: hash-consing `Tree → table of distinct nodes`, with the lemma "entry i
  denotes subtree s_i". The table and its length are checked by `decide +kernel`.
* `IPTM.lean`: the TM (state type = framework ⊕ Fin (table length)), the tape encoding of
  section 2, and the simulation theorem: one abstract step = a finite TM run between
  encoded configurations. It visits the beep state exactly when the leaf is `beep`. The
  register part reuses `BL` lemmas; the new tape reasoning covers the IP walks only.
* `IPTop.lean`: writer (registers with pre-loaded a, b, e, then marker and gap); the
  beep times of round j are increasing and occur iff `Gh.bit M j`; then reuse
  `Gh.beeps` / `Bits` for `G N < BBB N`. Kernel-computed constant, new N0, update
  `Spec`/`Coq`.

## 6. Optimisations for later (not in the first version)

* Balanced `seq` trees, which reduce the depth and hence the gap.
* NQL alignment tricks: move `nop`s so that more subtrees coincide (Wade: 588 → 549).
* Peephole removal of no-op transitions (Wade: 636 → 588).
* Bootstrap loop that creates the empty registers instead of writing them (52 states).
* Program-level changes (mirrored LEFT/RIGHT, `divmod` without `skip`) now pay off fully:
  every operation removed saves about one state, and duplicated code is free.

## 7. Prototype results (2026-11-29, `BBB/IPProto.lean`, `tools/IPSim.lean`)

Executable prototype of the whole machine (tree compiler, hash-consed DAG, full transition
table, writer, zipper simulator). Build and run: `lake build ipsim`, then
`.lake/build/bin/ipsim pieces` (macro tests) or `.lake/build/bin/ipsim N rounds fuel`.

* Unit tests (inc, dec, clr, add, mv, mv2, rep, ifz, ifzD, nested loops, POW, SIM, BODYM,
  UPD, CLRS, MLOOP) agree with an array interpreter of `St.sem`.
* Rounds t = 0..5 for N = 1 agree with `St.sem` (0.5M ... 160M TM steps per round).
* The full machine (writer, INIT, endless round loop, beep leaf) beeps exactly once in
  560M steps, at the round predicted by the abstract flags.
* **State count, measured: 566 + a + b + e** (+ n for the input):

  | part | states |
  |---|---|
  | DAG nodes (INIT + round + flag test) | 275 |
  | end mark + gap skip per (op, register) pair | 104 |
  | register chains (2 x 25) | 50 |
  | writer (blocks 52, gap 45, marker 1) | 98 |
  | shared framework (inc 6, td 15, returns, break/continue, root walk, beep) | 39 |

* With K = 3 * 14^2 = 588: 566 + 19 = 585 <= 588, so **N0 = 588** (not yet proved).
  This compares with 4312 now.

Note: compiled code evaluating `St.sem` on function registers blows up exponentially
(closures are recomputed). Tests use an array interpreter `semA` instead.

Cheap next levers: balanced `seq` trees (the gap is depth + 3 = 45), a register layout
sorted for this backend, and cutting the per-pair cost (Wade's selector trick).

## 8. Prototype 2: register selection by a hole (2026-11-29, `BBB/IPProto2.lean`)

Prototype 1 pays about 8 states per register (end mark + gap skip per (op, register) pair,
a chain state per op, 2 writer cells). Prototype 2 follows Wade's TMBuilder instead:

* The selected register is marked by a *hole*, an extra `0` before its block. "Nothing
  selected" is the `00` at the end of the file. A dummy first block is never selected.
* A leaf for the register with chain index k (k-th from the end) makes k dispatch passes.
  Each pass runs `SEL`, which moves the hole one block to the left. The passes are counted
  in unary in the cells right after the path (chain state `D op k`: 1 = pass done, go to
  `D op (k-1)`; 0 = do a pass). Then the operation acts on the selected register:
  `inc` fills the hole with a 1 (no shifting); `dnz` shifts everything left of the hole one
  cell right with a 2-state loop (which removes the hole), and if the value is nonzero,
  removes the register's first 1 and shifts once more.
* So only 2 states per register (`D inc k`, `D dnz k`), and a framework of 41 states.
* Every `dnz` moves the file right, so the gap grows by itself. With the INIT registers
  at the end of the layout an initial gap of 11 suffices, and after INIT the gap is
  4015 cells, far above the maximum path + counter length (62 + 26 + 3).

Measured: **434 + a + b + e states** (DAG 276, chains 52, writer 54 + gap 11,
framework 41). With K = 7 * 4^3 = 448: 434 + 14 = 448 <= 448, so **N0 = 448**
(prototype, unproved). Runtime is about 80 times longer than prototype 1, which does
not affect the score.

Tests: all macro tests, BODYM, MLOOP(64), GH and round 0 agree with `semA`; INIT with
the real constants (3, 14, 2) and gaps 11 to 29 agrees.

Next levers: the DAG (program-level: fewer and shared operations), the 27 writer blocks
(a bootstrap loop creating empty registers, as Wade's 6-state boot), fewer registers
(each costs 4 states: 2 chain + 2 writer).

## 9. Proved (2026-11-30): N0 = 539

Files: `BBB/IPT.lean` (abstract machine, compiler, validity), `BBB/IPTM.lean` (Turing machine,
tape-level lemmas, `sim_reach`, writer, restriction), `BBB/IPSmall.lean` (concrete machine,
kernel checks, rounds, final theorem `BBB_gt_iterBB_539`).

| part | states |
|---|---|
| machine states (276 DAG nodes, 52 chain, 29 framework, BRK 0/1, CONT 1, W 0..4, SEEK) | 366 |
| writer (marker, path bit, gap 89, dummy block, 26 register blocks) | n + a + b + e + 145 |
| beep and back states of `topM` | 2 |

K = 11 * 7^2 = 539, overhead 533. The proof uses a static gap (89 = depth 61 + 26 registers
+ 3 - 1), which is the difference from the prototype's 448: there the gap starts at 11 and
grows with every `dnz` before deep nodes are reached. Making that argument formal is the
next step.

Differences from prototype 2: rounds end at `exit` leaves (Frag exits for `Rounds.topM`,
which adds 2 states), the body restarts at `CONT 1`, and the beep state of the prototype is
replaced by `topM`'s beep state.

## 10. Per-leaf gap requirement (2026-11-30): N0 = 507

The gap requirement is per leaf: `|path| + chain index + 3` for register leaves (`|path|` for
control leaves), at most `Fmin`. With the layout sorted so that registers used deep in the
tree come last, `Fmin = 66` (instead of 61 + 26 + 3 = 90), so the writer's gap is 65.
Overhead 507 = (a + b + e + 121) + 366 + 2, K = 3 * 13^2 = 507.

## 11. Dynamic gap (2026-11-30): N0 = 468

`BBB/IPTC.lean`: runs of compiled code are *localised* (every executed leaf is in the
subtree) and *counted* (at least `cntLB` nonzero `dnz` steps; a loop `rep x b` counts `r x`).
`IPTM.sim_reachC`: a counted run below `q0` whose leaves need at most `F0` is realised with the
gap growing by 2 per nonzero `dnz`. Round 0 = INIT (leaves need ≤ 17 with INIT's registers
last in the layout; `N := N + Mc` performs `Mc = K` nonzero `dnz` steps, so afterwards the gap
is ≥ 17 + 2K ≥ 71 = the static requirement of the whole tree), then round 0 as before.
Writer gap 16; overhead 461 = (a + b + e + 72) + 366 + 2; K = 13 * 6^2 = 468.
