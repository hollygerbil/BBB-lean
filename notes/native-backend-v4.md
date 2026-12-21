# Native backend v4: design toward N0 < 150 (2026-12-02, branch small-v2)

Written by Claude (Anthropic) under Alon Yuval's direction. Paper design only, nothing simulated
or proved yet.

## Why
Measured (notes/framework-v4.md): with the IP compiler every guest costs 90-105 DAG nodes, the
program floor is ~120 nodes, total ~195. The cost is arithmetic on unary counters (half 10,
dbl/addh 6, H 13, WRAP 9). A native tape design does the guest's stream/queue work directly on
binary strings.

## Principle: keep the mathematics, replace only the machine
The new machine must realise the SAME abstract round function as the 199 proof
(`V3.roundRes`: x0 = 3, two passes, GH = sum of event times over codes m < 2^2^x with fuel t,
beep for every event at exactly t). Then V3Guest / V3Query / V3Chain / the dominance part are
reused unchanged; the only new proof is "the native TM realises roundRes with the same beeps"
(analogue of IPTM + V3Round, but for a hand-designed machine). Any change of the guest or beep
rule must be weighed against redoing those layers.

## Tape layout (draft, left to right)
```
 [writer marker] [t: unary fuel] # [x: unary sum/value] # [c, y: chain counters, unary] #
 [m: code counter, binary, width W = 2^x] # [A: stream copy of m with a cursor] # [D: queue] _
```
- Separators: binary alphabet, so a region boundary is a pattern (e.g. `00` inside regions
  written as pair-encoded symbols `1x`). Pair encoding doubles walking states; alternative:
  unary regions `1^v` separated by single `0`, binary regions pair-encoded only where needed
  (A, D, m).
- The guest regions (A, D) are rightmost: they grow (D) without shifting anything.

## Components and rough state estimates (binary states)
| component | content | est. |
|---|---|---|
| guest microstep | read token at the A cursor (`1` = END, `0 c`), wrap A at its end, pop front of D into the mode (state), append c at D's end if mode, empty D -> event | 25-35 |
| fuel tick | consume one unit of a working copy of t per microstep; zero -> end of RUN | 5-8 |
| event | x += s (s = microsteps so far = t - remaining fuel): unary copy | 6-10 |
| beep | event while the fuel copy is exactly exhausted -> beep state | 1-3 |
| code enumeration | m := 0 with width 2^x (build by doubling), binary increment, overflow = done | 12-18 |
| per-code reset | copy m into A, clear D, restore fuel copy | 8-12 |
| pass / chain | c := x; repeat c: x := GH(x) (unary copies) | 12-18 |
| round | x := 3, two passes, t := t + 1, loop | 5-8 |
| walks between regions | shared "go to separator k" routines | 10-20 |
| writer | marker + initial tape | 3-6 |
| **total** | | **~90-160** |
The spread is large. Reference points: Shunia's RH machine 120 states (5 registers); Neary-Woods
small universal TMs (15 states / 2 symbols for bi-tag) suggest the guest core can be ~20-30.

## Main risks
1. Walking cost: every region change needs a scan over unary data; with pair encoding each scan
   state doubles. Must design the separators first (decides 20-40 states).
2. The unary sum x grows enormously (fine for the machine, but simulation of full rounds is
   impossible; test only components and early rounds against `gprime.run` / V3 reference).
3. Proof: a ~130-state hand machine needs tape invariants for every region and a step-by-step
   simulation proof; no reuse of IPTM. Estimate: comparable to the IPTM + V3Round work.

## Plan
1. Fix the tape encoding (separators, pair encoding or not) on paper, with the walk routines.
2. Python DSL for 2-symbol TMs (named states, macros, state counter, beep tracking) in
   tools/native/, simulator in C (tools/native/sim.c exists) for long runs.
3. Build and unit-test components in this order: guest microstep (vs `gprime.run`), fuel/event,
   code enumeration, reset, pass/chain, round. Compare beeps of the whole machine with a Python
   reference of roundRes for early rounds.
4. Count states. Only if the count is clearly < 150 (with margin for proof-driven changes):
   design the Lean proof.

## Step 1: tape encoding and walks (2026-12-02, paper)
### Decision: pair encoding everywhere, 4 symbols
Every logical cell = 2 physical cells, aligned (the head always enters a pair at its first cell):
| pair | name | use |
|---|---|---|
| `11` | L1 | live bit 1 / unary unit |
| `10` | L0 | live bit 0 |
| `01` | G  | gap: consumed cell, mark, or region separator |
| `00` | B  | blank (right of the used tape, never inside) |
A unary number v = `L1^v`; regions are separated by one G; consumed cells become G too, so a
separator is "a G followed by a live pair of the next region" — walks count separators by state.
Why pairs and not plain unary: the guest needs binary data (A, D, m) and marks (fuel position,
consumed cells); with one cell per bit there is no room for marks. Cost: reading a symbol takes
2 states (first cell, then second cell) instead of 1.

### Walk routines (shared)
- right over live pairs until a G/B: 2 states (R: read first cell, 1 -> R' skip second; 0 ->
  stop/decide by second cell). Left walk: aligned, read first cell of each pair while moving left
  by 2: 2 states (Lread, Lskip).
- "go to the k-th separator" = k copies or a counter in state; we keep k small by layout.

### Layout (left to right) and the life of one code
```
 [x: L1^x] G [m: master code, binary, width W] G [fuel: G^s L1^(t-s)] G [A: G^consumed live...] G [D: G^popped live...] B
```
- fuel: the t units; a tick turns the leftmost live L1 into G (s = number of G's = microsteps).
- A: a working copy of m; reading a token turns its pairs into G; at the end (all G): wrap =
  copy m again over the A region (A region keeps its width W, so nothing shifts).
- D: pops turn the front pair into G, appends write at the B boundary: D drifts right, only
  blanks to its right, nothing to shift.
- One microstep (head starts at the fuel region): tick (L1 -> G; none left -> RUN over),
  walk right to A's first live pair, read token (1 | 0 c) consuming it, then
  END: walk to D's first live pair; empty -> EVENT; else pop into the mode bit, stored as the
  pair just right of the last G of D? (open: mode storage, see below).
  0 c: if mode: walk to B, append c.  Walk back left to the fuel region.
- EVENT: x += s: for each G in fuel add one L1 to x — but x is left of m and fuel; unary add
  across regions needs shifting (x grows). Fix: keep x at the RIGHT end? Then D collides.
  Open problem 1: where x lives (it grows by huge amounts each event).
- Open problem 2: the mode bit. Options: (a) in the state (duplicates the microstep loop: +25),
  (b) as the first pair of D's G-run (a mark pair `01` vs ... needs a 5th symbol), (c) leave the
  popped bit live and pop lazily: D's front live pair IS the mode; pop it at the next END
  (then "empty" = only the mode pair left). (c) needs no extra symbol: preferred.
- Open problem 3: the per-code reset (clear D to G/B, refill fuel from t, copy m into A) costs a
  copy routine (~8) + clears; the code counter m increments in place (binary +1 on pairs: ~4).

### Open problem 1 (x placement) — candidate answers
- x on the far left, growing to the LEFT (the machine may use the left half-tape: x's left end
  moves left, nothing shifts). The writer puts the marker... BBB machines start on a blank tape,
  both directions free. Adding s units = walk to x's left end and write L1 there, s times, i.e.
  one round trip per fuel G (time is irrelevant). ~8 states.
- The same trick for every growing unary value: values that grow sit at the left end and grow
  leftwards; only one region can do that, so the chain values (y, c) must be reset-and-copied
  inside fixed-width or right-growing space. To be designed with the chain (step 3 of the plan).

Next: decide open problems 1-3 concretely, then the DSL and the guest microstep (tested vs
`gprime.run`).

## Step 2: guest microstep built and tested (2026-12-02, tools/native/v4guest.py)
Decisions taken: separators = B pairs (3 regions: fuel, A, D); fuel = G^s L1^(t-s) (tick turns
the first L1 into G); A read and consumed in place, A exhausted (walk hits B) = token "0 0";
lazy pop (D's first live pair = mode bit b, initial D = [L1]); after a halt D has no live pair,
so appends are skipped and every END is an event (exactly refRun3).
Result: **55 states** for tick + token read + append + END/pop/halt detection + return walk,
exits RUNOVER / EVENT / WRAP handled by the test harness. Test: all m < 2^W, W = 1, 2, 4, 8,
t < 14, event lists equal to refRun3: **0 mismatches**.
Cost breakdown: tick + fuel walk 6, token read 6, c carried in state through the A walk and the
D walk/append (x2: 18), END scan with the wrap flag z (x2: 12), pop 4 (in the z copies), return
over 3 separators 10.
Levers seen: (1) c duplication (18 -> ~10?), (2) z duplication (12 -> 6 if wrap were decided
differently, but that changes the guest semantics), (3) return walk (10): a layout with fewer
separators between D and fuel.
Rest of the machine still to build: wrap copy, event (x += s, beep), per-code reset,
enumeration of m with width 2^x, chain/passes, rounds, writer. Rough estimate for them ~90;
total ≈ 145 now, ≈ 130 with the levers. Tight but possible.

## Step 3: guest levers (2026-12-02): 55 -> 49
Layout v2: B [fuel: L1^(t-s) G^s] B [A] B [D] B — the tick is done at the END of the return
walk (the walk reaches the fuel from the right and ticks the rightmost L1), so no separate
"go to fuel start"; the pop is one copy and the wrap test ("rest of A all zero") is done on the
way back (zone A of the return walk with a pending flag). **49 states, 0 mismatches** (same test).
c duplication (18) kept: every alternative (D left of A, mode near A, lazy append) costs as much.

## Step 4: full count on paper (2026-12-02) — native v4 does NOT reach < 150
Layout: [x, grows left] B [c] B [t] B [m] B [garbage G*] B [fuel] B [A] B [D] B, guest area
rebuilt at the right end for every code (old one turned into G garbage).
| component | content | states |
|---|---|---|
| guest microstep | built and tested | 49 |
| event | walk to x's far end (BB detection), add s units one trip each, back over 5 separators, beep | 20-25 |
| wrap / A := m | binary copy across 3 separators; the source mark must keep the bit (no 5th pair symbol) | 25-30 |
| per-code setup | fuel := t (unary copy), D := [L1], old area -> garbage (A via the wrap copy) | 18-22 |
| code enumeration | binary +1 on m, overflow = done | 5-6 |
| POW | m width 2^x by x doublings | 12-15 |
| chain | c := x (unary copy), repeat c | 14-18 |
| round | x := 3, t := t + 1 (t grows in the middle: relocate), loop | 12-15 |
| glue walks, writer | | 12-15 |
| **total** | | **≈ 170-195** |
Why: on a 2-symbol tape every cross-region transfer (copy, event sum, wrap) needs its own walks
with separator counting (2-3 states per separator per direction, doubled when a bit is carried),
and there are ~6 such transfers. The IP framework pays these costs once (shared register
selection); a native machine pays them per routine. Conclusion: native v4 lands around the
current 199, not below 150. Not pursued further without a new idea for transfers (e.g. all
transfers through one shared "carry a unit/bit between two marked places" routine with the
destination encoded on the tape).

## Step 5: literature + ideas (2026-12-02)
Searched: small BBB / BB(BB) constructions (nothing smaller published), Shunia RH 120 (only a
wiki table entry found), Korec small universal register machines (22 instructions; our pc-dispatch
measurement G3 makes them 177+), binary tag systems (Neary 2013: 2-symbol tag systems universal,
via cyclic tag), Cappallo arXiv:2609.10592 (tag step in closed form: c = 2^n + word, step =
floor(c/2^v) + 2^(len-v)·(...) — same "halve to pop, power of two to append" as ours, no saving).
Idea evaluated on paper: **native half/dbl ops in the IP framework** (in-place halving with the
remainder as a result, doubling), used only by the low-index registers A, D, P, Mc:
guest H 13 -> 1 leaf, START 39 -> ~25, dbl 6 -> 1, POW 16 -> ~8: DAG ~124 -> ~76; cost: two
routines (~10-15 + ~8 states) + short chains (~6): **≈ 175 total**. Better than 199, not < 150.
Assessment: every route found (program, guest, native backend, native ops) lands at 175-200.
< 150 needs a qualitatively new idea (on the level of Shunia's "reformulate the search").

## Step 6: native half/dbl MEASURED (2026-12-02, tools/Nodes.lean G4) — no gain
Placeholder leaves for `halfB u z o` (halve u, branch on the remainder; b and the mv's disappear)
and `dblN u`: RUN 90 -> 72, POW 16 -> 10, ROUND 123 -> 100, machine DAG 124 -> **101 (-23)**.
The paper estimate (-48) was wrong: addh (x3), WRAP, HALT, the round glue and the loops remain.
Cost of the native ops: a halving routine on a unary block (delete every second one, compact the
file, report the remainder: >= 15 states) + doubling (>= 10) + op chains (>= 6): >= 31 states.
Net ≈ +8: **no gain** (≈ 199-207). Not pursued. The ~175 estimate of step 5 is withdrawn.
