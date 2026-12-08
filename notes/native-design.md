# Native beeper design (branch `small-v2`, no Lean yet)

**Authorship note.** "Hand-written" / "native" in this file means the Turing machine is designed
state by state instead of being produced by the St -> IP-tree compiler. It is NOT written by
hand by Alon Yuval: the design, the state tables and the test code are written by Claude
(Anthropic), directed by Alon. Nothing here is proved in Lean yet; correctness is checked only
by simulation.

## What the machine must do (unchanged mathematics)
Round t = 1, 2, 3, ...:
- x := K (a constant >= the state count; built at start-up).
- Chain: y := g_t(x); then repeat y times: x := g_t(x)  (gives >= BB^[BB K](K) once correct).
- g_t(k) = max runtime <= t of the guest machines of size k; FLAG if some guest of a
  queried size halts at exactly step t.
- Beep iff FLAG; clear it.
Correctness sketch (to be proved later): after the chain stabilises the queried sizes are a
fixed finite set, so exact-t halting events are finite (finitely many beeps); at round
t = final chain value the last query's champion halts at exactly t (a beep at a round >= F).

## Freedom we exploit: the guest class
The guest class C_k only has to be finite and contain every k-state 2-symbol TM with the same
runtime. Extra "junk" guests are harmless (they only make g larger, still <= t). So C_k =
all bit strings of a length L(k), read by the cheapest interpreter we can write.

Guest code (after Morse's guest): a cyclic list of entries `w d 1^j 0`.
- Executing the current entry: write w, move by d, then advance j entries cyclically (j >= 1);
  j = 0 means halt (the halting transition counts as a step, as in BB).
- Then, if the guest symbol under the head is 1, advance one more entry.
- A k-state TM is the list of entries (q,0),(q,1), q = 1..k, with j = target distance
  (2k when the target is the entry itself). So L(k) = 2k(2k+3) bits suffice; all strings of
  that length are enumerated by a binary counter.

## Tape layout (draft)
[guest tape, pair-encoded with head mark] [queue Q = rotating guest code] [step marker on T]
[T = unary block of length t, with prefix Y = current max] [k / x / c counters] ...
- The step counter runs along T: each guest step advances a mark; reaching the end of T =
  out of fuel. On a halt at step r: if r > y extend the Y marks to r (max for free); if r = t
  set FLAG. No separate max routine.

## State estimate (binary states, rough)
| part | estimate |
|---|---|
| guest step (read symbol, rotate entries, write, move, fuel mark) | 60-80 |
| enumerate codes (binary counter on L-block, build L(k)) | 25-35 |
| reset guest tape / queue per code | 15-25 |
| halt handling: max via Y marks, exact-t FLAG | 10-15 |
| chain loop (first call sets count, then iterate, copy y to x) | 20-30 |
| round loop, grow T, beep and clear FLAG, start-up constant K | 15-25 |
| **total** | **~150-210** |
Reference point: Morse's native machine with a guest interpreter and enumerators is 278.
This table is a guess until the machine is written and simulated.

## Workflow
1. Python DSL for 2-symbol TMs (named states, macros), simulator with beep tracking and state
   counter (tools/native/).
2. Write and unit-test components on small tapes; then the full machine; compare its beep
   rounds with a high-level Python reference of the round algorithm for small K.
3. Count states; only then decide about Lean.

## Detailed pass over the guest step (2026-12-01) — the estimate goes UP
Working out the guest step at the tape level shows where the states go:
- With 4 logical symbols (`_ a 0 1`, pairs of binary cells) every data region needs markers;
  a 4-way read costs ~2-3 binary states, so logical counts must be multiplied by ~2.2
  (Morse: 129 logical -> 278 binary).
- Walking between head, fuel block and program pointer: ~9 logical states per step even when
  fuel is consumed on the way, more if the head symbol must be carried (x2).
- Relative jumps need a counter (skip j entries while remembering j): a scratch counter or
  Morse-style tokens in the gap, ~10-15 logical states. Pointer wrap-around at the end of the
  cyclic program: ~5-15. Carrying (w, d) back to the head: x4 walking copies, or two trips.
- Guest tape growth into a neighbouring region needs a shift routine (~5-8) plus a return walk.
Realistic guest step: 40-60 logical = 90-130 binary states. Whole machine: ~250-330 binary.
That is about the same as route A (~290-310) with the current verified compiler, for far more
work and a Lean proof from scratch. Reaching 200 natively would need a much smarter guest
model (no jump counting, no wrap, no carries) that I do not have yet.

## Literature outside the BB community (2026-12-01) — changes the picture
- Small universal TMs (Woods & Neary, survey arXiv:1110.2230; Neary & Woods, Fundamenta
  Informaticae 2009): a **15-state, 2-symbol** universal TM simulating bi-tag systems;
  6-state/4-symbol for bi-tag; polynomial-time TM -> cyclic tag / 2-tag simulation
  (Neary-Woods, O(t^3 log t)), so runtimes are only increased, never decreased.
- Consequence: the guest interpreter does not need to simulate TMs directly. Guest class =
  tag systems (or cyclic tag) of size L(k) such that every k-state TM compiles into one with
  a halting time >= its own (monotone in t, finite class). Interpreting a tag system needs only
  queue operations (read front, delete, append production): a ~15-25 state core, versus 90-130
  for the direct TM guest above.
- Remaining parts: fuel tick inside the interpreter's main scan (count guest cycles), halt
  -> max/flag, enumeration of encodings, chain, rounds. New rough total: ~120-180 states.
- Risks: (1) junk encodings must never let the interpreter leave its region (walls ->
  treat as halt); (2) later Lean proof needs a verified TM -> tag-system compiler with an
  explicit size bound L(k) (known constructions, but real work); (3) L(k) must be computable
  by the beeper cheaply.
- Also: the ZF machines (tiny-zf 308, Wade ~390) run a proof checker, a far bigger task than
  ours, in fewer states. So 400 is clearly not near the floor for our statement.

## Research round 2 (2026-12-01)
1. **Shunia, arXiv:2609.30306 (Sep 2026): 120-state binary TM equivalent to RH.** Same
   architecture as ours (Wade's TMBuilder: decision DAG + register framework). 122 reachable =
   **59 framework + 63 DAG, only 5 registers**; then bisimulation (-1) and reachability-restricted
   merging (-1). The paper says the big reduction (744 -> 120) came "primarily by reformulating
   the underlying arithmetic search", not from a minimiser. Lesson: our DAG (220-252 nodes, 20-24
   registers) is the problem; a smarter *program* with ~5-8 registers could land near 150 with
   our existing verified compiler. Verification there: simulation + certificates, no proof assistant.
2. **TM -> cyclic tag, explicit size** (Neary-Woods ICALP'06 [14], as sketched in Cotler et al.,
   arXiv:2510.08342, Lemmas D.15/D.16): TM -> clockwise TM (time O(t^2)); binary clockwise TM
   with m states -> cyclic tag system with 2z appendants, z = 30m + 61, each appendant length
   <= 3z, time O(m t^2 log t). Runtimes only grow. Cyclic tag step: delete front bit; if it was 1
   append the current appendant; advance the appendant pointer cyclically; halt on empty word.
   No jumps, no carries: the cheapest guest to interpret.
3. **No need to compute L(k).** Let the query size be a plain bit-length bound: g'(x) = max
   halting time <= t over guest codes of length <= x. Then g'(x) >= BB(c*sqrt(x)) roughly; two
   applications of g' dominate one BB once BB(n) >= C n^4 (needs a simple provable lower bound
   on BB, e.g. from binary-counter machines). So the chain just applies g' twice per BB.
4. Combined with the start-value trick (x0 = 4, apply g a few times; only BB(4) >= 107 and
   BB(m+1) >= BB(m)+1 are needed) there is no constant to build.
5. Small extras: bisimulation + reachability-restricted state merging (Shunia; Morse's SAT
   merging) typically 1-3%.

## Two candidates to prototype (simulation only, no Lean)
- **R (register program, existing verified compiler):** cyclic-tag guest in register arithmetic
  with very few registers; measure with tools/Nodes.lean. Cheapest to prove later.
- **N (native):** direct TM with a cyclic-tag interpreter (~25-40 states est.) + fuel/max/flag +
  chain; Python DSL + simulator.

## Prototype result: cyclic-tag guest as a register program (2026-12-01, tools/Nodes.lean CT/CT2)
- CT2.GH (enumerate all codes < 2^x, run each as a cyclic-tag guest with fuel t, slack
  Y' = min remaining fuel at halt -> y = t - Y', flag = (Y' = 0)) matches an independent list-based
  reference for x <= 6, t <= 11 (0 mismatches). 17 registers.
- **Size: 160 DAG nodes** (RUN 126, MICRO 98: START 54, APP 48) vs P12.GH (TM guest) 191.
  Only ~30 nodes better: the queue needs halvings/doublings too.
- Measured primitive costs in our compiler (standalone DAG nodes): inc 0-1, clr 1, mv 2,
  add 6, dbl 6, half(+mv) 10, ifz 4, rep 2. Arithmetic macros dominate everything.
- Projection with CT2: ~190 nodes + 34 (17 regs) + 38 framework + ~10 tiny writer + 2 ~ 275.
  Same ballpark as route A. The guest model is not the bottleneck; **the cost of arithmetic
  macros is.**
- New lever (most promising): give the IP framework *native* composite instructions (mv, add,
  half, dbl implemented once as tape routines in the framework, ~5-10 states each, shared),
  so each use costs ~1 leaf instead of 6-10 nodes. Wade's framework and the RH machine work at
  this granularity. Rough effect: GH 160 -> ~70-90 nodes, total ~170-200.

## Research round 3 (2026-12-01): "state and a half" / information view
- The idea "store more in one state when something is predictable" is a known technique:
  minimisation of incompletely specified machines (don't-care transitions; exact = compatibles
  + binate covering, NP-hard; Berkeley ERL reports 1993-96), done for TMs by Morse (SAT merge
  285 -> 278), Shunia (reachability-restricted merge, -1), Wade (bootstrap reuses an unused
  half of a framework state). A state whose one symbol never occurs is a *half-state*; a 0-only
  and a 1-only half-state can share one state.
- Measured on our published 400-state machine (C simulator, 5e9 steps, scratchpad cov.c):
  146 states used both symbols, **58 used only symbol 0**, 4 only symbol 1, 192 not yet reached
  (the run is still early). The 58 are the writer: it only ever reads blank tape, so half of each
  writer state is wasted. Few 1-only states exist to pair them with, so merging alone gives little;
  the fix is a *looping* writer (Wade's 6-state bootstrap) whose states read both symbols.
- Information view (rough): an n-state 2-symbol table carries about 2n·log2(4n) bits; at
  n ≈ 200 a state carries ~20 bits. A straight-line writer uses a state per tape bit (~1 bit per
  state, very wasteful). The IP decision DAG uses ~1 state per instruction (two pointers, close
  to the per-state capacity), but repeated macro expansions (half 10 nodes, add 6, dbl 6, each
  copy separate) are redundancy. Sharing them (native framework instructions, or memoised
  subroutines with tape-stored return like Wade's break ladders) is the compression lever.
  Our round is maybe 2-3k bits of real information -> ~120-150 states would be near a
  well-compressed encoding; this is only a heuristic, not a bound.

## Native framework ops: evaluated on paper; full cyclic-tag round measured (2026-12-01)
- How the framework works (BBB/IPTM.lean): a leaf `inc x`/`dnz x` enters a chain `D op k`
  (2 states per register: op x chain index), then shared routines (INC 4, DNZ ~14, return 6).
  A new native op would need its own chain per register (+R states per op) or a fixed operand
  register (then every use pays mv in/out, ~4 nodes). Estimated net gain of native half/add/dbl:
  only ~0-20 states (routines ~15-20 each). Not worth it in this framework.
- Full round with the cyclic-tag guest (RCT in tools/Nodes.lean: x0 = 4, G2 = g' twice, start
  value by two G2 steps, then c := G2 x, repeat c): **202 DAG nodes, 20 registers**, estimated
  total ≈ 202 + 40 + 38 + 10 (tiny writer) + 2 ≈ **292**. (Round semantics not yet tested end
  to end; GH part tested.)
- Conclusion: with this compiler architecture, every variant lands at ~250-300. The RH machine's
  120 comes from a program of ~60 nodes / 5 registers. To get near 200 we need a *program* of
  ~100 nodes and ~8 registers; no guest model tried so far gets the simulation part below ~120.

## Shrinking the program (2026-12-01) — status
All in tools/Nodes.lean; every step tested in the array interpreter against list-based references.
| version | change | DAG nodes | registers |
|---|---|---|---|
| RCT | first full cyclic-tag round | 202 | 20 |
| CT3 (GH only) | no G/I: wrap to the code itself, first appendant = initial data (class argument: encode bits as `b 0` so appendant 0 is only visited on pad steps); codes = the loop counter Mc itself (no m register) | GH 142 (from 160) | 14 |
| R3 | round: x0 = 4, 4 steps, then c := x, c double steps | 174 | 15 (+add temp) |
| **R4** | one nested chain loop (twice: c := x; c double steps); f cleared at round start | **170** | **16 (+add temp)** |
| R5 | subtraction moved into the chain step | 172 | 16 |
R4 end-to-end test: flags of rounds t = 1..9 equal the reference (0 mismatches), registers clean.
Estimated total for R4: 170 + 2·17 + ~38 framework + ~10 tiny writer + 2 ≈ **254** (framework and
writer numbers are assumptions until a real TM is built). Not proved; the chain's mathematics
(g' over code lengths, two g' per BB, start x0 = 4) is only a sketch so far.
Remaining ideas (small): fewer registers by sharing live ranges, cheaper wrap/flag, search over
orders/layouts (tiny-zf style). A big step (toward 200) still needs a new idea for the
simulation core (START+APP ≈ 90 nodes).

## Further shrinking (2026-12-01)
| version | change | DAG | regs | est. total |
|---|---|---|---|---|
| CT4 | tmp -> h (zero outside halving); D's front bit straight into b; outer "twice" loop unrolled through a shared wrapper (`.ifz 20 PASS SK`) | 172 | 14 | 252 |
| **CT5** | init through the wrap: data = [1], phase start, A = 0; the first START reads the dummy 1, wraps A := code and appends appendant 0 (runtime + 1 for every guest) | **171** | **14** | **251** |
Tests: CT5.GH = CT5.refGH for x ≤ 6, t ≤ 11; CT5.ROUND = CT5.ref for t = 1..9; 0 mismatches.

Fractran-style guest (evaluated on paper, not built): parse unary q, p per fraction (~20),
divisibility via divmod + restore (~30-40), multiply (~8), halt/wrap (~10): ~70-80 vs ~90 for
the cyclic-tag core, but the TM -> Fractran embedding (via counter machines, prime products in
unary) makes code lengths exponential in k, which breaks the cheap "two g' per BB" argument.
Not worth it.

Where we stand: ~251 estimated. Small levers are exhausted (each step now saves 1-2 nodes).
Remaining: automated order/layout search (~10-15), state merging (~3-6), program-specific
framework/dispatcher (~5-10) -> roughly 225-235. Below 200 still needs a new idea for the
simulation core (queue read + append ≈ 90 nodes).

## Max shrink pass (2026-12-01)
| version | change | DAG | regs | est. total |
|---|---|---|---|---|
| search | all orders of commuting statements in RUN init/cleanup and START (S5, ~2900 variants) | 171 (no gain) | 14 | 251 |
| CT6 | up-counting microstep counter cnt (reg 12); HALT: flag iff tc = 0, y := max(y, cnt) consuming cnt; no slack Y', no subtraction, no Y' init | 166 | 15 | 248 |
| **CT7** | GH moves x into the POW counter and accumulates the max straight into x (no y register, no move); wrapper test on h (16) | **158** | **14** | **238** |
Tests (CT7): GH vs CT5.refGH for x ≤ 6, t ≤ 11; ROUND vs CT5.ref for t = 1..9: 0 mismatches.
Estimate formula: DAG + 2·(regs + 1 add temp) + 38 framework + 10 writer + 2 (framework and
writer still assumed, not built).

## First real Turing machine from CT7 (2026-12-01): TM7
Built with the existing verified backend pieces (IPT.compile, IPTM.δ, writer states `Wr`),
code in tools/Nodes.lean namespace TM7 + `mainExport`; table exported and simulated in C
(scratchpad sim7.c; table format "i b w m j x", x = exit flag).
- Program tree: mainT = cons INIT (cons ROUND endT), INIT = `inc t` (rounds start at t = 1),
  ROUND = CT7.ROUND, endT = IPS.endT (dnz f -> exit true / exit false).
- Layout (shallow use first, deepest last): [20, 1, 3, 15, 12, 0, 11, 10, 5, 16, 9, 17, 25, 6, 8]
  (15 registers incl. the add temp 25). Z = 4 (W0..W4).
- Gap: static need max(|q| + kOf + 3) = 55; dynamic scan over whole rounds (3M abstract steps,
  6 rounds; gap grows 2 per nonzero dnz) needs an initial F of **30** -> writer gap g0 = 30.
- **Exact reachable state count (BFS from Wr 0): 289 = 63 writer (straight, one state per cell:
  30 gap zeros + 32 file cells + marker) + 226 body; + 2 (beep, back) = 291 states.**
  Body 226 = 158 DAG nodes + 30 chain states (2 per register) + 38 framework.
- Simulation from the blank tape: rounds 1..5 = quiet, quiet, BEEP, quiet, quiet, exactly
  CT5.ref (rounds 6, 7 running).
- Next: a looping writer (the straight writer wastes ~45 states; an IPW-style loop or a
  Wade-style bootstrap should take ~15-25) -> about 245-255. Also: an INIT prefix that pumps
  the gap early (each nonzero dnz adds 2) would shrink g0.

## Writer gap: where it comes from, and TM10 (2026-12-01)
- Gap demand = max over steps of (leaf depth + chain index + 3 - 2·nonzero dnz so far). For TM7
  the maximum is in the first ~8 steps (INIT `inc t`, `clr f`, the first `add c x`), driven by
  early registers having large chain indices (tools/Nodes.lean `scanWhy`).
- Gap pumping in INIT (inc r ×k; rep r (inc s ×k); clr s): demand 30 -> 19 but costs 9-11 DAG
  nodes; net ~0. Rejected.
- Layout local search (pairwise swaps, `layoutSearch`): best layout
  **[1, 3, 15, 12, 11, 10, 5, 16, 9, 0, 20, 17, 25, 6, 8]** -> initial demand **21** (full 3M-step
  scan confirms). Starting at the round with t = 1 written instead of INIT: also 21 (no gain).
- **TM10 = TM7 with that layout, g0 = 21: exact count 280 reachable (writer 54 straight + body
  226) + 2 beep/back = 282 states.** Simulation rounds 1..4 = quiet, quiet, BEEP, quiet (= ref).
  Table: scratchpad tm10.txt (format "i b w m j x").
- The straight writer is now the largest waste: 54 states for 21 gap zeros + 32 file cells
  ("10" × 16) + marker. Next: a looping writer.

## Looping writer -> TM11 = 257 states (2026-12-01)
Writer (tools/native/splice_writer.py replaces the straight Wr states of the exported TM10 table;
simulator tools/native/sim.c). Writes left to right: marker `1`, two zeros, a counter `1^K`
(K = 18, one state per cell), then an 8-state loop:
- A/B walk right over counter and file to the first double zero and write a block's `1` there
  (the block's `0` is blank);
- C/D walk left to the double zero left of the counter; E1/E2 step right and erase the counter's
  leftmost `1`; T: next cell `1` -> loop again, `0` -> counter exhausted -> F;
- F walks left over zeros to the marker, rewrites it and enters the program root.
Result: marker, gap = K + 3 = 21 zeros, K = 18 empty blocks (2 extra on the left are harmless:
registers are counted from the right end of the file), then blanks.
States: 3 + K + 8 = 29 (K = 18 forced by gap >= 21 and blocks >= 16).
**TM11 total = 29 writer + 226 body + 2 beep/back = 257.** Simulation rounds 1..4 = quiet,
quiet, BEEP, quiet (= reference). Not proved.
For the Lean proof later: the writer's output tape must equal `true :: replicate 21 false ++
encL (replicate 18 0)` (+ blanks) with the head on cell 1 in the root state; the body needs
`fileH` with extra leading empty blocks, i.e. lay padded with 2 phantom registers in front.

## CT8 / TM12 = 248 states (2026-12-01)
- CT8: no phase register. A microstep reads one appendant item; an end mark runs START inline
  (read + pop the front data bit into b, wrap A := code if A = 0, or HALT if the data is empty);
  START also runs once before the fuel loop (data = dummy [1]). START is shared through the
  wrapper `.ifz 16 START SK`. 152 DAG nodes, 13 registers + add temp. Tests vs CT8.refGH /
  CT8.ref: 0 mismatches.
- TM12 (tools/Nodes.lean): layout search -> [1, 3, 15, 12, 8, 9, 5, 10, 16, 0, 25, 20, 6, 17],
  gap demand 20; body 218 reachable states; looping writer with K = max(15 blocks, 20 - 3) = 17
  -> 28 states. **Total 28 + 218 + 2 = 248.** Simulation rounds 1..4 = BEEP, quiet, BEEP, BEEP
  = CT8.ref. Tables: scratchpad tm12.txt / tm12w.txt.

## More reductions, and a real bug found (2026-12-01)
Generic evaluator `evalRound` (tools/Nodes.lean): round St -> layout search, gap scan, BFS body
count, writer K = max(blocks, gap - 3), exact total; exports the table (scratchpad ev_*.txt).
| variant | change | DAG | regs | gap | body | writer | total |
|---|---|---|---|---|---|---|---|
| CT8 base | | 152 | 14 | 20 | 218 | 28 | 248 |
| a | flag saturated in GH (`ifz f (inc f)`), no `clr f` at round start (endT's dnz resets it) | 153 | 14 | 18 | 219 | 26 | 247 |
| b | c := 2x and one GH per iteration | 156 | 14 | 20 | 221 | 28 | 251 (rejected) |
| a + S=16 | the add temp of `desugar` is h (16), zero at every add site -> one register less | 151 | 13 | 17 | 215 | 25 | 242 |
| **a + S=16 + x0=5** | start value 5 (see bug below) | **152** | **13** | **18** | **216** | **26** | **244** |
Zero runs: Z = 4 only because of the GH wrapper inside the chain loop (paths ...10000); worth ≤ 1
state, left as is.

**BUG in the earlier design: x0 = 4 is a fixed point.** g'(x) for small x (tools/native/gprime.py,
fuel 3000, lower bounds): x=1..16 -> 1,1,4,4,9,9,16,19,25,25,36,41,76,76,2151,2151.
g'(4) = 4, so a chain started at 4 never grows; the tests passed only because they compare with
the same algorithm. From x0 = 5 the chain grows (5 -> 9 -> 25 -> ...; g'(2k+1) >= (k+1)^2 from the
codes 1 0^(2k) read low-first). All versions up to "a + S=16" (242) had x0 = 4 and are
mathematically invalid; the valid best is **TM14 = 244** (x0 = 5).
TM14 simulation: rounds 1..4 = BEEP, quiet, BEEP, BEEP = V.ref5. Table: scratchpad tm14w.txt.

Proof notes added by these steps:
- Using h as the desugar temp needs a generalised `compile_correct` (temp = a program register that
  is 0 at every add site), or renumbering so that the temp is not otherwise used.
- Growth lemma needed: h = g'∘g' satisfies h(x) > x for x >= 5 once t is large, and the chain
  reaches >= N after the first pass; for N > n0 the writer must add n extra ones into x's block
  (x0 = 5 + n), so the writer design needs a variant with n extra straight states.

## Double exponent: no growth lemma needed; TM15 = 242 states (2026-12-01)
- GHe2: codes of length <= 2^x, i.e. Mc := 2^(2^x) (the POW loop twice). Then with the
  embedding (L(k) ~ 9000 k^2): g''(x) >= BB(k) whenever 2^x >= L(k), so a single application
  dominates BB from x ~ 30 on. The chain needs ONE g'' per step (no g'∘g'), and no super-quadratic
  lower bound for g' has to be proved.
- Start value: with g'' a pass of 3 steps from x0 = 3 (+ n padding) already reaches a count
  >= BB(N): x1 = g''(3+n) >= g'(2^(3+n)) (quadratic family), x2 = g''(x1) >= BB(N), x3 >= x2.
  (x0 = 2 fails: 2 -> 4 -> 2151 < BB(245).) To be written carefully in the paper proof.
- **e3 (= V.ROUNDe3, x0 = 3, PASS with one GHe2 per iteration): DAG 152, 13 regs, gap 17,
  body 215, writer K = 14 -> 25; TOTAL 242.** GHe2 vs reference (x <= 3, t <= 9): 0 mismatches.
  Full-machine simulation is feasible only for the first rounds (2^(2^x) codes); reference flags
  rounds 1..3 = true, false, true.
- TM15 full simulation (C, tm15w.txt): round 1 = BEEP at step 720,249,200,528 (= reference).
  Rounds 2-3 not reached within 50 minutes (unary numbers ~2^(2^x) make each round very long).
  Abstract IP program: 3 rounds within 10M abstract steps; components tested against references.
