# small-v2: dead ends, rejected ideas and lessons (index)

Written by Claude under Alon Yuval's direction, 2026-12-01. Details are in the files named in
brackets: [plan] = plan-small-v2.md, [native] = native-design.md, [proof] = proof-plan-v2.md,
[paper] = paper-proof-v2.md, [fw4] = framework-v4.md, [nb4] = native-backend-v4.md (rows from
2026-12-02, the session 199 -> 195). Code: tools/Nodes.lean (namespaces G1-G11, Prof), tools/native/.

## Ideas tried and rejected
| idea | outcome | why | where |
|---|---|---|---|
| BB(5) champion as the start-number generator | rejected | final tape is `1 0 1 (001)^4095`, head at the far left; saves ~8 states but needs a 47M-step Lean verification and a converter | [plan] |
| STEP with an orientation flag instead of two SWAPs | rejected | 40 nodes vs 32 | [plan] |
| Hand-written native TM with a direct TM guest | rejected on paper | guest step alone 90-130 states (walks, jump counting, wrap, carries, pair encoding ×2.2); total 250-330 | [native] |
| Native composite instructions (half/add/dbl) in the IP framework | rejected on paper | each op needs a chain per register (+R states) or a fixed operand register (mv in/out); net 0-20 | [native] |
| Fractran-style guest | rejected on paper | core ~70-80 vs ~90, but TM -> Fractran codes are exponential in k, breaking the cheap dominance argument | [native] |
| INIT that pumps the gap (nonzero dnz loops) | rejected | gap 30 -> 19 but costs 9-11 nodes; net ~0 | [native] |
| c := 2x with one GH per iteration (instead of GH twice) | rejected | 251 vs 248 | [native] |
| Reordering commuting statements (2,900 variants) | no gain | 171 stayed 171 | [native] |
| Program-on-tape interpreter | rejected on reasoning | the writer pays ~1 state per program bit | [plan] |
| Reducing the zero-run bound Z (4 -> 3) | not done | only the GH wrapper causes runs of 4; worth <= 1 state | [native] |
| Merging b and ph into one register | not done | dispatch costs about what the register saves | reasoning only |
| Straight writer | replaced | wastes ~1 state per cell (58 states only ever read 0: measured on the 400 machine) | [native] |
| Framework v4 option A: one chain for inc and dnz | fails in simple form | only the leaf knows the op and must jump to a k-indexed chain state; no tape cell to store the op | [fw4] |
| Framework v4 option B: one return path (dnz-zero = flip a path bit) | fails | the bit is left of the counter, flipping needs a walk (2 states), BRK 1 must stay for ifz leaves | [fw4] |
| Framework v4 option C: bootstrap writer (registers created on first use) | needs a new selection scheme | selection counts from the right end, appended blocks shift every index | [fw4] |
| G1: one bit read per microstep, 4-valued guest state | measured, worse | RUN 104 vs 90, ROUND 137 vs 123: ifzD dispatch costs more than the shared reads save | [fw4] |
| G2: counter-machine guest read bit by bit from A | measured, worse | RUN 104: H 13 + WRAP 9 + 5-way mode dispatch | [fw4] |
| G3: fixed universal register program (Korec-style U22, pc dispatch) | measured, much worse | MICRO alone 177 nodes; pc-free version = an interpreter with div/mod = the current guest | [fw4] |
| Native TM backend v4 (pair encoding, guest on tape) | rejected after building the guest | guest microstep built and tested (55 -> 49 states, 0 mismatches), but full paper count 170-195: every cross-region transfer needs its own walks | [nb4] |
| Native half/dbl ops in the IP framework | measured, no gain | DAG 124 -> 101 (-23) but the routines + chains cost >= 31 | [nb4] |
| Beep state merged via a new DAG node above the beep leaf | measured, no gain | +1 node, -1 beep state | [plan] |
| Separate mode register (G6) | measured, worse | DAG 127, total 209 | [plan] |
| Removing the `ifz h` guard in H | measured, worse | DAG 126: the guard is what lets the 4 copies of H share one subtree | [plan] |
| Guard-for-sharing on every repeated subterm (57 candidates) | no gain | none below DAG 121 | [plan] |
| Z = 3 -> 2 | not worth it | two culprits (`rep 15 (dbl 5 16)` in POW, the half body); program fixes cost >= 2 nodes for 1 state, a compiler fix means redoing compile_correct | [plan] |
| Removing a register (-3 each) | no candidate | c live across GH, h temp in every microstep, b = read bit + mode, s = fuel + exponent | [plan] |
| Reordering RUN init/cleanup, ROUND tail; `ifzD b SK SK` for `clr b` | no gain | DAG 123 / 124 | [plan] |

## Bugs found (and fixed)
- **x0 = 4 is a fixed point of g'** (g'(4) = 4): every version below 248 with x0 = 4 was
  mathematically invalid; tests passed only because they compare with the same algorithm.
  Lesson: test the mathematics (growth), not only program-vs-reference. [native], [proof]
- `ifzD x s t` CLEARS x when nonzero (does not decrement); used once as a decrement in the min
  loop (CT2) -> wrong maxima. [proof §4]
- Digit index off by one in the first STEP variant (DIG needs idx = 2q + a - 1). [plan]
- Chain step cleared x before GH read it (R3). Found by the end-to-end test.
- Writer chain detection in the splice script off by one (wrong writer state count). Found by
  KeyError; fixed by passing the count from the export.
- Python/Lean parenthesis slips in hand-written St terms: build them with a script.
- Round t = 0 is degenerate (flag with empty fuel); rounds start at t = 1 (INIT = inc t).

## Lessons
- The cost model: ~1 state per DAG node + 2 per register + ~38 framework + writer + 2. Arithmetic
  macros dominate (add 6, dbl 6, half 10 nodes); sharing needs the `.ifz r X SK` wrapper because
  `IPT.rassoc` flattens `seq`.
- Gap demand comes from the first steps (early registers with large chain index); layout search
  fixes most of it.
- Using codes of length <= 2^x (double exponent) costs 1 state but removes the need to prove any
  growth lemma for g'.
- Full-machine simulation gets slow fast (unary numbers); rely on component tests plus the first
  rounds.

## Superseded measurements (for the record)
291 (TM7) -> 282 (TM10) -> 257 (TM11) -> 248 (TM12) -> [247, 242 with x0 = 4: invalid] ->
244 (TM14, x0 = 5) -> 242 (TM15, double exponent, x0 = 3; simulated round 1).

## Found while starting the Lean proof (2026-12-01)
- `St.Ok` (required by the verified compiler `IPT.compile_correct`) forbids (a) a `rep x` body that
  writes x — and `W` counts the SOURCE of `add` and the tested register of `ifz` as written — and
  (b) an `ifzD x` else-branch that writes x. The 242 design violated three of these:
  1. HALT tested the fuel counter (`ifz 15`) inside `rep 15`. **Fixed at no cost:** the flag is
     tested after the fuel loop: the halted guest spins and re-counts cnt, so "halted at the last
     microstep" <=> cnt = 0 at the end.
  2. START halved P with remainder in r (17) inside the else-branch of `ifzD 17`. **Fixed at no
     cost:** halve P first with remainder into b (P is a power of 2, remainder 0), then D.
  3. The wrap `A := code` reads the code from the loop counter Mc inside `rep 5` (`addh 6 5`
     writes 5 temporarily). Options: (Xb) a separate code register: Ok-compliant, 248 states;
     (Xa) keep 242 and generalise the compiler proof: in `spec_loop` the only use of `¬ b.W x` is
     to show the body leaves x unchanged, so a semantic condition (∀ r, sem b r x = r x) would do.
- Writing `add` as explicit loops through h (`addh`) avoids the desugar temp entirely (compile
  with an unused S = 26); same tree as compiling `add` with S = 16.
- Xa = tools/Nodes.lean `X.ROUNDof X.GHa` (242), Xb = `X.ROUNDof X.GHb` (248); both GH variants
  match the reference (x <= 3, t <= 9).
- Generalising the compiler for case 3: `IPT.CS`/`SpecF` are stated for ALL register states, so
  the semantic loop condition must hold for every r. The copy `addh 6 5` restores 5 only if h = 0
  at its start, so the simple generalisation needs an explicit `clr 16` before it: variant Xc,
  **244 states** (DAG 154). Keeping 242 needs a Hoare-style compiler theorem with preconditions
  (h = 0 at the loop body entry) propagated through seq/rep/ifz — a much larger refactor of IPT.
  Summary: Xa 242 (Hoare-style compiler), Xc 244 (semantic loop condition + clr), Xb 248 (no
  compiler change).

## Lessons from the 199 -> 195 session (2026-12-02)
- Measure before estimating: two paper estimates (native half/dbl "~175", counter guest "~40 nodes")
  were far off; the exact DAG count (tools/Nodes.lean, `G5.dag`, `evalTree2`) takes minutes.
- Redundant guards are worth checking one by one: some cost nodes (PASS, STs), one saves nodes by
  enabling sharing (H). Only the count decides.
- A state whose read symbol is predictable can often be made single-symbol by changing which
  neighbouring cell it reads (the beep state now reads a path bit that is always 1), then merged.
- Writer trap rows + `never_halts` make every half-state merge cheap to prove; a merged state that
  is also visited during the writer phase is fine (finitely many extra visits, all early).

- 2026-12-09: survey of existing machines + TODO in notes/search-existing-machines.md.
- 2026-12-12: phase-1 research (tools, synthesis, Neary) + refined plan in notes/plan-synthesis.md.

## sub100 session (2026-12-06/07, branch sub100): rejected ideas, bugs, lessons
Details in notes/sub100.md. Result: native BCT beeper v6, 105 raw / 97 merged states (prototype).
| idea | outcome | why |
|---|---|---|
| IP framework for < 100 | rejected | fixed overhead ~76 (framework 38, chains 2/register, writer, beep) + guest 75-90 nodes |
| v1/v2 native BCT (time budget, LB2, K/C odometer, END/END2) | rejected | measured m1 partial 77 states; total ~115-120 |
| mirrored layout (runs grow left, one-phase front walk) | rejected | P uses all 4 pair types, LB/wrap one pair type short; saving would be only ~8-10 |
| small 2-symbol UTMs as guest (U15,2, Rogozhin 24,2) | rejected | garbage codes loop in bounded space or leave the sandbox, so "infinite run => unbounded space" fails |
| rotating P instead of a cursor | rejected | ~28 extra states |
| semi-weak cyclic-tag stream | rejected | needs >= 5 cell types |
| flipped read polarity (read = f 1) | rejected | the cycle-end check at S fails (one pair type short) |
| single-mark cursor | rejected | LB1 vs cursor not distinguishable by pairs (same 4-type problem) |
| blank END with gap 00 | rejected | 00 occurs inside the used region (RS, Z, 0-bits) |
| fixed universal tag/CT system as guest | rejected | productions too large |
| quiet end = halt/loop instead of reset (saves the 6-state walk to END) | rejected | a non-ideal round g < T* can finish quietly (a big halting run is rolled back, the chain shrinks), so the machine would stop with an early last beep |
| C0 = 2 bits (4 pass-1 queries) | rejected | x_4 ~ 2^434 < log2 BB(194): pass 2 would be too short; needs 5 queries |
| LSB-right P (dec ends at LB1, odometer into C) | rejected on paper | Z must be skipped, the merge still needs a walk to clear old S: 11-12 states vs 9 |
| K-case reusing Bk1/Bk2 or the rename walk | rejected | the walks are identical up to new S but the exit differs, and the flag is far away at W |
| merge a0/a1 walks (gain 8) | rejected | closure fails only at Ea0/Ea1 (the appended bit x); x must be carried from the cursor to the data end |
| merge the 4 F-walk phases (gain 6) | rejected | only the exit differs, but the phase count is how W is found (4 f-blocks at failure) |
| writer C0/LB1 chain = rename loop RnW (gain 10) | rejected | the loop needs a terminator at a fixed offset from W; the F-walk cannot leave one without counting |
| C bits f=0, W.f=1 (rename = move LB1 only) | rejected on paper | rename +2 (back-walk to merged[-1]), quiet-end overshoot needs a terminator left of W (+2-3); no gain |
| Bk walk = delete walk F1d/F2d (gain 4) | rejected | exits differ only in the f write at S vs data front (keep S.f vs delete) |
| Bk walk = K walk / rename walk | rejected | exit at new S differs; quiet/merge/rename is decided at W, far away |
| stop bit as Z (no Z pair; cycle starts at the stop bit, data [1, 1]) | rejected on paper | the wrap must also mark the stop bit's f, which the rightward scan has already passed; with pair orientation (v, f) the dec reads S.v first; net about -1 at best |
Bugs: ref5/ref6 first charged 1 pair for the placement after a rollback (correct: 0 net, D refunded
and placed again). ref3 docstring said the merged old Z is 0 (it is 1: dec sets Z.v at underflow).
Lessons (v9-v11, 88 -> 84): (a) the start-up rounds are free design space: start mid-writer so
the writer's v-states never see blank cells; make a state write the value a cell will have anyway
(Xs); (b) merge ORDER matters (random orders found 86 from 87); (c) mergeclosure.py / nearclos.py
list merge chains and the single blocking mismatch of each; (d) quiet-end fuel + 1 can come from
shifting the layout left (W.f := 1, the F-walk overshoots) instead of walking to END.
Lessons: (1) count only-0/only-1 states per design and push states toward single-symbol use (v6 made Q1v,
K1v, RnB2 single-symbol by construction). (2) Encoding choice (C bits f=1, W.f blank) removed 3
states at once (writer W.f, cheaper rename, no LB1 clearing). (3) A harness with a tape decoder
(abstraction function) at query starts caught the reference-model bug immediately.
| drop the rename / second pass (one pass with a larger writer C) | rejected (2026-12-13) | the statement iterates BB about BB(N) times, so the number of query ends must be ~BB(N) and come from the computation (rename sizes C from the merged program); no writer constant suffices |
| I4 blank fuel (fuel 00, END marker) | rejected (2026-12-13) | appends already take fuel from the left and fuel+1 is a layout shift (END fixed); only the F-walk write becomes uniform, its v/f states stay for the phase count: net ~0 |
| B1' counter C inside P's region (drop LB1) | rejected (2026-12-13) | C bits (1c) and unread P bits (1p) share f = 1 and are told apart only by LB1; no free pair type; interleaving costs +1 per P walk |
| CA guest (rule 110 swept, row grows into fuel) | rejected (2026-12-13) | universality needs periodic ether + periodic program side (Cook); generating them at the edges costs more than the BCT microstep; 7-state r=1 universal CA needs ~64 sweep states |
| R1 step-trail / zigzag UTM guest | rejected (2026-12-13) | local trail = copying = queue guest (BCT); zigzag U(15,2) ~44 states vs the 44 it replaces |
| fixed target F(73) changes the round (2026-12-14) | no | pass 1 still needs 5 query ends (C0 3 bits), pass 2 ~2 BB(73) ends from the computation; details notes/redesign-2026-12-14.md |
| unary C (pass 2 count |C| suffices) (2026-12-14) | rejected, ~0..+1 | borrow logic -1, rename writes v, writer +2 C pairs |
| single-phase cursor -> front walk: RTL reading / inverted f / swapped marks (2026-12-14) | rejected, ~0 each | program bits use all 4 pair types; the terminator / S / Z detection needs uniform committed + beacons by order or a peek, which costs what the walk saves |
| fuel jumps, rounds in fresh tape, program following the data, two tracks, self-reading tag (2026-12-14) | rejected | C3 needs +1 fuel steps; unary copy; shift loop; 4 bits per cell; not universal (notes/redesign-2026-12-14.md) |
| different cell encoding for the 74's algorithm (pairs re-assigned, triples) (2026-12-14) | rejected by the encoding cost tool (notes/encoding-tool.md) | width 2 search from random start returns the 74's encoding up to symmetry (+ LB or S = 10: -2 in the model, likely eaten by the real machine's alignment-free walks); width 3 best 116 vs 103-105 (conversions cost more than single-phase walks save) |
| no Z (program = P[j+1:]) with the tool (2026-12-14) | ~0 | pairs: CUR impossible (trailing 1 then S = 11); S = 10: 104 vs 105 |
| algorithm variants scored by the encoding tool (2026-12-14): unary C, RTL reading, no Z | rejected, all within +-2 of the 74 in the model | RTL impossible in pairs (LB vs unread 1-bit), 115 in triples; unary C 102 vs 103; details notes/encoding-tool.md |
| two-case guest (no x carry) (2026-12-14) | lever only, no design | model 94 vs 105 (-11) is the largest item found, but every way to read x late still carries x to the data end |
| removing the x carry (2026-12-14 afternoon) | rejected | exact merge upper bounds: no append-0 at all 67 (not universal), 1-bit commands pop+push0 / peek+push1 70 (universality unknown, natural encoding fails; new Lean guest chain = days); late reads of x, alignment carrier, program beyond the fuel: no gain. notes/redesign-2026-12-14.md section 5 |
| 1-bit guest G1 (cyclic tag with productions 1^m 0) for a ~70 machine (2026-12-14) | parked: universality unknown | merge bound 70; brute force: much longer halting runs than BCT (n=16: 495k vs 55 appends); but every popped 1 appends exactly one 0, so Cook/BCT encodings are impossible, and drift forces periodic programs. Round 2 (7 construction routes: Cook, 2-tag null forms, one-hot delays, period-aligned widths, reader identity, tape rotation with clock phase, preamble) all blocked by block counting + sliding clock; G1 is a Kolakoski-type self-generating sequence. notes/g1-guest.md |
| monotone dovetail of all runs, beep on every guest halt, no rounds/rollback (2026-12-20) | rejected, ~0 or worse | the ideal run is monotone, so beeps would be finite, but a live dovetail keeps many guest queues on one tape; restart-dovetailing with a budget IS the round design. A one-pass design that ends is <= BB(m+1). notes/plan-sub60.md |
| guest-controlled termination (C, flag, rename as guest code; design-v12 10(c)) (2026-12-20) | impossible | "x_{i+1} = contributions of all halting programs < x_i" grows forever (some program ignores any counter and contributes > x_i), so only a host counter started from an earlier pass can stop it |
| nested oracle CALL in the guest instead of pass 2 (2026-12-20) | rejected, ~0 or worse | semantics fine (C2/C3 carry over), but inner dead cells inside the outer data collide with fuel = dead = 01, and resuming the outer microstep costs: +10..15 vs -8..10 |
| queue drifting toward the program ([P][fuel][data][dead][committed]) (2026-12-20) | rejected | the x carry joins the walk back, but committed lies beyond the fuel, so the query-end merge needs the fuel moved (transport loop) |
