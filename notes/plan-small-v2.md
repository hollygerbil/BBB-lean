# Plan: push N0 from 400 toward 200 (branch `small-v2`)

Status date: 2026-12-01.
Talk to the user in Hebrew (see CLAUDE.md); code and comments in English.

## Where the 400 states go (published machine)
- writer 58 = 16 (a=4,b=10,e=2 in unary, K = a·b^e = 400) + 42 fixed (register blocks via a
  12-state loop, gap, path bit, marker). See BBB/IPWrite.lean.
- body 340 = DAG nodes 252 (INIT+ROUND+end, `tools/Nodes.lean`) + register chains 2 per register
  (25 regs incl. phantom 23) + framework ~29 + BRK/CONT/SEEK.
- topM: beep + back = 2.

Measured DAG cost per part of BP10.ROUND (marginal, part replaced by nop; `lake build nodes`,
`.lake/build/bin/nodes.exe`, function `mainMeasure`):
STEP 93 (PRE 21, DIG 26, DEC 17, MOVE 32 standalone), bodyTail 25, FT 22, CHAINI 14,
GHA 14, UPD 13, CLRS 9, GHB 5, INIT 18 (shares POW with GH).

Cost model: ~1 state per DAG node + 2 per register + fixed framework. Any architecture pays ~1
state per instruction, so 200 needs a *smaller program*, not just a new backend.
Program-on-tape interpreters are worse (writer pays ~1 state per program bit).

## Ideas, with status
1. **Beep on "a queried machine halts at exactly step t"** instead of comparing V_t with prev.
   Removes FT, register prev. Correctness sketch: after the chain stabilises (finite time), the
   queried sizes form a fixed finite set, so halting events at exactly t are finite -> finitely
   many beeps. At round t = G N (= BB(k_last)) the chain is already correct (all smaller chain
   values' BB ≤ G N), and k_last's champion (code < Mc = Bk^(2k), still enumerated) halts at
   exactly t -> a beep at round ≥ G N. Keep the Mc = B^(2k) bound (enumerating m < t breaks the
   "champion is enumerated by round G N" argument).
   Implementation: SIM runs t-1 steps, then LASTSTEP = if q≠0: STEP; if q=0: set f.
2. **Simple chain**: x := N; y := g(x); c := y; rep c (y := g(x); x := y). No ph/w/lc/c phase
   logic (removes bodyTail, CHAINI, CLOOP flags; registers ph, w, lc).
   Problem: `IPT.rassoc` flattens seq, so the two GH copies do NOT share DAG nodes. Fix found:
   wrap as `.ifz 8 GH SK` (y = 0 at both call sites) -> the GH subtree is shared.
3. Measured so far (tools/Nodes.lean, namespace P11): BP10 252 nodes / 24 regs;
   P11 (ideas 1+2) 240 / 20; P11s (with ifz-sharing) **231 / 20**. That is about 21 + 8 = 29 states
   saved -> ~371. Not enough on its own.
3b. **P12 (tools/Nodes.lean)** = P11s + STEP variant S2: q register holds 2·state (PRE: idx :=
   q + a - 1 without dbl), DEC as ONE mod-4 counting loop (e = write, idx = dir, q += 2 per carry).
   Tests pass: S2.STEP vs Gh.sstep on 3000 random states (0 mismatches); GH vs reference (max
   runtime ≤ max t 1, flag = some machine halts at exactly that step) for k = 1, 2, t ≤ 8.
   **P12: 220 DAG nodes, 20 registers** (BP10: 252, 24). Estimated total ≈ 220 + 2·20 + ~38
   framework + 58 writer + 2 ≈ 358 (not built as a TM, not proved).
   Tried and rejected: orientation-flag MOVE (40 nodes vs 32).
4. Next levers (not yet tried):
   - STEP (96 nodes) is the big one: cheaper TM encoding/decoding (avoid divmod digit loop,
     DEC halves, MOVE with two SWAPs), maybe different tape representation.
   - Use the ifz-wrapper trick for other repeated sub-programs (STEP inside LASTSTEP is
     already a repeat; check sharing).
   - Fewer registers (2 states each): reuse registers whose live ranges don't overlap.
   - Writer: tape format producible by one small loop (58 -> ~25).
   - BB(5) champion as number generator: rejected (saves ~8 states, heavy Lean proof).

## Workflow (same as 588 -> 400)
1. Prototype St programs in tools/Nodes.lean, count DAG nodes + registers.
2. Test semantics with an array interpreter (tools/IPSim.lean style; never #eval St.sem on
   function regs, it is exponential) against a Lean spec on small t / N.
3. Only when the number is good (target ≤ ~220 total), write Lean proofs: new Gh-like spec
   (halt-at-t flag, finite beeps, beep ≥ G N), BProg11 sem lemmas, IPSmall-like final file.
4. Commit locally on branch small-v2. Never push.

## Research (2026-12-01): what others do
- **Wade, codeberg.org/ajwade/turing_machine_explorer** (zf2.py, ZF machine ~392-410 states;
  framework 68 incl. 3 states/register, DAG 324): same architecture as ours (cons-DAG, IP as path).
  Key tricks we lack:
  1. **6-state brute-force bootstrap** that creates 18 empty registers (shares a framework
     state). Our writer is 58. -> make the writer ~6-10 states, build N inside INIT.
  2. `breakout_common_subsequences()`: factor repeated sub-sequences (longest first) into shared
     nodes, systematically (our rassoc kills sharing of repeated seq code; we only found the
     ifz-wrapper trick by hand).
  3. Memoised subroutines per (function, registers); tail continuation.
  4. Run-length limits on 0s in the IP to shrink dispatch; local search over program order.
- **aimir/tiny-zf** (308 = 65 framework + 243 tree): gains 392 -> 308 from many small
  measured steps: shared scratch registers, shared push/pop routines, order/layout beam search,
  tree reassociation, commuting increments. Fewer registers did not always help.
- **Morse, GregoryMorse/NP-complete**: counter-compiled 1371 vs hand-written native 278 (same
  task class: beeping machine that enumerates and simulates a guest TM). Native design: logical
  4-symbol machine (pairs of cells) with a guest-TM interpreter (program as cyclic bit string of
  entries `w d 1^k 0`), then compiled to 2 symbols and **SAT-based don't-care state merging**
  (285 -> 278). His own estimate: ~200 needs a cheaper guest + hand-golfing.

## Revised route to ~200
A. Cheap, keeps the verified pipeline: P12 (~358) + tiny bootstrap writer (-40 to -50) +
   systematic common-subsequence factoring + order/layout search -> estimate ~290-310.
B. State minimisation of the final table (don't-care / bisimulation merge), proved by a
   kernel-checked simulation relation -> a few % more.
C. For ~200: a native hand-written beeper (Morse style), not compiled from St. Large project:
   new tape-level design and Lean proofs from scratch.

## Future levers 242 -> 200 (2026-12-01, for after the 242 Lean proof; not measured)
Rough savings estimates; measure each in tools/Nodes.lean before touching the proof.
1. **Beep directly, no flag** (5-10): beep the moment a guest halts at exactly t, instead of
   flag + test at round end. Quasihalting needs only finitely many beeps and a late last one, not
   one beep per round. Removes the flag register, the test and their DAG nodes; round_late barely
   changes (after Ffin only round Ffin beeps).
2. **Beep state merged with an existing state** (1-2): topM adds beep + back. If the IP passes a
   framework state exactly at the event (e.g. the guest halt leaf), designate it as the beep state.
3. **Fewer registers** (2-4 each, 13 now): liveness-based time-sharing (automatic analysis in
   Nodes.lean); P = 2^|D| folded into D with an end bit; t doubling as fuel.
4. **Writer** (25 -> 15-20): smaller initial gap (17) through layout; smaller loop counter K;
   empty blocks for free from the blank tape; bootstrap (round 1 completes the setup).
5. **Chain** (5-15): one pass with a growing counter ("repeat x times x := G(x)") instead of two
   passes; or a larger x0 from the writer. Must keep Ffin ≥ BB^[BB N] N for N ≤ 399.
6. **Cheaper guest** (10-30, uncertain): Fractran / 2-3 counter machine / Collatz-like instead of
   cyclic tag (no half/mod/append loops). Costs a new embedding layer (layers 1-3 partly redone).
7. **Backend** (10-20): framework 29 + 52 chain states: shared chains for neighbouring
   registers, fused dec+test, seq nodes merged into the following leaf; or a native hand TM for the
   hot inner loop (guest step) with IP for the rest.
Suggested order: 1 and 3 first (cheap to measure, small proof change), then 5 and 4; 6 only if
more than ~15 states are still missing. 1-5 together ≈ 210-220; 200 probably needs 6 or 7 too.

## Measurement of the 242 round (2026-12-02, tools/V2Parts.lean, exe `v2parts`)
Machine 242 = writer 25 + body 215 (DAG 152 + chains 26 (13 regs) + framework 33 + W0..W3 4) + 2.
Marginal DAG cost (part -> nop): START 41 (HALT 13, WRAP 13, two halvings), APP 34 (SYM 19,
HALFA 1 marginal / 13 standalone), POW 16, runFlag 7, runClr 8, fuel addh 7, passHead addh 5,
runInit 3, roundTail 3; rest ~28 = glue (seq/rep/ifz wrappers, inc 0 x3, INIT, endT).
Standalone: RUN 113, GH 131, PASS 141. Prims: addh 6, dbl 6, half' 10, half 7, mv 2, clr 1.

## Queue without P: rejected on paper (2026-12-02)
Any queue needs the top position to append: a sentinel (D + P) gives the emptiness test but the
append still needs P; two stacks need a `while` for the reversal (rep cannot do it); a TM guest
with L/R needs phase/j/w/d registers (+4 regs) and both moves (~34 nodes). The P overhead (~25
nodes) stays for now.

## Semantic relaxation of HALT: sum instead of max (2026-12-02, tools/Nodes.lean namespace Y)
Measured with `evalRound` (layout search, full gap scan, exact BFS count):
| variant | change | DAG | regs | gap | body | writer | total |
|---|---|---|---|---|---|---|---|
| base | = V2.ROUND | 152 | 13 | 16 | 215 | 25 | 242 |
| S1 | HALT = `rep 12 (inc 0); clr 6; clr 10` (x := x + cnt) | 144 | 13 | 16 | 207 | 25 | **234** |
| S2 | S1 + flag `ifzD 12 …` and no `clr 12` | 143 | 13 | 16 | 206 | 25 | **233** |
| S3 | S2 + HALT = `rep 12 (inc 0)` only (guest not stopped, may re-halt) | 141 | 13 | 16 | 204 | 25 | **231** |
Tests: S1/S2 GH vs `Y.refGHs true` (sum of halting times over codes < 2^2^x, flag = exact hit),
x ≤ 3, t ≤ 9: 0 mismatches. S3 vs `refRun3`/`refGH3` (after the first halt D stays empty, P = 0,
every END token read from the rest of A, without wrap, is another halt event; x += time of the last
event; flag iff an event at exactly t), x ≤ 3, t ≤ 13: 0 mismatches.
Note: the new layout found by the search starts with 15 (gap 16 instead of 17).
Mathematics (for the proof): Γsum ≥ Γmax, so growth and dominance carry over; stabilisation
unchanged (finitely many codes per size). round_late changes: the last beep is no longer at
t = Ffin but at H = max halting (event) time over the codes of the last query size; H ≥ Γmax(x_last)
≥ Ffin_max ≥ BB^[BB N] N (Γmax monotone in x). S3: every code has finitely many events (A is
finite, no wrap after the halt), so there are still finitely many beeps.
Proof impact: V2Prog/V2Sem (HALT, RUN), V2Guest/V2Query (sum, events), V2Chain (round_late with H),
V2Mach constants, V2Round prefix, layout.

## Further prototype steps (2026-12-02, tools/Nodes.lean namespaces Z, DB; evalTree)
All on top of S2/S3 (sum). GH tests vs list references (x ≤ 3, t ≤ 9 or 13): 0 mismatches each.
| variant | change | DAG | regs | gap | body | writer | total |
|---|---|---|---|---|---|---|---|
| all1 | fuel counted up: `rep 1 (inc 15; inc 12; APP); mv 1 15` (no addh copy of t); flag unsaturated `ifzD 12 (inc 3)` | 138 | 13 | 16 | 201 | 25 | 228 |
| noCnt | no cnt register: HALT = `ifz 1 (inc 3); addh 0 15; clr 6; clr 10` (flag iff the loop counter t is 0 at the halt, x += microsteps so far) | 139 | 12 | 15 | 200 | 24 | 226 |
| noCnt3 | noCnt without stopping the guest (x += time of every event) | 137 | 12 | 15 | 198 | 24 | 224 |
| **DB1** | noCnt with a DIRECT BEEP: `inc 3` -> `beep` leaf (placeholder `inc 25`, `beepify`); no flag register, no endT, round loop = `cont 1` leaf; beep state = IPTM `BEEP` (1 state, in the body); no topM | 137 | 11 | 15 | 197 | 23 | **220** |
| DB3 | DB1 with the noCnt3 HALT | 135 | 11 | 15 | 195 | 23 | **218** |
Rejected: POW with shared wrapper (+1) or as a loop twice (+2).
Notes:
- The unsaturated flag is fine: f counts hits, endT beeps and decrements once per round, total beeps
  = total hits (finite), the last one in a round ≥ H. In DB1 there is no flag at all.
- `ifz 1` inside `rep 1` counts as a write of 1 for St.Ok; OkG allows it (the body restores 1).
- DB1 machine check (C, scratchpad simb.c, table ev_DB1.txt with the straight writer): test program
  "round t beeps t times" gives beep groups 1,2,3,4,5,6 (BEEP state works, nested in a loop);
  DB1 itself: beeps at steps 1.0e8, 6.3e8, 1.6e9 (first GH; slow because the file drifts right).
- Full rounds can no longer be simulated: with the sum, round 1 already has x = 128 after the first GH.
- Proof impact of DB: a new top level (the machine never exits; beeps inside the body via the BEEP
  state; IPTM sim lemma for the beep leaf; BBB from "finitely many BEEP visits, last ≥ H"). Rounds0
  and endT are not used any more.

## Local DAG savings on DB (2026-12-02, tools/Nodes.lean namespace E, `E.main2`)
Toggles (E.Cfg), GH tested vs the event reference (refRun3; first event only for stop): 0 mismatches.
- startHalf: START = `clr b; half P (rem -> b); mv; ifz P HALT (half D (rem -> b); mv; WRAP)` —
  empty test via "P becomes 0" (P = 1 leaves b = 1, harmless: P = 0 makes appends no-ops). -3.
- initDirect: RUN init = `inc b; inc P; ifz A (addh A Mc)` (the WRAP subtree is shared) instead of
  the dummy START. -1.
- noClrB: no `clr b` in the cleanup (init does `inc b`, every test of b is ifz, START clears b). -1.
  b is then garbage (≥ 1) between codes and rounds — the proof must allow any b there.
- passMv: PASS = `ifz c (rep x (inc c; inc 15); rep c GH) SK` (x copied into 15, where POW's
  `mv 15 0` expects it; later iterations find x in 0). Mock-GH test of ROUND: equal. -3.
- symFuse (D += P fused with P := 2P): 0 gain, not used.
- Round order: ROUND2 = PASS; PASS; clr x; TAIL with TAIL = `inc t; inc x ×3` = also the INIT
  (shared subtree, 0 extra nodes). Gap demand 17 -> 14 (inc t first; passes no longer behind 3 incs).
| variant | DAG | regs | gap | body | writer | total |
|---|---|---|---|---|---|---|
| E3c (DB3 + all) | 127 | 11 | 14 | 188 | 23 (K 12) | **211** |
| E1c (DB1 + all) | 129 | 11 | 14 | 190 | 23 | 213 |
Now K = regs + 1 is the binding constraint of the writer (gap 14 ≤ K + 3 = 15).
Body = DAG + 2·regs + 39 (framework 33 + BEEP + W0..W4, Z = 4).

## Half-state merging (2026-12-02): -5 -> 206 (E3c 211 - 5)
Measured (C, scratchpad use.c, 2e10 steps of ev_E3c with the straight writer; looping writer
simulated in Python): body states that only ever read 1: **SELc, C1, C3, CONT 1**; body states that
only read 0: **SELm, SELa, INCm, DNZm, BEEP**. Looping writer (V2Write δV with K = 12): all straight
states Wr i and D false 4 read only 0; **D false 5 reads only 1**.
A 0-only state and a 1-only state can be one TM state (0-row from the first, 1-row from the second).
Maximum matching: 4 (body 1-only × writer straight) + 1 (writer D false 5 × a body 0-only, not BEEP)
= 5 merges. Wade's TMBuilder does the same (boot uses the unused 1-row of `1.inc`).
Why each is single-symbol (to prove): SELc follows SELb's (false, R) step onto the next block's 1;
C1/C3 sit on block ones; CONT 1 is only reached from `cont 2` leaves, whose path ends in `1 1`, after
clearing the last 1 (main loop uses `cont 1` directly -> W 0). D false 5 is on the counter's
leftmost 1; the straight writer only meets blank cells.
Proof route: put the writer rows into the unused rows of IPTM.δ (e.g. δ SELc false := writer step).
IPTM lemmas only evaluate δ SELc on true etc., so they should build unchanged; the writer proof
uses the merged names. Plain bisimulation on the 227-state table: no equivalent states.

## x0 = 2, no INIT, Z = 3 (2026-12-02)
- **x0 = 2 is enough with the sum**: first-halt times of the 16 codes < 2^2^2: codes 1,3,5,7,9,11,13,15
  halt at 1, code 4 at 4, code 12 at 3 (others not within 2000 steps): Γsum(2) ≥ 4 + 3 = 7 ≥ 6
  (lower bound by exhibited halting codes, as V2Family). Then X1 = Γ(Γ(2)) ≥ Γ(6) ≥ BB(399) because
  Lb(399) = 4n(16n+1), n = 12801, ≈ 1.05e10 ≤ 2^(2^6). (Γmax(2) = 4 would NOT be enough.)
- E3f: TAIL = inc t; inc x; inc x: 210 (gap 15). E3g: INIT without t := 1 (round 0 quiet): 210.
- **E3i**: no INIT, main = cons ROUND (cont 1), ROUND = inc x; inc x; PASS; PASS; clr x; inc t
  (round 0 has t = 0: no fuel, quiet). Z = 3 (the 4-zero path came from the PASS wrapper at the
  start of LOOP). DAG 125, gap 16 (K 13), body 185, writer 24: **209**, with half-state merges ≈ 204.
- E3j (first pass set up directly by incs on c and 15, no ifz wrapper): DAG 124 but gap 21 (213).
- Single exponent POW reconsidered: Γ1sum(x) ≥ 2^(x-1) (half the codes halt at step 1), two Γ1 per
  BB for x ≥ 45, but X1 must then be ≥ 2·BB(399)+1 (needs two distinct champion codes) and x0 = 4:
  net ≈ -1 for a lot of proof work. Not pursued.
- layoutSearch2 (swaps + insertions, 4 starts): **E3i gap 14 -> 208** (layout [10, 6, 8, 1, 17, 9, 16,
  20, 15, 0, 5]); E3j gap 16 -> 208. With the 5 half-state merges: **≈ 203**.

## Register r removed: NR4 = 203, ≈ 198 with half-state merges (2026-12-02)
Reading a code bit by toggling b itself (no remainder register r = 17). `half u h b` computes
(u + b)/2 when b starts at 1, so b must be 0 before every read; the data bit b becomes a MODE:
```
H     = ifz h (half A h b; mv A h) SK            -- b := low bit of A (b = 0 on entry)
AP    = ifzD b SKIPM APPM                        -- mode test clears b
SKIPM = H; ifzD b (H; clr b) STs                 -- skip mode: f = 0 -> read c, discard; f = 1 -> START
APPM  = H; ifzD b (H; (ifz b (inc b) (addh D P)); dbl P) STs
                                                 -- append mode: f = 0 -> c: append, b := 1 again
START = half P h b; mv P h; ifz P HALT (half D h b; mv D h; WRAPc)   -- b = 0 at every call
```
Tests: GH vs refRun3 events (DB3) and first halts (DB1): 0 mismatches.
Measured (evalTree2): **NR4-3: DAG 123, 10 registers, gap 14, body 181, writer 22 (K 11), TOTAL 203**
(NR4-1 with the stopped guest: DAG 125, ≈ 205). Intermediate: NR2 208, NR3 207.
Half-state check on ev_NR4 (2e10 steps): the same framework states are single-symbol (SELm, SELa,
INCm, DNZm, BEEP 0-only; SELc, C1, C3, CONT 1 1-only), so the 5 merges apply: **≈ 198**.
TM simulation (simb): 8 beeps in round 1 (the 8 odd codes < 16 halt at microstep 1 = t), then POW
needs 2^256 in unary (expected stall).
Registers now: 0 x, 1 t, 5 Mc, 6 A, 8 D, 9 P, 10 b, 15 fuel count, 16 h, 20 c.
- POW variants with x in 0 (POWa/POWb): 129 vs 123, rejected. Z = 2 not reachable (every ifz/ifzD
  wrapper produces a 000 run). Single exponent (NR6: POW = 2^x, x0 = 4): DAG 121, gap 15, **202**
  (-1 vs NR4) but needs X1 ≥ 2·BB(399)+1 (two distinct champion codes): kept as an option.

## STATUS 2026-12-02 (prototype, nothing proved): best = NR4-3
| item | value |
|---|---|
| program | NR4.ROUND (tools/Nodes.lean): x0 = 2, sum of event times, direct beep, no r, counted fuel |
| DAG / registers / Z | 123 / 10 / 3 |
| body (BFS, incl. BEEP) | 181 |
| writer (looping, K = 11, gap 14) | 22 |
| total before merging | **203** |
| half-state merges (SELc, C1, C3, CONT 1 with writer straight; writer D false 5 with SELm) | -5 |
| **estimate** | **≈ 198** |
Proof work this needs (beyond the 242 proof): sum semantics + events (V2Sem/V2Guest/V2Query),
round_late with H instead of Ffin (V2Chain), x0 = 2 bound Γsum(2) ≥ 7 (V2Dom), new top level with
in-body BEEP and no exit (replaces Rounds0), mode-bit guest program sem lemmas (V2Sem), OkG for
`ifz 1` inside `rep 1` (counter restored), b garbage between codes, merged-state machine (δ rows),
writer K = 11.
- Lazy register creation (Wade's boot) checked against IPTM: `inc` with the hole at the end of the
  file fills the hole into the next block, selection passes cannot go left of the dummy block; so
  blocks cannot be created by the framework without changing IPTM. Writer stays the loop writer.
- Paper proof sketch of the ≈198 design: notes/paper-proof-v3.md.

## Lean proof of the 199 design started (2026-12-02/03)
Provable variant: NR4 with RUN init `inc b; inc P; mv A h; WRAP` (prototype NR8 "A": the move makes
h = 0 so `rep Mc RUN` restores Mc for every register state, as OkG requires). DAG 124, body 182,
writer 22: 204, with half-state merges **199**. (NR8 "C" = dummy START with garbage b: wrong.)
- IPTG: the OkG condition "ifzD else-branch does not write x" was unused in every proof; dropped
  (full `lake build` OK). Needed because AP/APPM clear b with ifzD and then rewrite it.
- **BBB/V3Prog.lean** (done): program, `presB` structural Pres checker (special case
  `mv a 16; WRAP` for register 5), `okG_ROUND : OkG 26 ROUND`.
- **BBB/V3Sem.lean** (done, standard axioms): sem_H/HALT/START/SKIPM/APPM/AP, numeric guest `GS`
  (A D P b s x e), `endMark`, `mu m n` (n = fuel counter), `Inv` (P = 0 or 2^k), **sem_micro**,
  `downV`, `sem_rep_eqV`, `runG`, **sem_RUN**, sem_pow, sem_POW, `ghStep`, `ghRes`, **sem_GH**,
  sem_GH_sum, `qStep`, `pass`, **sem_PASS**, `roundRes t e b = pass t (pass t (2, e, b))`,
  **sem_ROUND** (t := t + 1, beep counter 25 and mode 10 updated, everything else clean).
Next: guest-level meaning of `runG` (events, sum, first event = V2 halting time), query limits,
round_late with H, x0 = 2 dominance, then the machine (beep leaf, merged states, writer K = 11).
- **CORRECTION (2026-12-03): x0 = 2 is invalid.** A code < 2^2^x has bit length ≤ 2^x (not 2^2^x),
  so Γ(x) ≥ BB(399) needs 2^x ≥ Lb(399) ≈ 1.05e10, x ≥ 34. The first pass must produce
  X1 = Γ^[3](3) ≥ BB(399) (X1 is the iteration count of the second pass), exactly as in the 242
  proof; with x0 = 2 only Γ(Γ(2)) ≥ 4096. Fixed: x0 = 3 (or x0 = 2 with three passes, same size).
  Cost +1 (205), recovered by APPM `ifzD b SK (addh D P); inc b; dbl P` instead of
  `ifz b (inc b) (addh D P); dbl P` (NRA variant c, GH test 0 mismatches): **204, ≈ 199 with merges.**
  V3Prog / V3Sem updated to this version (x0 = 3, roundRes = pass (pass (3, e, b))), build OK.

## N0 = 204 PROVED (2026-12-03, branch small-v2)
**`BBB_gt_iterBB_204 : ∀ N ≥ 204, BB^[BB N] N < BBB N`** and `BBBlit_gt_iterBB_204`
(BBB/V3Final.lean), standard axioms only, no sorry. The 204-state machine = writer 22 (V3Write,
K = 11) + body 181 (V3Mach, card_S) + 1 beep state (IPTB.topB). Not yet: the 5 half-state merges
(-> 199), Spec.lean / Coq.main (still 242), independent checks for 204.
Files (none imported by BBB.lean):
- IPTG: dropped the unused OkG ifzD condition. IPTM: beep leaf = body exit `true` (`into`).
- V3Prog (program, presB, okG_ROUND), V3Sem (sem_micro ... sem_ROUND), V3Guest (events, runG_spec,
  ev_le_evB, tr_eq_gst, ht_le_evTot), V3Query (ghRes_eq, lastEv, lastT, Γ, Γ_ge_V2, lastT_ge_V2),
  V3Chain (iter_ideal, Hl, round_ideal, round_quiet, round_H_beeps, Ffin_le_H).
- IPTB: beepify, leaf_beep, sim_beep, Reach.restrict, topB (writer + body + one beep state that
  resumes at BRK 0), reach_top, runs_top, TreeOKB, topM3, rootC, top_step, step_r25, top_reach.
- V3Mach (DAG 124, Fmin 63, Z 3, card_S = 181, hno), V3Round (Rg, abs_round, reach_beepify,
  chk3 + Reach_chk3 (prefix must not pass path []), pre_map 92 steps by kernel, roundRes_zero,
  tm_round0, tm_round), V3Write (copy of V2Write with K = 11, 22 states), V3Final (ones_bound:
  ≤ n ones after n steps from blank; run_le; le_BBB_of_beep; writer_phase; ebs/cfgR/RS rounds;
  RS_ge: round t starts at time ≥ t+1 (t in unary on the tape); beeps_finite; late_beep).
Lessons: never let `rfl`/`exact` unify terms containing `roundRes` (whnf blowup): generalize them
or rewrite with equation lemmas (`rw [ebs]`); `theorem sem_AP` vs `sem_APPM`: careful with
string-index edits in scripts.

## N0 = 199 PROVED (2026-12-03, branch small-v2) — below 200
**`BBB_gt_iterBB_199 : ∀ N ≥ 199, BB^[BB N] N < BBB N`**, `BBBlit_gt_iterBB_199` (BBB/V3Merge.lean),
standard axioms only, no sorry, leanchecker BBB.V3Merge exit 0. Spec.lean / Coq.main still say 242
(change only with the user's OK).
How the 5 half-state merges are proved (no change to any existing simulation argument):
- `IPTM.Prog.trap` (default false): with `trap = true` the rows SELc/C1/C3 reading 0, SELm reading 1
  and CONT 1 reading 0 exit the body with `false`. `reach_cont`, `leaf_cont`, `restart` and `LeafOK`
  (cont) got the hypothesis `trap → the last k path bits are ones` (checked by `leafB` in V3Mach;
  trivially true for old machines). All old proofs rebuild.
- `topB`: exit `true` = beep, exit `false` = halt. V3Write: exit `true` = hand over, trap rows
  (Wr 0..3 reading 1, D false 5 reading 0) exit `false`.
- The 204-state proof (V3Final) is redone for the trapped machine `Mf` (unchanged arguments).
- V3Merge: `never_halts` (the rounds reach every round; halting is absorbing), so no trap row is
  ever used; merged machine `Mm` on `{q // q ∈ SVm} ⊕ (S ⊕ Unit)` (17 + 181 + 1 = 199) with state
  map `φ` (Wr 0..3, D false 5 ↦ SELc, C1, C3, CONT 1, SELm); `δm_φ`, `sim : Mm.cfgAt n =
  mapC (Mf.cfgAt n)`, `beep_iff`; `Ffin_lt_BBB199` via `le_BBB_of_beep`.
- (2026-12-03, user approved) Spec.lean MainStatement and Coq.main now ∀ N ≥ 199
  (Coq imports V3Merge, so `lake build` builds the V3 files). Checks: full `lake build` OK, axioms
  of Coq.main = standard 3, leanchecker BBB.Coq exit 0, nanoda 13,322 declarations OK with the
  statement printed as `LE.le 199 N` (CHECKS.md updated). Nothing pushed or published.

## N0 = 198 PROVED (2026-12-02, branch small-v2)
**`BBB_gt_iterBB_198`, `BBBlit_gt_iterBB_198`** (BBB/V3Merge.lean), standard axioms, leanchecker
BBB.V3Merge exit 0, full `lake build` OK. `BBB_gt_iterBB_199` kept (follows from 198).
Sixth half-state merge: the top beep state now only reads `1` and shares a state with `Wr 4`.
- HALT reordered: `addh x s; ifz t BEEP SK` (same semantics, same DAG 124); now every beep leaf
  path ends in `1 1` (checked by `leafB` in V3Mach: `q.reverse.take 2 = [true, true]`).
- IPTM.into: a beep leaf steps LEFT onto the second-to-last path bit (always `1`) and exits.
- IPTB.topB: the beep state on `1` writes `1`, steps right, resumes at `BRK 0`; on `0` halts
  (trap). sim_beep / runs_top / TreeOKB adapted.
- V3Write: `Wr 4` reading `1` is a trap row too. V3Merge: φ(Wr 4) = beep state; the merged state
  is visited at Mf's beeps and at Mf's single `Wr 4` time (writer phase, `body_stays`,
  `wr4_finite`), so the beep set stays finite and contains the late beep.
Spec.lean / Coq.main still say 199 (change only with the user's OK).

## N0 = 197 PROVED (2026-12-02, branch small-v2)
**`BBB_gt_iterBB_197`, `BBBlit_gt_iterBB_197`** (BBB/V3Merge.lean), standard axioms, leanchecker
BBB.V3Merge exit 0, full `lake build` OK. 198 and 199 theorems kept (derived from 197).
Change: `STs := START` (the `ifz h` guard was redundant: h = 0 at every use, `sem_STs` is now
`rfl`). DAG 124 -> 123, body 181 -> 180 (`card_S`), gap/layout/Fmin/prefix unchanged (all kernel
checks passed unchanged). V3Final now the 203-state unmerged machine (`BBB_gt_iterBB_203`).
Measured but rejected (tools/Nodes.lean): dropping the guard in H (DAG 126, worse); a separate
mode register G6 (DAG 127, total 209).
Spec.lean / Coq.main still 199.

## N0 = 195 PROVED (2026-12-02, branch small-v2)
**`BBB_gt_iterBB_195`, `BBBlit_gt_iterBB_195`** (BBB/V3Merge.lean), standard axioms, no sorry,
leanchecker BBB.V3Merge exit 0, full `lake build` OK. 197/198/199 theorems kept (derived).
Change: PASS without its `ifz c` guard (c = 0 at every PASS; `sem_PASS` already assumed it).
DAG 123 -> 121, body 180 -> 178 (`card_S`), same layout and F0 = 14 (writer K = 11 is bound by the
10 registers anyway; the search found gap 12 with another layout, not needed), Fmin 63 unchanged,
prefix still 92 steps / 25 nonzero dnz with a new end path p92.
Unmerged machine 201 (V3Final, `BBB_gt_iterBB_201`), merged 195.
Measured, no gain (DAG 123): reorderings of RUN's init and cleanup, ROUND's tail; SKIPM with
`ifzD b SK SK` instead of `clr b` (124).
Further search after 195 (2026-12-02, tools/Nodes.lean G9, G10), no gain:
- Guard-for-sharing (wrap every repeated subterm of size >= 3 in `ifz h _ SK`, the trick that makes
  the 4 copies of H share one subtree): 57 candidates, none below DAG 121.
- Z = 3 -> 2 (saves W 3): 52 leaves have a 000 run in their path, produced by the desugaring of
  ifz/rep wrappers everywhere; needs a compiler change, not a program change.
- Register removal (-3 each: 2 chain + 1 writer, gap 12 already fits K = 10): no register is free
  (c live across GH, h temp inside every microstep, b persistent mode, s fuel/exponent).
Z analysis (tools/Nodes.lean G11): only two minimal subterms create the 000 runs:
`rep 15 (dbl 5 16)` in POW (a loop whose body is a seq starting with a loop: path 1,0,0,0) and the
half body `ifzD 10 (inc 10) (inc 16)` (H, START). Every program-level fix (dbl starting with an inc,
another half) costs >= 2 nodes for a gain of 1 (W 3); a compiler change (loopT layout) means
redoing compile_correct. Not pursued. Register removal: no free register (see above). 195 stands.
