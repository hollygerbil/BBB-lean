# BBB(N) > BB^[BB(N)](N) for every N ≥ 45 — a Lean 4 formalization

By **Alon Yuval**. The original formalization was written with Claude (Anthropic).
The reduction from 74 to 45 was developed with Codex (OpenAI).

Short overview, credits and who did what: [SUMMARY.md](SUMMARY.md).

This repository proves, in Lean 4 with Mathlib, that the **Beeping Busy Beaver** function
dominates Busy Beaver iterated Busy-Beaver-many times, with an **explicit threshold**:

> For every N ≥ 45:  BBB(N) > BB(BB(⋯BB(N)⋯)), with BB applied BB(N) times.

The qualitative fact (BBB eventually dominates every function computable with a BB / halting
oracle) is known (Aaronson, *The Busy Beaver Frontier*, 2020). What is new here, as far as we
know, is a machine-checked proof and an explicit, small threshold.

## Status and trust

* Everything is checked by the Lean kernel. **No `sorry`, no `native_decide`, no custom
  axioms.** `#print axioms BBB.Coq.main` reports only `propext`, `Classical.choice`,
  `Quot.sound` (the standard Lean/Mathlib axioms).
* The trusted definitions are in [`BBB/Spec.lean`](BBB/Spec.lean)
  (≈ 100 lines, imports only Mathlib, definitions only). It defines Turing machines, BB and
  BBB by transliterating the definitions of the Coq/Rocq development
  [carrino/Coq-BBB4](https://github.com/carrino/Coq-BBB4) (in which BBB(2) = 6, BBB(3) = 55,
  BBB(4) = 32,779,478 were proved), and states `MainStatement` at 45.
  [`BBB.Coq.main : MainStatement`](BBB/Coq.lean) proves it.
  Run `lake env lean tools/sub100/Ax45.lean` to inspect the statement and axioms.
* The state counts of the constructed machines are checked by the kernel: the 45-state machine
  is a Lean machine on `Fin 45`, and the 400-state family's count is computed by
  `decide +kernel`, not by trusted evaluation.
* The 45-state machine: [`machine/bbb45.pdf`](machine/bbb45.pdf) (annotated transition table)
  and [`machine/bbb45.txt`](machine/bbb45.txt) (bbchallenge text format, beep state `AO`).
  The [design note](notes/proof-45.md) explains the changes and how to run the simulator.
  The earlier 46-, 47-, 48-, 49-, 50-, 52-, 53-, 54-, 55-, 56-, 57-, 58-, 60-, 61-, 62-, 63-, 64-, 65-, 67-, 68-, 71-, 74- and 84-state machines remain in `machine/`.

Conventions (same as the bbchallenge wiki and the Coq development): 2 symbols, one
bi-infinite tape, start in state 0 on a blank tape; the step that reads an undefined
transition counts as a step (BB(2) = 6); BBB uses a designated beep *state*, score = index of
the last configuration in that state + 1 (BBB(2) = 6, BBB(3) = 55). The beep-*transition*
variant (BBB(2) = 8) is a different function and is not covered.

### Building and checking

Tested with Lean `v4.36.0` (see `lean-toolchain`) and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (pinned in `lake-manifest.json`).

```
lake exe cache get      # Mathlib binaries
lake build              # builds and kernel-checks everything (~ a few minutes after cache)
```
Then, in any file, `import BBB` and `#print axioms BBB.Coq.main`.
The Lean toolchain also ships independent checkers (`leanchecker`, and `leanexport` +
`nanoda_bin`, an external kernel written in Rust); see *Independent checking* below.

## How the proof works

The final theorem (`BBB.Sub.BBB_gt_iterBB_45`, `BBB/SubTop.lean`) has two cases:

* **N > 400:** the earlier theorem `BBB_gt_iterBB_400` (sections 1–3 below): a family of
  machines that reads N from its writer.
* **45 ≤ N ≤ 400:** one fixed 45-state machine whose last beep comes after more than
  `BB^[BB N] N` steps for every N ≤ 400 (section 5). Unreachable padding states make it count
  for every N ≥ 45 (BBB is monotone).

### 1. The idea (see also [`proof.md`](proof.md))

Let `G(N) = BB^[BB N] N`. A machine with an oracle for BB computes `G(N)` easily: ask
`BB(N)`, then apply `BB` that many times. A beeping machine has no oracle, but it can
*approximate* one:

* `ĝ_t(k)` = the largest runtime ≤ t of a k-state machine that halts within t steps
  (found by simulating all k-state machines for t steps). Then `ĝ_t(k) ≤ t`, and
  `ĝ_t(k) = BB(k)` as soon as `t ≥ BB(k)`.
* In round t = 0, 1, 2, … the beeper B computes `V_t = ĝ_t` iterated `ĝ_t(N)` times on N,
  and **beeps iff `V_t ≠ V_{t-1}`**.
* Only finitely many values of ĝ are ever used, and each stabilises, so `V_t` is eventually
  constant (= G(N)): **finitely many beeps**.
* At the round `t₁` of the last change, `V_{t₁} = G(N)`, and since every value of ĝ_t is at
  most t, `G(N) = V_{t₁} ≤ t₁`. The beep of round t₁ happens at a time > t₁, so the last
  beep is later than G(N): **BBB(#states of B) > G(N)**.

The original, more general construction (simulate any oracle machine, branching on oracle
answers and pruning wrong branches) is also formalised (`Oracle.lean`, `Run.lean`,
`OTM.lean`): it proves domination for *every* BB-oracle machine, with a much larger
constant. The specialised beeper above is the "collapsed" form of that construction for
this one function.

B has `n + c` states for input n: n states write n ones; the c states are fixed. B first
sets `N := n + K` (K = 400 = 4·10² here), so B has N states as long as c ≤ K (smaller machines
are padded with unreachable states, which changes nothing). Hence the theorem for every
N ≥ K.

### 2. The layers (current chain)

```
Spec.lean   trusted definitions (Coq model) + MainStatement
   ▲ Coq.lean: our TMs/BB/BBB ≡ the Coq-model ones (step-by-step correspondence)
TM.lean     TMs, BB, BBB (our model)          Lit.lean: BBB_lit = BBB + 1 (score convention)
Bits.lean   any finite-beep "round bit" sequence ⇒ lower bound on BBB  (+ state padding)
Rounds.lean writer + round body + beep state; exact beep times
Gh.lean     the mathematics: ĝ_t, the chain V_t, `beeps` (finitely many, last ≥ G N)
SL2.lean    a small structured language `St` with a TOTAL semantics `sem`
SLMacro2    macros (mov, dbl, sub, half, divmod) with semantic lemmas
BProg5.lean the beeper's round written in `St`, proved: `sem ROUND = one round of V`
BL.lean     block layout on the tape: register = block 1^(v+1)0; insert/delete/test
            fragments with exact run lemmas (shift right with carry, shift left with
            look-ahead, walk home)
BLS.lean    verified compiler `St → Turing-machine fragment`
BodyB.lean  writer of the initial tape
Small6.lean assembly for the block backend (N₀ = 4312)
IPT.lean    program trees with an instruction pointer: abstract machine, verified compiler
            St → tree (`compile_correct'`), validity of paths
IPTC.lean   counted, localised runs: every executed leaf lies in the subtree, and the number of
            nonzero `dnz` steps is bounded below (`compile_correctC`)
IPTM.lean   the Turing machine of the instruction-pointer backend and its tape-level proofs
            (selection by a hole, inc, dnz, break/continue, walk to the root, DAG descent),
            `sim_reach`: abstract runs are realised by the machine; writer; restriction
IPSmall.lean the concrete machine: tree, DAG table (276 nodes), kernel checks, 366 states,
            rounds, N := n + 4·10², overhead 400 ≤ 400, G N < BBB N
```

How a program becomes a Turing machine:

* **Registers** are unary blocks `1^(v+1) 0` written one after another from cell 0,
  ordered by how often the program uses them. Reaching the block at position p costs p
  states (one per separator). After each operation the head walks back to cell 0 (3 states;
  the left end is recognised by two consecutive blanks).
* `inc` inserts a 1 and shifts the rest of the tape right (carry automaton, p + 6 states);
  `dec` deletes a 1 and shifts left with a one-cell look-ahead (p + 12); a non-destructive
  zero test costs p + 8; a fused test-and-decrement p + 15.
* `ifz x s t` is a single test; `rep x b` (run b, x times) is a loop on test-and-decrement;
  `add`, `mv`, `mv2` are desugared into such loops.
* Correctness is proved against `St.sem` (`compileS_correct`), and the round program is
  proved against the mathematical specification (`BP5.sem_ROUND`). The state count is a
  structural function (`sizeS`) evaluated by the kernel.

### 3. What the round program does

Registers hold N, t, the previous value, and scratch. One round:
1. `CHAIN`: x := N; then up to t+1 times: y := ĝ_t(x) (`GH`), first iteration c := y,
   later x := y, c := c − 1 (phases in `Gh.cstep`).
2. `GH` (ĝ_t(k)): B := 4(k+1); for every machine code m < B^(2k): simulate m for t steps
   (`SIM`/`STEP`: decode the transition digit of m, update the two binary half-tapes) and
   keep the max runtime of those that halted.
3. `FT`: move x into prev, setting the beep flag iff they differ; t := t + 1.

### 4. Guests and the chain (files `V2*`)

The first fixed machine of this kind (242 states, `V2Final`) simulates small cyclic-tag guests
instead of all k-state Turing machines. Its guest library stays in use: `V2Embed*`, `V2TM*`
show that guests simulate Turing machines (2-tag systems after Cook, then cyclic tag), so
`BB(y) ≤ Γ(y)` for y ≥ 64, where Γ(x) is the largest halting time of a code m < 2^(2^x)
(`V2Chain`, `V2Dom`). The 45-state machine reuses this chain for its guests.

### 5. The 45-state machine (files `Sub*`)

The machine is written directly as a transition table. See [the 45-state design](notes/proof-45.md)
for the new tape layout and proof. The [original paper proof](notes/paper-proof-sub100.md)
and [Lean file map](notes/proof-84.md) describe the earlier 84-state version.

* **One-bit cyclic tag commands.** Command `0` deletes the front bit of the queue. Command
  `1` acts only if the front is 1. It complements the tail and appends the parity of
  the old tail length. Two such scans restore the tail and add two equal bits.
  The compiler uses even groups of appends. The program repeats until the queue empties.
  [SubGuest](BBB/SubGuest.lean) proves that these programs can simulate
  cyclic tag systems and that their append counts dominate BB with a bounded encoding cost.
* **A growing program counter.** The machine stores P in binary, low bit first.
  Decrementing leaves the complement of the new value. The guest reads that
  word from the high end, starting just after the first zero. An all-ones
  word executes one delete. A guest that halts after r appends extends P by
  r + 1 high zeros. A timeout restores the budget and adds one high zero.
* **Two passes.** Regular rounds begin with two unary counter units and
  P = 61. When P reaches zero, a unary unit starts a new countdown one
  bit wider with all but its low bit set. The first unary underflow turns
  a program of width n into a counter of n − 2 units and starts P at 1.
  The second underflow resets the machine for the next round.
  [SubTstar](BBB/SubTstar.lean) proves that the last ideal countdown has
  width w at least the required iterate for N ≤ 400.
* **Late beep.** Let c be the ideal cost before that last countdown. Its
  initial programs delete immediately, so budgets from c + 2 through
  c + 2^(w−2) − 3 beep. After fuel runs out, some guests time out,
  but the final decrement always deletes the seed and beeps again if needed.
  [SubProgress](BBB/SubProgress.lean) accounts for a gain of at least
  eight fuel pairs per regular round.
  [SubTop](BBB/SubTop.lean) considers the first budget above c + w. If the
  preceding round beeped, the tape at its last beep was already wide enough
  to give the bound. If it was quiet, [SubWidth](BBB/SubWidth.lean) and
  [SubBudget](BBB/SubBudget.lean) show the new budget is in the beeping
  interval. Once the entire ideal search fits, every round is quiet.
* **The machine.** The [generator](tools/sub100/m_45.py) gives the complete
  [Lean table](BBB/SubMach.lean). The first 306 steps place a four-bit
  program on the blank tape. Its first two decrements use all free pairs.
  This shortened first round supplies a beep and the first regular round.

## Repository map

Current chain (used by the final theorem): `Spec, Coq, TM, GTM, Frag, Rounds, Bits, Lit,
IPT, IPTC, IPTM, IPTG, IPSmall` (N ≥ 400), `V2Guest, V2Embed*, V2TM*, V2Family,
V2Query, V2Chain, V2Dom` (guests and the chain), and for the 45-state
machine `SubGuest, SubWalk, SubRound, SubChain, SubTstar, SubMach, SubZip, SubLay, SubPh1–4, SubExh,
SubRun, SubWriter, SubFail, SubExit, SubPrep, SubProgress, SubCode, SubWidth, SubBudget, SubTop` with `BeepBound` (some earlier files supply small lemmas). The final
theorem uses the 45-state machine and the 400-state family.

Earlier stages, kept because they are correct and document the history (each proves its
own version of the theorem):

| file(s) | result |
|---|---|
| `Oracle`, `Run`, `OTM`, `Example` | domination for every BB-oracle machine; ∃ N₀ |
| `Cert*`, `CodeC`, `Final`, `Explicit`, `Count` | first explicit N₀ via compiled recursive-function codes |
| `SL`, `SLMacro`, `BProg`, `Small` | hand-written beeper, column layout: N₀ = 137,781 |
| `SL2`, `BProg2`, `Small2` | cheaper primitives: N₀ = 57,122 |
| `BL`, `BLC`, `BodyB`, `Small3` | block layout via counter programs: N₀ = 8,640 |
| `BLS`, `Small4` | direct compiler: N₀ = 5,120 |
| `BProg5`, `Small5` | tuned program: N₀ = 4,608 |
| `Small6` | writer pre-loads the init constants: N₀ = 4,312 |
| `IPT`, `IPTC`, `IPTM`, `IPSmall` | instruction-pointer backend: N₀ = 400 (first 539, then 507, 468, 432, 425, 405) |
| `V2*` | guests instead of Turing machines, one fixed machine for N ≤ 399: N₀ = 242 |
| `Sub*` | native machine, cyclic tag guests, space budget, beep by failure. **N₀ = 45** (first 84, then 82, 81, 79, 78, 77, 76, 74, 71, 70, 69, 68, 67, 65, 64, 63, 62, 61, 60, 58, 57, 56, 55, 54, 53, 52, 50, 49, 48, 47, 46) |

## History: how the number came down

| step | N₀ | what changed |
|---|---|---|
| general construction, `exists_code` | exists | any BB-oracle machine, constant not explicit |
| explicit codes | 275,895,487,240 | round function written as explicit `Nat.Partrec.Code` with correctness certificates, compiled to counter machines, registers as tape columns |
| deduplication | 139,247,512 | each intermediate value computed once (`letC`, cheaper branching) |
| answer bound | 112,607,096 | an oracle answer a is only available at round t ≥ a, so the example machine need not count down |
| specialised beeper | 137,781 | hand-written program for G directly (no general oracle machine), structured language with total semantics |
| cheaper primitives | 57,122 | destructive moves/tests, one shared temporary, shared branch flags (28 registers) |
| block layout | 8,640 | registers as contiguous unary blocks: an operation costs its position, not the number of registers |
| direct compiler | 5,120 | `ifz` = one test instead of ~14 counter instructions; fused test-and-decrement |
| tuning | 4,608 | empty skip, max and flag computations as single loops, re-sorted layout |
| pre-loaded constants | 4,312 | the writer writes a, b, e of K = a·bᵉ directly (1 state per unit instead of ~15) |
| instruction-pointer backend | 539 | the program counter lives on the tape: one state per node of the shared program DAG, a shared 41-state framework, register selection by a hole (after A. J. Wade's ZF machines) |
| per-leaf gap | 507 | the initial gap only has to cover path depth + chain index of each leaf; registers used deep in the tree are placed last |
| dynamic gap | **468** | the writer's gap only covers INIT (17 cells, INIT's registers last); INIT's `N := N + Mc` loop moves the register file by more than 900 cells before the rest of the program runs (counted runs, `IPTC.lean`) |
| looping writer + checked INIT prefix | **432** | the empty register blocks are written by a 12-state loop with a unary counter right of the file (consumed to zeros, `IPWrite.lean`); a checked 13-step prefix of INIT (`IPGap.lean`) lets the initial gap shrink from 16 to 8 cells |
| smaller STEP (`BProg8.lean`) | **425** | one tape move plus a conditional swap of L and R instead of mirrored LEFT/RIGHT, `divmod` with `nop`, no redundant `clr`, shorter `PRE`: 11 fewer DAG nodes (355 machine states) |
| `PRE` consumes `q`, `a` (`BProg9.lean`) | **405** | `mv` instead of `add` in `PRE`, so `DEC`/`LEFT` need no `clr`: 9 fewer DAG nodes (346 machine states), K = 5·3⁴ |
| no `tmp` register, shorter `FT` (`BProg10.lean`) | 400 | the temporary is `dq` (always zero where `tmp` was used), so one register less (2 chain states); flag via `mv tc prev; ifzD tc`: 4 fewer DAG nodes (340 machine states), K = 4·10² |
| guests, fixed machine (`V2*`) | 242 | N ≥ 400 is already proved, so one machine only has to beat G(399); it simulates small cyclic-tag guests (codes < 2^2^x) instead of all k-state TMs, with a chain Γ starting at 3 |
| native machine (`Sub*`) | 84 | a Turing machine written directly instead of an interpreter + program; bitwise cyclic tag guests; rounds with a space budget instead of a time budget; beep when a placement runs out of space; conservation chain for growth; 100 raw states merged to 84 |
| local search on the merged machine | 82, 81, 79, 78 | mutations of the merged table tested against the round semantics: a bounce at Z, walks that need no pair alignment, a cell-level walk back, neutral drift, duplicated states |
| search on the raw machine | 77, 76 | mutate the unmerged design and merge exactly inside the loop (idea: Alon Yuval); a detour for the failure walk |
| search GUI | **74** | the same raw-level search, run for hours from a GUI; two designs (75, then 74) combined into the raw machine `m23` (91 states), exact merge 74 |
| new layout and writer | **71** | reuse the first committed separator as a boundary, start on a blank flag, and run every second budget ([details](notes/proof-71.md)) |
| shared cleanup | **70** | reuse the program scan during counter borrow and rollback during cleanup |
| one-bit guest | **69** | compute the appended bit from the parity of the unread program |
| shared writer | **68** | write the initial counter using the rollback routine ([details](notes/proof-68.md)) |
| unary counter | **67** | consume a counter pair at each merge and start with a one-bit program counter ([details](notes/proof-67.md)) |
| parity of deletions | **65** | read the spent queue to select the next appended bit |
| shared decrement routine | **64** | enter the first program cell via the underflow path ([details](notes/proof-64.md)) |
| reuse the old delimiter | **63** | fill cleared cells up to the old delimiter and take all records as the new program ([details](notes/proof-63.md)) |
| shared failure walk | **62** | use zero for deletion and reuse the guest routines after a beep ([details](notes/proof-62.md)) |
| initialize through rollback | **61** | reuse the guest and cleanup transitions to write five counter pairs ([details](notes/proof-61.md)) |
| common rollback | **60** | use one return walk after a guest overflow, a beep or a quiet round ([details](notes/proof-60.md)) |
| complement the queue | **58** | compute parity while crossing live data and undo the flips in pairs ([details](notes/proof-58.md)) |
| early seed flag | **57** | set the seed flag on the way out and reuse the failure sweep on short tapes ([details](notes/proof-57.md)) |
| reverse traversal | **56** | execute the full decremented word from the high end and remove boundaries between older records ([details](notes/proof-56.md)) |
| one-pair placement | **55** | omit the second fuel check and bound the extra tape created on rollback ([details](notes/proof-55.md)) |
| alternating queue encoding | **54** | always append a physical one and invert the remaining queue on deletion ([details](notes/proof-54.md)) |
| command dispatch | **53** | a zero value immediately selects deletion because the boundary is 11 ([details](notes/proof-53.md)) |
| temporary counter zero | **52** | share the return over the left delimiter with placement and create eight unary counter pairs on the first underflow ([details](notes/proof-52.md)) |
| shared program and queue track | **50** | append each guest record directly to the complemented countdown ([details](notes/proof-50.md)) |
| two reserved pairs | **49** | reuse the conversion sweep to write the initial layout ([details](notes/proof-49.md)) |
| continue after a beep | **48** | reuse the last spent pair to supply a zero seed and finish the round ([details](notes/proof-48.md)) |
| remove the permanent zero | **47** | execute a synthetic delete and recover the restart cost from three nonhalting programs ([details](notes/proof-47.md)) |
| Move the start left on each restart | **46** | Recover either high bit and reuse the full old tape ([details](notes/proof-46.md)) |
| Share the return sweep | **45** | Use the last spent pair as the separator and count in two passes ([details](notes/proof-45.md)) |

The threshold is an upper bound. The least possible threshold remains open.

## Independent checking

Besides `lake build`, the toolchain ships `leanchecker` (re-checks the environment in the
kernel from the `.olean` files) and `leanexport` + `nanoda_bin` (an independent kernel in
Rust). See `CHECKS.md` for the commands and results.

## Maintenance notes

* See [CHECKS.md](CHECKS.md) for the independent checks at N₀ = 45.
* The trusted statement was moved into `BBB/Spec.lean` (imports only Mathlib, definitions
  only) so that a reviewer reads one short file; `BBB.Coq.main : MainStatement` proves it.
* The proof was re-checked by two independent checkers (`leanchecker`, and the external
  kernel `nanoda`): see `CHECKS.md`.
* About 530 of 579 linter warnings were removed (old lemma names, unused `simp` arguments,
  unused variables, no-op tactics), with a full build after each step: see `CHECKS.md`.

## Other documents

`proof.md` (the mathematical argument, general version), `AUDIT.md` (definition audit, in
Hebrew), `VIDEO_BRIEF.md` (material for an explainer video, in Hebrew), `CLAUDE.md`
(working notes).

## License

MIT, see `LICENSE`.
