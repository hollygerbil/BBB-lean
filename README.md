# BBB(N) > BB^[BB(N)](N) for every N ≥ 400 — a Lean 4 formalization

By **Alon Yuval** (formalization written with Claude, Anthropic).

Short overview, credits and who did what: [SUMMARY.md](SUMMARY.md).

This repository proves, in Lean 4 with Mathlib, that the **Beeping Busy Beaver** function
dominates Busy Beaver iterated Busy-Beaver-many times, with an **explicit threshold**:

> For every N ≥ 400:  BBB(N) > BB(BB(⋯BB(N)⋯)), with BB applied BB(N) times.

The qualitative fact (BBB eventually dominates every function computable with a BB / halting
oracle) is known (Aaronson, *The Busy Beaver Frontier*, 2020). What is new here, as far as we
know, is a machine-checked proof and an explicit, small threshold.

## Status and trust

* Everything is checked by the Lean kernel. **No `sorry`, no `native_decide`, no custom
  axioms.** `#print axioms BBB.Coq.main` reports only `propext`, `Classical.choice`,
  `Quot.sound` (the standard Lean/Mathlib axioms).
* **The only file you need to read to trust the result is [`BBB/Spec.lean`](BBB/Spec.lean)**
  (≈ 100 lines, imports only Mathlib, definitions only). It defines Turing machines, BB and
  BBB by transliterating the definitions of the Coq/Rocq development
  [carrino/Coq-BBB4](https://github.com/carrino/Coq-BBB4) (in which BBB(2) = 6, BBB(3) = 55,
  BBB(4) = 32,779,478 were proved), and states `MainStatement`. The theorem
  `BBB.Coq.main : MainStatement` is proved in `BBB/Coq.lean`.
* The state count of the constructed machine (461 states beyond n: 366 machine states, the
  writer, 2 beep states) is computed **inside the kernel** (`decide +kernel`), not by trusted
  evaluation.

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

## Repository map

Current chain (used by the final theorem): `Spec, Coq, TM, Compute, TMCode, GTM, Frag,
Rounds, Bits, Lit, Example (G), Gh, SL2, SLMacro, SLMacro2, BProg, BProg5, BL, BLS, BLC,
BodyB, Small3, Small5, Small6` (some earlier files supply small lemmas).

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
| `IPT`, `IPTC`, `IPTM`, `IPSmall` | instruction-pointer backend: **N₀ = 400** (first 539, then 507, 468, 432, 425, 405) |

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
| no `tmp` register, shorter `FT` (`BProg10.lean`) | **400** | the temporary is `dq` (always zero where `tmp` was used), so one register less (2 chain states); flag via `mv tc prev; ifzD tc`: 4 fewer DAG nodes (340 machine states), K = 4·10² |

The threshold is an upper bound produced by this construction, not the true point where
BBB overtakes G.

## Independent checking

Besides `lake build`, the toolchain ships `leanchecker` (re-checks the environment in the
kernel from the `.olean` files) and `leanexport` + `nanoda_bin` (an independent kernel in
Rust). See `CHECKS.md` for the commands and results.

## Maintenance notes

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
