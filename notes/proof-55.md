# A 55-state beeper

The [table](../machine/bbb55.txt) starts in A and beeps in V. Its 55
states include the writer and startup. See the [annotated transitions](../machine/bbb55.pdf),
[symbolic names](../machine/bbb55.names) and [generator](../tools/sub100/m40.py).

## One less fuel check

The [previous machine](proof-56.md) checked two free pairs before
starting each guest. The first pair becomes the separator `00`, and
the second becomes the one-bit queue `11`. Now the machine checks only
the first pair and writes the flag of the second, even on blank tape.

| Pairs available | Result |
| --- | --- |
| 0 | Start the failure sweep and beep. |
| 1 | The seed is `10`, a live zero. Conditional appends do nothing. The program always contains a delete, which empties the queue and leaves zero free pairs. |
| 2 or more | The seed is `11`. Run the usual guest. |

If the program counter is zero there is no guest. The short case then
either repairs the seed as part of a new delimiter or finishes the round
quietly. The proofs in [SubPh4](../BBB/SubPh4.lean) and [SubCode](../BBB/SubCode.lean)
account for both possibilities. A shortfall of exactly one pair can be quiet.

## Boot and rollback

An overflow turns the rightmost blank pair into `01`, restores the queue
to fuel and leaves one committed pair. Thus the guest costs zero *net*
fuel and increases the physical tape length by one pair. At the left end,
cleanup leaves a special first pair `11`. The writer can now start on
blank tape using only states already available for the computation.

At step 292 the machine has a marker and twelve ordinary fuel pairs.
After another 188 steps it reaches the first placement with five unary
counter pairs, the four-bit word `1111` and three free pairs.
[SubPh1](../BBB/SubPh1.lean) proves the writer for every budget. It
first uses a temporary zero in the unary region. The first two programs
delete their seeds immediately, and an underflow turns the four committed
pairs into the initial program.

## Why the budget cannot jump over the late beeps

Consider the ideal round, which rolls back exactly the nonhalting guests.
Let T denote its net fuel cost and w the width of the final query. The
proof in [SubTstar](../BBB/SubTstar.lean) gives w ≥ 16,384 and
w ≥ BB^[BB(N)](N) for N ≤ 16,384.

* In the final countdown the last 2^(w−1) words all begin with zero.
  Each costs two pairs and immediately deletes its seed. This gives
  [a whole interval of forced beeps](../BBB/SubChain.lean) when the
  starting budget is between T − 2^w and T − 2, inclusive.
* [SubWidth](../BBB/SubWidth.lean) compares an arbitrary finite round
  to the ideal one. They agree until a halting guest first runs out of
  space. The ideal record of this guest covers all the remaining fuel
  on the finite tape. Each still-pending program commits at least one
  pair in the ideal countdown, enough to cover each possible rollback.
  At the next boundary the ideal width covers the finite width plus
  the remaining fuel. Exponential growth of the ideal widths preserves
  this inequality. The comparison also covers a shorter second pass.
* Every finite program width is therefore at most w and the counter
  length is at most w + 1. At a query boundary these two lengths include
  the space from all earlier rollbacks. Within the query only the upper
  half of the countdown can roll back. [SubBudget](../BBB/SubBudget.lean)
  uses the number of remaining words above the halfway point to bound
  further expansion. Including cleanup and the writer, the next budget
  is at least four pairs larger and at most 2w + 2^(w−1) pairs larger.

Since w + 2w + 2^(w−1) + 2 ≤ 2^w, some round starts between
T − 2^w + w and T − 2. By then elapsed time is at least w, since the
head is that far from a mark written on the tape. The round beeps later.
Every budget at or above T gives a quiet round. [SubTop](../BBB/SubTop.lean)
therefore proves the strict bound and combines it with the 400-state
family for larger N. No minimality claim is made.

## Simulation

The [round test](../tools/sub100/test55.py) checks 1,058 prepared rounds,
including one-pair exits, against an independent queue model. On blank
tape it checks complete rounds through budget 46. At budget 52 the
second query starts with a 50-bit counter and seven free pairs. Its
first six commands are ones, so the sixth append runs out of space.
The same is true for many consecutive words. The test checks the entire
tape after each of the first 333 rollbacks, stopping at step 1,521,130.
The remainder of this long round is covered by the proof.

The [guest test](../tools/sub100/guest55.py) compares commands, head
positions and tape contents for 3,510 guests. It includes every positive
counter of widths one through eight with five fuel settings and 1,000
random cases.

## Reproduction

From the root of the 55-state revision, with the pinned Lean toolchain
and Mathlib cache available, run

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/55/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m40 python genlean.py && MACH=m40 python exportm.py)
cmp tools/sub100/bbb55.txt machine/bbb55.txt
cmp tools/sub100/bbb55.names machine/bbb55.names
python tools/sub100/test55.py
python tools/sub100/guest55.py
lake build
lake env lean tools/sub100/Ax55.lean
lake env lean tools/sub100/Dump55.lean > tools/sub100/lean55.dump
python tools/sub100/isocheck.py machine/bbb55.txt tools/sub100/lean55.dump V
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_55 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_55` to `pp_declars`. The simulator checks finite traces.
The Lean proof establishes the result for all N in the theorem.
