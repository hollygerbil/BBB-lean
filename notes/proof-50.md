# A 50-state beeper

The [machine](../machine/bbb50.txt) starts in A on blank tape and beeps
in AU. See the [annotated table](../machine/bbb50.pdf), the list of
[state names](../machine/bbb50.names) and the [generator](../tools/sub100/m44.py).

## Put the record straight into the countdown

In the [52-state construction](proof-52.md), a guest wrote a record to the
right of a delimiter. A later sweep folded all the records into the next
program. Here the next decrement already sees those pairs as high zeros.
This changes which program each guest runs, even within a single query.

The [writer](../BBB/SubWriter.lean) reaches the first restart marker
after 32 steps from blank. It takes 131 more steps to write the initial
layout. Each pair holds a flag and a value.

| Field | Pairs at placement | Interpretation |
| --- | --- | --- |
| Phase and marker | `1b 11` | b starts at zero |
| C | `10` repeated C times | Unary counter, initially four |
| Left boundary | `01 10` | Delimiter and permanent zero command |
| P | `1v` for each digit | Complemented binary, low bit first, initially empty |
| Separator and seed | `00 1x` | x is one when at least two pairs remain |
| Fuel | `01` repeated f − 2 times | Unallocated pairs, initially none |

The budget f includes the separator and seed. With only one pair, the
machine writes the seed flag but leaves a zero value. The first delete
then empties the queue without any appends.

At a positive P the machine increments its physical digits. This computes
P − 1. Read the new values in reverse physical order, append a zero and
start the cyclic program after its first zero. For example, a logical
four-bit value of 5 gives physical commands `10100` and a rotation
`10010`. The queue initially contains a single one. A zero deletes the
front bit. A one acts only on a front one, complementing the tail and
appending its old length modulo two.

When a guest halts after r appends, r + 2 pairs join P as high zeros.
A timeout restores the budget and adds just one zero. Both preserve the
decremented value. If the countdown runs out and C is positive, use one
counter pair to start an all-ones program one digit wider. When C first
runs out, convert the old P into a new unary counter, clear P and set the
phase bit. When C runs out again the round can end quietly.

## Recovery at the high digit

On a timeout the physical high bit must be one. The [placement
proof](../BBB/SubPrep.lean) establishes this for every reachable timeout.
After the first record, P has a high logical zero above a nonempty word.
The initial one-bit query also has a physical high one after decrement.
A full query of width at least three starts with an immediate deletion,
so that first guest cannot time out. Width two would be a problem. It
cannot occur, since the one-bit query adds at least one pair before the
merge. The invariant is preserved through both passes.

## Why the last beep comes late

In the ideal search a guest that never halts contributes one pair.
Every other guest contributes its entire record. The first four merges
give widths 1, 5, at least 60 and at least 2^60. [SubTstar](../BBB/SubTstar.lean)
checks the third bound using a lower bound for the 31 guests in the
five-bit query. At width 2^60 the [compiler bound](../BBB/SubChain.lean)
already covers all N ≤ 400. The resulting second pass has enough counter
pairs for four more initial merges and two per BB iteration. Its last
query has width w ≥ BB^[BB(N)](N).

Let c be the ideal cost before that query. Decrements whose results
begin with two significant ones give immediate deletes, no matter how
many high zeros accumulated. Each uses two pairs. Consequently budgets
from c + 2 through c + 2·2^(w−2) − 2 force a beep. Every sufficiently
large budget gives a quiet round.

The machine can jump over budgets. [SubWidth](../BBB/SubWidth.lean)
compares finite and ideal queries up to the first rollback of a halting
guest. At that point its ideal record is large enough to cover the
remaining fuel. [SubBudget](../BBB/SubBudget.lean) charges each timeout
to a distinct countdown value. If a round starts with g ≤ c + w, the
next budget is at most g + 2w + 9 + 2^(w−2). Hence the first round
above c + w is inside the beeping interval. Its budget alone requires
more than w steps on the blank tape. The [final proof](../BBB/SubTop.lean)
uses the earlier 400-state family for N > 400.

## Simulation

The [reference model](../tools/sub100/guest50.py) checks the whole tape
at each placement and restart. The [test](../tools/sub100/test50.py)
covers 11,956 separate placements, 1,060 complete prepared rounds, and
the first seven rounds from blank. The latter start at budgets 2, 11,
19, 35, 46, 56 and 68, reaching budget 81 after 183,904 steps.
The finite tests support the design. Only the Lean argument establishes
the inequality for every N ≥ 50. No minimality claim is made.

## Reproduction

From the root of the 50-state revision, with the pinned Lean toolchain
and Mathlib cache available, run

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/50/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m44 python genlean.py && MACH=m44 python exportm.py)
cmp tools/sub100/bbb50.txt machine/bbb50.txt
cmp tools/sub100/bbb50.names machine/bbb50.names
python tools/sub100/test50.py
lake build
lake env lean tools/sub100/Ax50.lean
lake env lean tools/sub100/Dump50.lean > tools/sub100/lean50.dump
python tools/sub100/isocheck.py machine/bbb50.txt tools/sub100/lean50.dump AU
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_50 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_50` to `pp_declars`. The simulator checks finite traces.
The Lean proof establishes the result for all N in the theorem.
