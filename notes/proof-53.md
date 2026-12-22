# A 53-state beeper

The [table](../machine/bbb53.txt) starts in A and beeps in U. See the
[annotated transitions](../machine/bbb53.pdf), [symbolic names](../machine/bbb53.names)
and [generator](../tools/sub100/m42.py).

## Dispatch at the cursor

The [previous machine](proof-54.md) used a separate state to decide
which queue operation to perform. The cursor reaches the value of
an unmarked command or the left boundary `11`. There are three cases.

| Value | Flag | Action |
| --- | --- | --- |
| 0 | always 0 | Start a delete immediately. |
| 1 | 0 | Start a conditional append. |
| 1 | 1 | At the boundary, restore the command flags and run the extra zero. |

Both command paths now enter the same state, F1d. A delete enters it
on the next flag. An append enters it one cell earlier, on its own
value, which is one. The next flag is also one because it belongs to
a marked command or the right separator. These two ones put the head
on the append path. This removes two tape steps from every delete and
eliminates state Mv. [SubPh2](../BBB/SubPh2.lean) proves the cursor
invariant and [SubWalk](../BBB/SubWalk.lean) proves the two sweeps.

## Initial counters

The [startup proof](../BBB/SubTop.lean) follows 1,795 steps from blank
tape to a marker and 26 fuel pairs. The [writer](../BBB/SubPh1.lean)
uses 23 of the fuel pairs. In 790 steps it creates a unary counter of
length seven and a 16-bit word of ones, leaving the first budget of
three pairs. This writer works for every budget.

In the first pass, four merges of the ideal computation suffice to
reach a width of at least 2^73. The fifth adds at least 2 BB(N) + 5
pairs for N ≤ 16,384. The remaining two merges only increase the width.
The [growth argument](../BBB/SubTstar.lean) and
[budget bound](../BBB/SubBudget.lean) then give the same interval of
late beeps as in the 55-state construction. The 400-state family
covers N above 16,384. The threshold is an upper bound on the least
possible one.

## Simulation

The [round test](../tools/sub100/test53.py) checks 1,058 prepared
rounds against an independent queue model. Its optional full trace
compiles the table to C and simulates individual steps from blank
tape. The first 16,383 decremented words begin with two ones. Three
free pairs suffice for the separator, seed and one append. The second
append overflows and each rollback adds one pair to the tape.

The next word starts with 10 and consumes all three free pairs. The
next placement fails, triggering a beep. At step 1,077,022,205 the
machine is at the start of budget 16,391. The test checks every cell
after each rollback, after the successful guest and on reset.
The [guest test](../tools/sub100/guest53.py) checks 3,510 separate
runs, including 399 wraps and 567 rollbacks. The simulations are finite.
The Lean theorem concerns all N ≥ 53.

## Reproduction

From the root of the 53-state revision, with the pinned Lean toolchain
and Mathlib cache and a C compiler available, run

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/53/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m42 python genlean.py && MACH=m42 python exportm.py)
cmp tools/sub100/bbb53.txt machine/bbb53.txt
cmp tools/sub100/bbb53.names machine/bbb53.names
python tools/sub100/test53.py --long
python tools/sub100/guest53.py
lake build
lake env lean tools/sub100/Ax53.lean
lake env lean tools/sub100/Dump53.lean > tools/sub100/lean53.dump
python tools/sub100/isocheck.py machine/bbb53.txt tools/sub100/lean53.dump U
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_53 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_53` to `pp_declars`. The simulator checks finite traces.
The Lean proof establishes the result for all N in the theorem.
