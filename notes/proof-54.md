# A 54-state beeper

The [table](../machine/bbb54.txt) starts in A and beeps in U. See the
[annotated transitions](../machine/bbb54.pdf), [symbolic names](../machine/bbb54.names)
and [generator](../tools/sub100/m41.py).

## One fewer state in the guest

The [previous construction](proof-55.md) tracked the parity of the
queue tail during an append. In the new representation the first bit
is stored directly, the second is inverted, the third is stored directly,
and so on.

* With a one at the front, an append complements the tail and appends
  its old length modulo two. For a tail of length k the new bit is at
  index k + 1, counting from zero. Its physical value is therefore
  (k mod 2) XOR ((k + 1) mod 2), which is always one.
* Deleting the front changes the parity of every remaining index.
  Inverting the remaining values during this sweep preserves their
  logical values.
* With a zero at the front an append command still does nothing.

The [guest proof](../BBB/SubPh3.lean) implements these operations for
arbitrary queues. The program compiler and the guest semantics stay
the same. The extra sweep on deletion also changes how the machine
starts up. The writer uses the quiet cleanup routine and the scan
that clears the marks on a program. The final extra command is zero,
so it can enter that scan through a state used for unmarked cells.

## Initial counters

The [startup proof](../BBB/SubTop.lean) follows 1,831 steps from blank
tape to a marker and 26 fuel pairs. The [writer](../BBB/SubPh1.lean)
uses 23 of the fuel pairs. In 808 steps it creates a unary counter of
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

The [round test](../tools/sub100/test54.py) checks 1,058 prepared
rounds against an independent queue model. Its optional full trace
compiles the table to C and simulates individual steps from blank
tape. The first 16,383 decremented words begin with two ones. Three
free pairs suffice for the separator, seed and one append. The second
append overflows and each rollback adds one pair to the tape.

The next word starts with 10 and consumes all three free pairs. The
next placement fails, triggering a beep. At step 1,077,022,263 the
machine is at the start of budget 16,391. The test checks every cell
after each rollback, after the successful guest and on reset.
The [guest test](../tools/sub100/guest54.py) checks 3,510 separate
runs, including 399 wraps and 567 rollbacks. The simulations are finite.
The Lean theorem concerns all N ≥ 54.

## Reproduction

From the root of the 54-state revision, with the pinned Lean toolchain
and Mathlib cache and a C compiler available, run

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/54/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m41 python genlean.py && MACH=m41 python exportm.py)
cmp tools/sub100/bbb54.txt machine/bbb54.txt
cmp tools/sub100/bbb54.names machine/bbb54.names
python tools/sub100/test54.py --long
python tools/sub100/guest54.py
lake build
lake env lean tools/sub100/Ax54.lean
lake env lean tools/sub100/Dump54.lean > tools/sub100/lean54.dump
python tools/sub100/isocheck.py machine/bbb54.txt tools/sub100/lean54.dump U
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_54 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_54` to `pp_declars`. The simulator checks finite traces.
The Lean proof establishes the result for all N in the theorem.
