# A 56-state beeper

The [table](../machine/bbb56.txt) starts in A and beeps in V.
See the [annotated transitions](../machine/bbb56.pdf), [symbolic
names](../machine/bbb56.names) and [generator](../tools/sub100/m39.py).

## Reversing the guest

The [57-state machine](proof-57.md) selected a suffix at each decrement.
Here the entire decremented word becomes the new program. The low bit
is still on the left, so decrementing is easy. For execution, walk to the
right delimiter and read the bits from high to low. After the low bit,
execute an extra delete at the zero pair Z. Repeat until the queue empties
or the budget runs out.

Each command marks a flag on return. Returning past the low bit clears
all the flags, then control goes back to Z. This leaves an unmarked zero
at every completed run. On an earlier halt the command itself is a delete,
also a zero. This invariant makes the failure sweep work even after a
rollback. [SubWalk](../BBB/SubWalk.lean) and [SubPh2](../BBB/SubPh2.lean)
verify the cursor and command walks.

The second change removes the need to distinguish different kinds of
committed values during the forward scans. A guest starts with a separator
`00` followed by the seed `11`. Each deletion leaves a spent pair `01`.
A halting guest with r appends thus commits r + 2 pairs. During the next
placement the machine changes *all* older pairs to `01`, preserving total
length. The sole remaining `00` to the right of the delimiter separates
the current guest from these records. This lets the machine share parts
of the forward walks for decrement, delete and conditional append.

## Growth at a fixed width

The forced high-to-low order changes the counting argument in
[SubChain](../BBB/SubChain.lean). A counter of width w with its top
bit set visits all 2^(w−1) words starting with zero. Each immediately
deletes the seed and contributes two pairs. The next counter therefore
has at least 2^w high ones from these records.

To get the Busy Beaver contribution we need a compiled guest at precisely
the new width. The padding lemma `dom_pad` in [SubGuest](../BBB/SubGuest.lean)
inserts extra append commands just before the final zero. The queue front
at that point is inactive, so each such command leaves the queue intact.
There is a zero early enough in the compiled word to make it numerically
smaller than the counter. Thus the countdown includes it.

The blank run reaches a budget of two after 251 steps. The writer uses
138 steps to prepare a unary counter of five and the program `11`. Four
merges suffice for a width of at least 2^73. The fifth can now use the
compiled guest to provide the BB contribution. As before, the second
pass has enough counter pairs to iterate BB. [SubTstar](../BBB/SubTstar.lean)
proves the bound through N = 16,384, and [SubTop](../BBB/SubTop.lean)
combines the fixed machine and the earlier family for all N ≥ 56.

## Simulation

The round test compares bounded examples with a queue model and checks
the blank run through budget 100. Program widths and fuel in the random
round test are deliberately small because repeated rollbacks can take
a long time. A separate guest test checks the entire tape and head at
each command and on exit, covering every positive counter of widths
one through eight with five fuel settings, plus 1,000 random cases.
These finite checks help diagnose implementation errors. The proof of
the last beep for all required inputs is in Lean.

## Reproduction

From the root of the 56-state revision, with the pinned Lean toolchain
and Mathlib cache available, run

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/56/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m39 python genlean.py && MACH=m39 python exportm.py)
cmp tools/sub100/bbb56.txt machine/bbb56.txt
cmp tools/sub100/bbb56.names machine/bbb56.names
python tools/sub100/test56.py
python tools/sub100/guest56.py
lake build
lake env lean tools/sub100/Ax56.lean
lake env lean tools/sub100/Dump56.lean > tools/sub100/lean56.dump
python tools/sub100/isocheck.py machine/bbb56.txt tools/sub100/lean56.dump V
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_56 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_56` to `pp_declars`. The simulator checks finite traces.
The Lean proof establishes the result for all N in the theorem.
