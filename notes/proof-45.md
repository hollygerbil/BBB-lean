# A 45-state beeper with a shared return sweep

The [machine](../machine/bbb45.txt) starts in A and beeps in AO.
The [annotated table](../machine/bbb45.pdf) gives the names in the
[source](../tools/sub100/m_45.py). The theorem is `BBB.Coq.main`.

## One less pair to prepare

At state O the head is on the first program flag. The layout is

```text
marker   (11)^(C+1)   01   (1p₀) (1p₁) … (1pₙ₋₁)   00   11   (01)^F
```

The marker is absent in the first pass and 01111100 in the last.
P stores an n-bit countdown with its low bit first. The budget f = F + 1
counts the seed 11 and the free pairs. The simulator counts the separator
too, so its fuel field is f + 1.

A decrement leaves the complement of the predecessor, as in the
[46-state machine](proof-46.md). The guest reads from the high end and
starts just after the first zero. An all-ones program deletes the seed.

When the queue empties after r appends, there are r + 1 spent pairs.
The machine raises the next flag and inspects its value in state D.
A zero means the last free pair has been used. D visits y, beeps and
supplies a replacement seed. Otherwise the new seed is already present.
The machine clears the last spent pair to make the new separator.
H and HD turn the remaining r spent pairs into high zeros. At the old
separator H and HG turn around, and the program restoration sweep adds
one more high zero. Thus a successful guest adds r + 1 bits to P.

On timeout the recovery sweep returns all the spent and live pairs to
the free region. It uses the extra pair created by the failed append
to add a single high zero at no cost. Both paths preserve the value
of the predecessor.

## Two passes

When P reaches zero, the same H sweep turns its digits to ones. If
C is positive it falls by one and the new program has width n + 1
and value 2^(n+1) − 2. The old delimiter supplies the low zero.
At C = 0 the machine inspects the marker.

* On the first pass, the machine writes the marker four cells farther
  left, converts the old program to a unary counter of n − 2 units and
  starts P at 1. This costs one pair and beeps on exact exhaustion.
* On the last pass the machine uses a fixed part of the tape as a
  short program. Its sweeps recycle the remaining space and move the
  left edge another six cells left. It restarts with C = 2, P = 61
  of width six, and budget n + f + 2.

Write Φ = C + n on the first pass and Φ = C + n + 2 on the last.
Within a round Φ + f never decreases. At restart the whole sum becomes
the new budget. Each regular round therefore gains at least eight pairs.
[SubPh4](../BBB/SubPh4.lean) checks the sweeps and
[SubProgress](../BBB/SubProgress.lean) proves the accounting.

## Why a beep is late

After exact exhaustion the machine continues with a live seed. A guest
can still time out, so the proof needs a separate argument for the last
beep. Once only the seed remains, every decrement either times out or
beeps and replaces the seed. The last decrement, from one to zero,
always runs the synthetic delete. At its beep, a marked cell is at least
the next round's budget away from the head. Since the tape was initially
blank, at least that many steps have elapsed.

For an ideal run with unlimited fuel, the first two merges give widths
at least 68 and 2^68. This exceeds the program length bound for every
N ≤ 400. The next countdown contains a compiled guest whose output
supplies enough unary pairs to iterate BB as required.
[SubTstar](../BBB/SubTstar.lean) gives the details.

Let w be the width at the start of the last ideal countdown, and c
the preceding ideal cost. Budgets from c + 2 to c + 2^(w−2) − 3 force
a beep because the first predecessors all run an immediate delete.
Consider the first budget above c + w. A jump from a beeping round
already supplies a late beep. For a quiet jump, the comparison in
[SubWidth](../BBB/SubWidth.lean) and [SubBudget](../BBB/SubBudget.lean)
shows that this budget is inside the interval. Once the whole ideal
computation fits, all subsequent rounds are quiet.

## Simulation

The first placement from blank tape is at step 306 with C = 2, P = 13
of width four and f = 4. After two decrements, step 458 has P = 11 of
width seven and f = 1. The [startup proof](../BBB/SubWriter.lean) checks
these transitions. This shortened first round leads to the first regular
round with a beep witnessing its budget.

The simulator checked 1,000 moves after the initial placement through
step 3,989,274. It also checked 28,272 individual moves from prepared
tapes and 640 complete last countdowns through restart. These finite
tests are separate from the proof.

## Reproduction

Run the following from the repository root at the 45-state revision
with the pinned toolchain and Mathlib cache.

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/45/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m_45 python genlean.py && MACH=m_45 python exportm.py)
cmp tools/sub100/bbb45.txt machine/bbb45.txt
cmp tools/sub100/bbb45.names machine/bbb45.names
python tools/sub100/test45.py
lake build
lake env lean tools/sub100/Ax45.lean
lake env lean tools/sub100/Dump45.lean > tools/sub100/lean45.dump
python tools/sub100/isocheck.py machine/bbb45.txt tools/sub100/lean45.dump AO
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_45 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_45` to `pp_declars`.
