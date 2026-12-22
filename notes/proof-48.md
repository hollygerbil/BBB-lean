# A 48-state beeper

The [table](../machine/bbb48.txt) starts in A and beeps in AU. See the
[annotated transitions](../machine/bbb48.pdf), [symbolic names](../machine/bbb48.names)
and [generator](../tools/sub100/m46.py).

## Keep counting after a beep

The [49-state machine](proof-49.md) used a special sweep to restart
immediately after running out of space. The new machine continues the
current round. This removes state z.

At the end of a halting guest with r appends there are r + 1 spent pairs
`01`. If there are enough free pairs, the record adds r + 2 high zeros
to the program, as in the [50-state construction](proof-50.md). At exact
exhaustion, D reads a blank in place of the next fuel value. It moves
left into the beep state y. A second step left puts D on the last
spent value, a one. Ordinary placement is now possible. The last spent
pair becomes the new separator and the seed is `10`, with value zero.
The program gains r + 1 high zeros in this case.

With that seed every append command is inert. The permanent zero
ensures a delete, which empties the queue. Consequently every remaining
decrement in this round beeps and adds one high zero. The countdown
still decreases. [SubCode](../BBB/SubCode.lean) proves termination of
this part using the same lexicographic measure as the ideal search.

## Bounding the time of a beep

The earlier uniform bound on growth between restarts is no longer
needed. In [SubExit](../BBB/SubExit.lean), `Ring g a c` witnesses a beep
between two configurations with a one on the tape at least g cells to
the left of the head. The machine started on blank tape, so the beep
time is at least g. Merges preserve the sum of the counter and program
widths. A later decrement provides a new witness. At the end of a
beeping round, this argument gives a beep at least as late as the next
starting budget.

As before, let c be the ideal cost before the last countdown and w
its width. [SubTop](../BBB/SubTop.lean) considers the first starting
budget above c + w. If the preceding round beeped, its witness suffices.
For a quiet round the [budget bound](../BBB/SubBudget.lean) still applies.
The new budget is then inside the interval where the last ideal query
forces a beep. Either way, a beep occurs after w steps. All rounds with
enough space for the full ideal search are quiet. This proves finiteness.

## Simulation

The [startup proof](../BBB/SubWriter.lean) reaches the initial layout
at step 438. The first round begins with budget one and the zero seed.
There are no timeouts in this round. A countdown of width n contributes
2^n − 1 high zeros. A merge adds one more bit. Starting with an empty
program, the next four queries therefore have widths 1, 3, 11 and 2,059.

The [simulator](../tools/sub100/test48.py) compares complete placements
through the beginning of the fourth query at step 35,603,902. It checks
2,055 beeps after startup. This covers a prefix of the first round.
Separate tests check 128 restarts, 11,956 individual placements and
512 complete final queries, including resets to the writer.

## Reproduction

From the root of the 48-state revision, with the pinned Lean toolchain
and Mathlib cache available, run

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/48/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m46 python genlean.py && MACH=m46 python exportm.py)
cmp tools/sub100/bbb48.txt machine/bbb48.txt
cmp tools/sub100/bbb48.names machine/bbb48.names
python tools/sub100/test48.py
lake build
lake env lean tools/sub100/Ax48.lean
lake env lean tools/sub100/Dump48.lean > tools/sub100/lean48.dump
python tools/sub100/isocheck.py machine/bbb48.txt tools/sub100/lean48.dump AU
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_48 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_48` to `pp_declars`. The simulator checks finite traces.
The Lean proof establishes the result for all N in the theorem.
