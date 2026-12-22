# A 63-state beeper

[The table](../machine/bbb63.txt) starts in A on blank tape and beeps
on visits to AA. It has 126 transitions. The construction uses the
[deletion-parity guest](proof-64.md) with a new way to finish each
program countdown. The [annotated PDF](../machine/bbb63.pdf) gives
both the working tape layout and the complete table.

## Reusing a boundary

A query counts the binary program counter P down to zero, accumulating
records of the programs that halted. The ordinary decrement turns a
prefix of zeros into ones. When it runs out of bits on the right,
the new return sweep clears those ones again, including the old left
boundary. Immediately before the records there is a delimiter S whose
value cell is still one.

Let n be the length of P. The next action depends on the unary counter C.

- With a counter pair available, it becomes the new left boundary.
  The new P consists of n + 2 zeros, a one, then all the records.
  Even when no program halted, P ends in a one. This high bit ensures
  that the next query reaches every program used in the dominance proof.
- On the first underflow, the machine sets the pass flag. A single state
  writes ones until it encounters the surviving one in S. This makes
  n + 2 unary pairs and restores S as the left boundary of the new P.
  The entire record list becomes P. The construction works even if that
  list is empty.
- On the second underflow, the machine recovers the fuel and ends
  the round quietly.

This removes `RnWv` and makes both transitions of `RnWf` available for
writing the initial layout. The new writer also uses the rollback path.
During rollback a zero data bit is processed together with the next live
pair to its left. Such a pair exists because a guest can run out of space
only during a conditional append, which requires a one at the front.
[`SafeRB`](../BBB/SubPh2.lean) records exactly the grouping needed for
that walk.

## Growth and the last beep

The [startup proof](../BBB/SubTop.lean) checks 155 transitions to the
first round. The writer uses nine pairs and takes 118 steps. Each round
starts with five unary pairs and P = 3, encoded as two ones. Four merges
give a program of length at least 2^128. The fifth supplies enough pairs
for the second pass to perform all BB(N) iterations. The formal bounds are
in [SubTstar](../BBB/SubTstar.lean).

The first budget is one. A quiet round adds three pairs. Failure adds
three or four. Let T be the space used by the ideal computation. Every
budget of at least T is quiet. The four budgets immediately below T all
force beeps by [`beep_short`](../BBB/SubRound.lean). With the largest
increment now four, at least one of these budgets must occur. The time
to reach the beep exceeds the desired iterated value.

[SubTop](../BBB/SubTop.lean) combines this fixed witness for
63 ≤ N ≤ 16,384 with the existing family for larger N.
[Coq](../BBB/Coq.lean) transfers the inequality to the trusted statement.
No minimality claim follows from this construction.

## Reproduction

From the root of the 63-state revision, with the pinned Lean toolchain
and Mathlib cache available, run

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/63/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m33 python genlean.py && MACH=m33 python exportm.py)
cmp tools/sub100/bbb63.txt machine/bbb63.txt
cmp tools/sub100/bbb63.names machine/bbb63.names
python tools/sub100/test63.py
lake build
lake env lean tools/sub100/Ax63.lean
lake env lean tools/sub100/Dump63.lean > tools/sub100/lean63.dump
python tools/sub100/isocheck.py machine/bbb63.txt tools/sub100/lean63.dump AA
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_63 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_63` to `pp_declars`. The simulator checks finite traces.
The Lean proof establishes the result for all N in the theorem.
