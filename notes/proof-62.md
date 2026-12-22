# A 62-state beeper

[The machine](../machine/bbb62.txt) starts in A on blank tape and beeps in Z.
The [annotated table](../machine/bbb62.pdf) includes all 124 transitions.
This revision saves a state by changing how a halting program marks the tape.

## A marker for free

The machine counts down a binary program counter P. Each guest reads a
suffix of the counter followed by a compulsory zero Z, wrapping to the
start as necessary. A cursor distinguishes commands already read in the
current cycle from those still unread. The tape uses two cells per bit,
a flag for the region or cursor and a cell for the value.

A placement needs two free pairs to start a guest. When placement fails,
the machine must beep and turn the entire work area back into free space.
The hard part is finding the boundary between read and unread commands.
The [63-state design](proof-63.md) used a separate state in this walk.

Now a zero deletes the front bit and a one conditionally appends. A
halting guest must end with a deletion. The last read value is therefore
zero whenever the machine commits a run. At a new query the terminal
zero plays the same role. A rollback can leave the cursor elsewhere but
it also recovers both placement pairs. Consequently the next placement
cannot fail in that case. [ZeroMark](../BBB/SubCode.lean) expresses the
invariant and its exception.

The [failure walk](../BBB/SubPh4.lean) fills the committed and unread
suffix with ones. It extends this block over trailing read zeros until
it sees a one, at latest in the left separator. It leaves a marker there
and goes right using the existing append-zero scan. The rollback walk
then converts the suffix to free pairs. This removes `Fv1`. The quiet
return also takes a shorter path, freeing a transition for the writer.
The [generator](../tools/sub100/m34.py) has 64 symbolic states. Three
compatible states share one row, giving 62.

## Why the new commands suffice

On a one, if the queue front is one, the guest appends a one after an
even number of deletions and a zero after an odd number. A group of
commands `1^n 0` emits a run of n equal bits or nothing and then consumes
one bit. Successive groups alternate output values. The [compiler](../BBB/SubGuest.lean)
represents each data bit by 4B copies and two zeros, where B bounds
the length of a cyclic tag appendant. Four groups per output bit suffice.
The final two deletes are part of the encoding. This gives the required
zero ending without adding extra commands that would consume data.

## The bound

The [startup proof](../BBB/SubTop.lean) reaches the first round in 130
steps. The 66-step writer uses seven fuel pairs and a blank pair on the
left. It starts the unary counter at five and P empty. The first four
merges give program lengths at least 3, 8, 75 and 2^73. The fifth supplies
enough space for the second pass to run through BB(N) iterations. See
[SubTstar](../BBB/SubTstar.lean) for the inequalities.

The budget starts at one and grows by three or four each round. The
[four budgets](../BBB/SubRound.lean) just below the ideal space cost
all force a beep. Thus the machine must encounter at least one of them.
All sufficiently large budgets are quiet. The fixed witness covers
62 ≤ N ≤ 16,384 and the earlier family covers larger N. The result
does not establish optimality.

## Reproduction

From the root of the 62-state revision, with the pinned Lean toolchain
and Mathlib cache available, run

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/62/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m34 python genlean.py && MACH=m34 python exportm.py)
cmp tools/sub100/bbb62.txt machine/bbb62.txt
cmp tools/sub100/bbb62.names machine/bbb62.names
python tools/sub100/test62.py
lake build
lake env lean tools/sub100/Ax62.lean
lake env lean tools/sub100/Dump62.lean > tools/sub100/lean62.dump
python tools/sub100/isocheck.py machine/bbb62.txt tools/sub100/lean62.dump Z
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_62 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_62` to `pp_declars`. The simulator checks finite traces.
The Lean proof establishes the result for all N in the theorem.
