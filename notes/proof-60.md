# A 60-state beeper

The [60-state table](../machine/bbb60.txt) starts in A on blank tape.
A visit to W is a beep. The [annotated PDF](../machine/bbb60.pdf)
shows the layout and all 120 transitions.

## Three uses for one walk

The machine works in pairs of cells. The first is a flag and the
second holds a value. A free pair is `01`. The [61-state machine](proof-61.md)
recovered space after a guest overflow by walking left. It handled a
zero data bit together with the next live pair on its left.

The new walk handles one pair at a time. It turns any of `11`, `10`
or `01` into `01` and continues left. A pair of zeros stops it. This
simple rule can do three jobs.

* On a guest overflow it restores live data and spent queue pairs to
  free space. The guest's `00` marker stops the walk so that the machine
  can try the next program.
* When a placement fails, the machine fills the work area with ones
  as it walks left. It must beep by the time it passes the separator
  next to the committed records. The [zero left by the last read command](proof-62.md)
  lets it continue through the read part of the program to the left
  boundary. An append scan takes it back to the right end. The same
  rollback now clears the entire block, including the unary counter.
* At the end of a quiet round, a forward sweep sets each value cell
  to one. Its state depends on the preceding value, so it can share
  a transition with the counter logic. The guaranteed final zero
  ensures that it turns around in the right state. Rollback now finds
  the left edge without encountering a premature stop.

[SubPh2](../BBB/SubPh2.lean) proves the common walk. [SubPh3](../BBB/SubPh3.lean)
uses it for an overflow, and [SubPh4](../BBB/SubPh4.lean) proves both
ways of finishing a round. This removes two states, `RbF1` and `Wc2f`.
The writer needs one state, `RnWf`, back. In [m36](../tools/sub100/m36.py)
there are 62 symbolic states. The compatible transitions of `Dv`, `Ef`
and `Xs` share row AI.

## Starting from blank tape

During the search we first tested the computation on prepared tapes.
Many tables worked on those inputs but could never initialize a round
from blank tape. We searched for short writers by assigning transitions
as the simulator first needed them. We then varied transitions that
took different routes to the same configuration and tested the blank
start again. A candidate had to keep working throughout a round.

One such route is safe because the guest queue starts with a one.
If its front is zero, at least one deletion must have taken place.
The [guest invariant](../BBB/SubRun.lean) therefore guarantees a spent
pair next to the queue when the skip routine needs it.

[SubTop](../BBB/SubTop.lean) checks the 159-step prefix from blank tape.
The first round starts with nine free pairs. The [104-step writer](../BBB/SubPh1.lean)
uses eight of them and a blank pair to the left. It sets the unary
counter C to four and P to two, encoded as `01` with the low bit first.

## Why four counter pairs suffice

Both decrements of the initial P select programs that delete the seed
immediately. Their records contribute four pairs. The first merge
therefore gives a program of length 2 + 3 + 4 = 9. Two more merges
give length at least 2^73. The fourth supplies enough pairs for the
second pass to perform BB(N) iterations. [SubChain](../BBB/SubChain.lean)
and [SubTstar](../BBB/SubTstar.lean) prove these inequalities.

The budget starts at one and grows by three or four. Among the four
budgets immediately below the ideal space cost T, the machine must
visit at least one. All four force a beep, and every budget at or
above T is quiet. The fixed machine gives the bound for 60 ≤ N ≤ 16,384.
The earlier family covers larger N. [Coq](../BBB/Coq.lean) transfers
the result to the definitions in [Spec](../BBB/Spec.lean). The
construction leaves the least possible threshold open.

## Reproduction

From the root of the 60-state revision, with the pinned Lean toolchain
and Mathlib cache available, run

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/60/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m36 python genlean.py && MACH=m36 python exportm.py)
cmp tools/sub100/bbb60.txt machine/bbb60.txt
cmp tools/sub100/bbb60.names machine/bbb60.names
python tools/sub100/test60.py
lake build
lake env lean tools/sub100/Ax60.lean
lake env lean tools/sub100/Dump60.lean > tools/sub100/lean60.dump
python tools/sub100/isocheck.py machine/bbb60.txt tools/sub100/lean60.dump W
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_60 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_60` to `pp_declars`. The simulator checks finite traces.
The Lean proof establishes the result for all N in the theorem.
