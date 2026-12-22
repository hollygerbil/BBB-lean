# A 58-state beeper

The [machine](../machine/bbb58.txt) starts on a blank tape in A and beeps
on visiting W. The [annotated table](../machine/bbb58.pdf) gives all
116 transitions. The main change from the [60-state machine](proof-60.md)
is a different guest language.

## Counting on the way out

The old interpreter remembered the parity of earlier deletions as it
crossed the records and spent pairs. It could then append the correct bit
to a queue of any length. The new interpreter ignores that history.
On a command `0` it deletes the first bit as before. On `1` it leaves
a queue starting in zero alone. Given a queue `1 Q`, it passes over the
front and walks across the tail Q. It flips every bit of Q and appends
a one for odd |Q| or a zero for even |Q|. The parity starts at zero
and toggles on each pair as the machine walks to the free space.

Suppose the old tail has even length. One scan appends a zero. The next
scan flips that zero to a one and appends a one. The two flips cancel
on the old tail. For odd length we get two zeros by the same argument.

| Starting queue | After one scan | After two scans |
| --- | --- | --- |
| `1 01` | `1 10 0` | `1 01 11` |
| `1 011` | `1 100 1` | `1 011 00` |

## Why it suffices

The cyclic tag compiler emits slots of the form `1^n 0` with n even.
When the front is one, the n scans add n copies of the bit determined
by the initial tail length, and the delete changes the parity. When
the front is zero, only the delete affects the queue. Starting with
a single one, successive slots therefore offer runs of ones and zeros
in alternation. [SubGuest](../BBB/SubGuest.lean) proves the two-scan
identity, the even-run lemma and the simulation used in the growth bound.

An arbitrary guest may take a different path than it took on the
60-state machine. It may use an odd number of scans, and an overflow
can interrupt a pair of scans. The new rollback proof in
[SubPh3](../BBB/SubPh3.lean) accepts any complemented tail followed
on its left by the original front one. The reset after a beep has to
handle a run of live zeros for the same reason.
[SubPh4](../BBB/SubPh4.lean) proves that this also recovers all the space.

The [generator](../tools/sub100/m37.py) removes `F2a0` and `F2a1v`.
The two end-of-queue checks now alternate roles. The writer, counters,
and increments of three or four pairs are unchanged. The fixed machine
suffices through N = 16,384. The existing family covers all larger N.
This proves a sufficient threshold and leaves its optimality open.

## Reproduction

From the root of the 58-state revision, with the pinned Lean toolchain
and Mathlib cache available, run

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/58/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m37 python genlean.py && MACH=m37 python exportm.py)
cmp tools/sub100/bbb58.txt machine/bbb58.txt
cmp tools/sub100/bbb58.names machine/bbb58.names
python tools/sub100/test58.py
lake build
lake env lean tools/sub100/Ax58.lean
lake env lean tools/sub100/Dump58.lean > tools/sub100/lean58.dump
python tools/sub100/isocheck.py machine/bbb58.txt tools/sub100/lean58.dump W
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_58 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_58` to `pp_declars`. The simulator checks finite traces.
The Lean proof establishes the result for all N in the theorem.
