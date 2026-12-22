# A 57-state beeper

The [table](../machine/bbb57.txt) starts in A and beeps in V.
See the [annotated transitions](../machine/bbb57.pdf) and
[symbolic names](../machine/bbb57.names).

## Write before checking

The [58-state machine](proof-58.md) began each guest run by reserving
two free pairs. It turned the first pair into the separator `00` and
the second into the seed `11`. It used an extra state to write the flag
of the seed on the way back.

The [new table](../tools/sub100/m38.py) writes that flag on the way
out, before checking the value of the second pair. There are three cases.

| Free pairs | What happens |
| --- | --- |
| Two or more | The value is one. The leftward walk starts one cell earlier, passes the new flag and finds the first separator. |
| One | The value is zero. Write a one and turn back. The failure sweep now has one extra `11` pair on its right. |
| Zero | The first check fails as before. |

The second case is the delicate one. After converting the first pair
back to `01`, the machine is in exactly the state used when the first
check fails. The extra `11` is already in the form produced by the sweep.
The generalization of `failW` in [SubPh4](../BBB/SubPh4.lean) accepts
any number of such pairs, and the two cases use zero and one. Both
must visit the beep state and return every pair to the new budget.

[SubPh1](../BBB/SubPh1.lean) proves the successful placement. The
159-step blank start, 104-step writer, cyclic tag compiler and growth
proof remain valid. The fixed machine covers 57 ≤ N ≤ 16,384, and the
existing family covers every larger N. No minimality claim is needed.

## Reproduction

From the root of the 57-state revision, with the pinned Lean toolchain
and Mathlib cache available, run

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/57/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m38 python genlean.py && MACH=m38 python exportm.py)
cmp tools/sub100/bbb57.txt machine/bbb57.txt
cmp tools/sub100/bbb57.names machine/bbb57.names
python tools/sub100/test57.py
lake build
lake env lean tools/sub100/Ax57.lean
lake env lean tools/sub100/Dump57.lean > tools/sub100/lean57.dump
python tools/sub100/isocheck.py machine/bbb57.txt tools/sub100/lean57.dump V
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_57 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_57` to `pp_declars`. The simulator checks finite traces.
The Lean proof establishes the result for all N in the theorem.
