# From 67 states to 64

The [64-state table](../machine/bbb64.txt) implements two changes to the
[unary-counter machine](proof-67.md). The first saves two states, the
second one more. The proof for large N still uses the 400-state family.

## A different guest at 65 states

Command 1 deletes. Command 0 appends if the front of the queue is 1.
The appended bit is 1 exactly when the number of past deletions is even.
That count includes earlier trips through the cyclic program.

On tape a deleted bit leaves a spent pair `01`. The records of earlier
halting programs have the form `00 (01)^(r+1)`, where r counts appends.
The new scan skips the rest of the program, then resets the output to 1
at each `00` and toggles it at each `01` until reaching the live queue.
The final separator makes all previous records irrelevant. This saves
the states that tracked parity while scanning the unread program.

Why is this language powerful enough? For a cyclic tag system whose
appendants have length at most B, expand each bit into 4B copies and two
padding zeros. A slot `0^n 1` consumes a copy and, if that copy is 1,
writes a run of n bits. Slots alternate the value written. By allowing
empty runs, two slots can write either constant run and four can write
an expanded bit. The even block length keeps the phase fixed across
blocks and wraps. The initialization writes a first block of ones,
including two padding ones that are consumed before the second block.
[SubGuest](../BBB/SubGuest.lean) proves this simulation, including the
exact append count. With k completed steps and Q the part of the queue
after its front, that count is `(k + length Q + 1) * (4B + 2)`.

## Starting a decrement at 64 states

The last normalization step clears the first cell of the boundary pair.
The decrement routine visits its second cell, clears it, and takes the
same return path used when the counter runs out. Restoring the pair to
`11` puts the head at the first program bit. This removes `D1`.
The cleanup scan exploits the fact that each separator in committed data
is followed by at least one 1. The proof carries this invariant as
`GoodRecords`, including the case of an empty list of records.

The startup reaches 11 fuel pairs after 175 transitions. The 186-step
writer uses seven pairs to initialize the round with five unary counter
pairs and P = 1. The first budget is four. Each later budget increases
by four or five. The ideal computation uses T* pairs. A budget at least
T* guarantees silence, while one to four pairs short guarantees a beep.
If a round five short stays quiet it advances by exactly four, so the
next round beeps. This is enough to force a late beep.

## Reproduction

Run the following at the 64-state revision. The simulator compares a
blank-tape run and prepared rounds with an abstract interpreter. The Lean
proof handles arbitrary budgets and is independent of the simulator.

```sh
(cd tools/sub100 && MACH=m32 python genlean.py && MACH=m32 python exportm.py)
cmp tools/sub100/bbb64.txt machine/bbb64.txt
cmp tools/sub100/bbb64.names machine/bbb64.names
python tools/sub100/test64.py
lake build
lake env lean tools/sub100/Ax64.lean
lake env lean tools/sub100/Dump64.lean > tools/sub100/lean64.dump
python tools/sub100/isocheck.py machine/bbb64.txt tools/sub100/lean64.dump AB
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_64 BBB.Coq.main > main.export
```

For nanoda use the configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_64` to `pp_declars`. See [the earlier research notes](proof-71.md)
for background. These constructions give upper bounds on the threshold.
