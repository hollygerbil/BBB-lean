# A 47-state beeper

The [table](../machine/bbb47.txt) starts in A and beeps in AR.
See the [annotated table](../machine/bbb47.pdf), [state names](../machine/bbb47.names)
and [generator](../tools/sub100/m47.py).

## Removing the permanent delete

The [48-state machine](proof-48.md) ended every program with an extra
zero. The new machine uses exactly the complemented digits of the
countdown value after decrement. Read these from the high end and
rotate the cyclic program past its first zero. If there is no zero,
U reaches the left delimiter with every program flag cleared. It
restores the low flag and starts a single delete. This always empties
the initial queue. [SubRun](../BBB/SubRun.lean) covers the two cases.

On ordinary halts, the program gains r + 2 high zeros, where r is
the number of appends. A timeout normally adds one high zero. These
rules keep the decremented value unchanged. There is one exceptional
case. Starting from a full two-bit countdown with two pairs of budget,
the first append overflows with a high physical zero. Control enters
the writer. [SubTwo](../BBB/SubTwo.lean) follows all 80 steps to the
new five-bit program of value 24 with a zero seed. There is a beep
during this transition. The proof uses the subsequent beeps to bound
the time. Every remaining decrement is now a halt with no appends.

## Startup and the three markers

The writer shares its states with rollback and phase conversion. The
search for its table simulated partly specified machines and filled in
a transition only on its first use. Candidates were tested on several
widths, including the remaining tape after each restart.

An unused blank pair precedes each marker. The other fields follow
in this order.

| Field | Pairs |
| --- | --- |
| Marker | `11 11 00`, then `11 11 00 00`, then `11 11 00 10 00` |
| Counter C | C copies of `10` |
| Left delimiter | `01` |
| Program P | `1v` for each complemented digit, low bit first |
| Separator and seed | `00 11` or `00 10` |
| Remaining fuel | Copies of `01` |

A fresh round has a short initial phase and two main passes. In the
initial phase the full two-bit countdown decrements three times. With
enough fuel these are a halt with one append, a timeout and a halt with
no appends. The second program is the cyclic word `11110`.
[SubChain](../BBB/SubChain.lean) proves it never halts. The resulting
width is eight. The machine converts the width to a counter, uses one
counter pair and starts the first main pass with C = 7 and P = 3.
On blank tape the machine reaches this same configuration with a zero
seed at step 430. [SubWriter](../BBB/SubWriter.lean) and
[SubCode](../BBB/SubCode.lean) prove these statements.

In the ideal run, three more merges give widths of at least 6, 70 and
2^70. The compiler bound already applies at this width. As before, the
first main pass supplies a counter large enough to support two merges
per BB iteration in the second pass. [SubTstar](../BBB/SubTstar.lean)
proves the lower bound for the final width w through N = 400.

## Paying for a restart

Unlike the 48-state machine, the writer leaves part of the old header on
the tape. The proof carries an arbitrary list of earlier pairs to the
left of the active region. At the start of the first main pass with
budget g the sum C + width + fuel is g + 9. Converting between the two
main passes can reduce this sum by one. At the end of the last pass
the next starting budget is the remaining sum minus ten.

The key fact is that the logical values 37, 74 and 148 all give
nonhalting programs, regardless of the width. The program is
`11010` followed by a run of ones and a final zero. After the first
five commands the queue is `01`. All the extra ones are inert.
The last zero restores the initial queue `1`. Thus each of the
three values contributes an extra pair on timeout. If exhaustion
happens first, a decrement with a zero seed contributes two extra pairs.

[SubProgress](../BBB/SubProgress.lean) counts these three pairs in
advance. The width of the final countdown is at least nine, so it
passes all three values. The next budget is at least g + 1. The
argument for a late beep is then the same as for 48 states. A beeping
round supplies a beep at least as late as the next budget. For quiet
rounds [SubBudget](../BBB/SubBudget.lean) limits how far the machine
can jump. A long interval of immediate deletions forces a late beep
and all sufficiently large budgets are quiet.

## Simulation

The public table was compared with the reference semantics through
step 18,872,058 from blank tape, the start of the 1,032-bit countdown.
After the first placement at step 84 this covers 522 changes of layout
and 518 beeps. Separate tests check 17,504 placements, 640 complete
final queries and 128 runs of the writer through the initial countdown.
These are finite tests. The proof in Lean covers all rounds.

## Reproduction

Run the following from the repository root at the 47-state revision
with the pinned toolchain and Mathlib cache.

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/47/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m47 python genlean.py && MACH=m47 python exportm.py)
cmp tools/sub100/bbb47.txt machine/bbb47.txt
cmp tools/sub100/bbb47.names machine/bbb47.names
python tools/sub100/test47.py
lake build
lake env lean tools/sub100/Ax47.lean
lake env lean tools/sub100/Dump47.lean > tools/sub100/lean47.dump
python tools/sub100/isocheck.py machine/bbb47.txt tools/sub100/lean47.dump AR
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_47 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_47` to `pp_declars`.
