# From 71 states to 68

The [68-state machine](../machine/bbb68.txt) starts in `A` on a blank tape and
beeps in `AC`. Its Lean definition is `BBB.Sub.Mm` on `Fin 68`.
[SubTop](../BBB/SubTop.lean) combines this one machine for `68 ≤ N ≤ 2^14`
with the existing family for larger N. The only change in the trusted
[specification](../BBB/Spec.lean) is the threshold.

The three reductions build on the [71-state design](proof-71.md), which also
lists background sources. Each new machine was simulated before its Lean proof
was adapted. The searches give no lower bound on the minimum possible threshold.

## 70 states by sharing scans

In [m27](../tools/sub100/m27.py), the program scan also carries the borrow
through the binary counter C. If the first pass runs out of counter bits,
the head continues left and writes the second-pass flag on a fresh pair.
This turns the old flag into one more counter bit. A committed separator
already on the tape becomes the new boundary.

The machine also reuses the rollback scan for the final part of cleanup.
Both jobs restore fuel by converting each pair to `01` until they reach
`00`. The preceding value distinguishes the separator of a guest run from
the blank region at the far left. The machine starts in this same routine.

Cleanup changes the budget by different amounts depending on which pass
failed. The proof in [SubTop](../BBB/SubTop.lean) only needs that the
increase lies between three and five pairs. A quiet round adds four pairs.
The first complete round starts with one free pair.

## 69 states by changing the guest language

The queue starts with a single 1. The program repeats cyclically. Each bit
specifies one command.

| Bit | Effect |
| --- | --- |
| 1 | Remove the front bit. Halt if the queue is now empty. |
| 0 | If the front bit is 1, append the parity bit described below. Otherwise do nothing. |

The parity bit is 1 when the rest of the program, up to its right end, contains
an even number of ones. For example, `010` appends 0, removes the original 1,
skips the final append because the front is 0, then wraps and halts at the next
delete. It used one append.

The machine already has to cross the unread suffix to reach the queue.
Computing parity on that walk lets it dispense with a separate state
for reading an append argument. [m28](../tools/sub100/m28.py) implements
the shared scans. [parity_search.py](../tools/sub100/parity_search.py)
synthesizes candidate tables from short examples. In this restricted model,
each transition keeps the symbol and moves right. The same states can serve
the guest, the wrap and the two kinds of query end. The solver finds a
nine-state table and rejects eight states for those constraints.

### Why this can still simulate Turing machines

[SubGuest](../BBB/SubGuest.lean) proves the simulation, including startup,
wrap and halting. A slot `0^n 1` examines a single front bit. If the bit is
1, the slot emits a run of n equal bits before deleting the front. Consecutive
slots have opposite output bits. Two slots can therefore emit a run of either
value by choosing one length to be zero.

For a cyclic tag system whose appendants have length at most B, expand a bit
into 4B copies of itself followed by two zeros. Four slots write one expanded
bit, so 4B slots can handle the full appendant. The trailing zeros absorb the
extra operations at boundaries, including the initialization sequence on wrap.
`Parity.halts_of_G` proves the simulation. The theorem `dom` connects it to
the existing Turing machine encoding and bounds the program length using
`Lb69 k = (4 * nS k + 1) * (32 * nS k + 4)^2`.

### Growth and the late beep

Programs are selected by decrementing the little-endian program counter P.
The guest gets the bits above the borrow stop followed by a zero. A halting
run commits a separator, the initial bit and one pair per append. An overflow
rolls the run back, allowing the next placement to reuse its two reserved pairs.

After each query, a successful decrement of C merges the accumulated space
into P. When the first pass exhausts C, the machine can rely on having a
separator. Each ordinary merge gives P low bits `11`. Counting down from
three to two selects a guest whose first command deletes the only queue bit,
so it commits even with no append fuel. The invariant `HasSeparator` carries
this fact to the end of the query.

[SubChain](../BBB/SubChain.lean) counts the pairs in C, P, committed runs,
any reusable placement and the spare pair for changing passes. In the ideal
computation, the increase in this total equals the fuel consumed. The initial
counter is binary 110. [SubTstar](../BBB/SubTstar.lean) proves that five
merges give at least `2^128` program bits, enough for the encoding bound
through N = 16,384. The sixth gives at least `BB N + 2` bits. These supply
a second counter large enough for two merges per BB iteration plus the
initial and final growth. The total ideal consumption T exceeds
`BB^[BB N] N`.

A failed placement visits the beep state. [SubRound](../BBB/SubRound.lean)
proves that every budget at least T is quiet and any shortfall from one to
six pairs forces a beep. The latter proof uses the final few program values.
At P = 3 and 6 the first command deletes. At P = 1, 2 and 4 the program is
all zeros. Only P = 5 can halt with a positive append count there, and it
uses exactly one. Since budgets grow by at most five, some round starts
between T − 5 and T − 1. The time already spent and the writer steps put a
beep past T. Later, every round is quiet.

## 68 states by sharing the writer

A backward search from the desired tape layout found a way to remove the
extra writer state. [m29](../tools/sub100/m29.py) changes three transitions.
On pair `10` the rollback routine can clear the marker, revisit the value
cell and restore the pair as fuel. This detour is also useful when writing
the initial counter. From a blank tape the machine reaches the first round
boundary after 41 steps. The writer then takes 52 steps to reach placement.
See `pre_round` in SubTop and `writer` in [SubPh1](../BBB/SubPh1.lean).

The [state names](../machine/bbb68.names) identify the single merge of
`Dv`, `Ef` and `Xs`. The Lean proof uses only defined transitions of the
70-state raw machine and checks their images in the 68-state table.

## Reproduction

From the repository root, the simulator and generators need Python 3.
The optional scan search also uses the `python-sat` package.

```sh
python tools/sub100/test68.py
python tools/sub100/parity_search.py
(
  cd tools/sub100
  MACH=m29 python exportm.py
  cmp bbb68.txt ../../machine/bbb68.txt
  cmp bbb68.names ../../machine/bbb68.names
  MACH=m29 python genlean.py
)
```

The simulator compares each transition with the exported table. On the blank
tape it checks the round boundaries through budget 82 in 895,421 steps.
It also compares the machine with an independent queue and counter model on
1,058 prepared rounds, including 888 beeping and 170 quiet outcomes. Those
rounds take 8,591,386 steps in total. The final beep is far beyond the tests.

With the pinned Lean toolchain and Mathlib dependencies installed, run

```sh
lake build
lake env lean tools/sub100/Ax68.lean
lake env lean tools/sub100/Dump68.lean > /tmp/lean68.dump
cmp /tmp/lean68.dump tools/sub100/lean68.dump
python tools/sub100/isocheck.py machine/bbb68.txt /tmp/lean68.dump AC
lake env leanchecker BBB.Coq
```

See [CHECKS.md](../CHECKS.md) for the independent Rust kernel check.
The theorem uses the Lean transition table directly. Python, the SAT
solver and the exported files are outside its trusted base.
