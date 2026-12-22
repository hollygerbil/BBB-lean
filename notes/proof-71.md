# From 74 to 71 states

[BBB.Coq.main](../BBB/Coq.lean) proves the [trusted statement](../BBB/Spec.lean) for
every `N ≥ 71`. The [new machine](../machine/bbb71.txt) has start state A and beep state
AC. The [annotated table](../machine/bbb71.pdf) gives all 142 transitions. This single
machine suffices through `N = 2^14`. Above that the proof uses the earlier 400-state family.

## Where the states went

The old merge bound applied to the particular rows in `m23`. To change the rows, we
changed which tape layouts the machine has to produce. The search tested 73-, 72- and
71-state prototypes by simulation before formalizing the final design.

**Reuse the first committed separator.** Each query counts down a word P, running
a bitwise cyclic tag guest on every decrement. A guest that halts after r appends leaves
a zero followed by r + 1 ones in the committed region. Normally a query decrements the
outer counter C and folds the committed bits into a new P.

When C first underflows, the machine needs a very long counter for its second pass.
The key observation is that a committed zero is already available as a boundary.
The decrement that takes P to zero selects a program whose first instruction is delete.
Even the empty word gets a trailing zero. The guest starts with one data bit and halts
without appending, so it can commit even with no append space left. The initial empty P
is harmless because C is then positive. Each ordinary merge produces a positive P.

Thus, whenever the first pass reaches this changeover, the committed region starts with
the pair `00`. The machine turns that pair into the boundary `11`. Everything between the
flag and the new boundary becomes an all-ones counter of length `|C| + |P| + 3`. The
rest of the committed region becomes P. There is no need to convert the entire committed
region into a counter. See `lastProgram`, `HasSeparator` and `separator_next` in
[SubTop](../BBB/SubTop.lean), and `qeR` in [SubPh4](../BBB/SubPh4.lean).

**Use the blank tape for the flag.** A round now starts with the following pairs after
the writer finishes. A fuel pair represents space for one append.

| First pass flag | C = 6 | Boundary | End of P | Separator | Free fuel |
|---|---|---|---|---|---|
| 00 | 11 11 10 | 11 | 00 | 11 | g copies of 01 |

The flag is a blank pair on the left. It changes to `01` for the second pass.
To find a short writer, we searched backwards from a target configuration, undoing
existing transitions wherever their output matched the tape. At an unused transition
we could choose the predecessor state and direction, with the written bit fixed by the
tape. A choice had to remain consistent across repeated visits. We tested initialization
from an entirely blank tape separately. The resulting writer shares transitions with the
placement and decrement routines. The machine takes 42 steps to reach the start of
round zero, with two early beeps during startup. See `pre_round` in [SubTop](../BBB/SubTop.lean)
and `writer` in [SubPh1](../BBB/SubPh1.lean).

The resulting [m26](../tools/sub100/m26.py) has 77 raw states. Four pairs and one triple
share rows, leaving 71 states. [SubMach](../BBB/SubMach.lean) checks the compatibility
of each specified raw transition with the merged table. The phase proofs use only
specified transitions.

## Why the changed computation still works

1. **Budgets increase by two.** The new layout uses an extra pair on the left and the
   cleanup makes another pair available. The machine visits budgets 0, 2, 4, … .
   Let T be the total number of pairs consumed by the ideal round, where the halting
   behavior of every guest is known. At any budget at least T the actual round is
   quiet. For a shortfall of one or two pairs, follow the ideal run while the next
   step fits. If that step no longer fits, fewer than two pairs of ideal cost remain
   after it. The next placement must therefore be free, which only happens after a
   rollback. The current step's entire cost is then its placement, so the machine
   beeps. This argument also covers the final placement directly. See `beep_short`
   and `quiet_of` in [SubRound](../BBB/SubRound.lean). The largest even budget below T
   therefore beeps regardless of parity. The lower bound on elapsed time in `starts`
   and the two steps or more to the beep give a beep at index at least T.

2. **Six initial merges suffice.** The tighter growth estimate keeps the additive
   contribution of the old program and the two separator pairs at each merge.
   Five merges give `|P| ≥ 2^64`, enough to cover the guest encoding length `Lb N`
   for every `N ≤ 2^14`. The sixth gives `|P| ≥ BB N + 2`. The next query starts a
   second pass whose counter allows at least `2 * BB N + 7` merges. Five suffice
   to restart growth, two for each BB iteration, and two more to obtain the strict
   inequality. Conservation of space converts the length bound into
   `T > BB^[BB N] N`. See [SubChain](../BBB/SubChain.lean) and
   [SubTstar](../BBB/SubTstar.lean).

## Reproduction

From the repository root, with the pinned Lean toolchain and Python 3, regenerate
the machine and check the exported text against the raw simulator and the round model.

```sh
(
  cd tools/sub100
  MACH=m26 python genlean.py
  MACH=m26 python exportm.py
  cmp bbb71.txt ../../machine/bbb71.txt
)
python tools/sub100/test71.py
```

The blank-tape test runs for 582,050 transitions to the start of budget 52. Separate
tests compare 235 round configurations with the reference implementation, including
both passes and both outcomes. These finite tests do not reach the final beep.

```sh
lake exe cache get
lake build
lake env lean tools/sub100/Ax71.lean
lake env lean tools/sub100/Dump71.lean > /tmp/lean71.dump
cmp /tmp/lean71.dump tools/sub100/lean71.dump
python tools/sub100/isocheck.py machine/bbb71.txt /tmp/lean71.dump AC
lake env leanchecker BBB.Coq
```

See [CHECKS.md](../CHECKS.md) for the independent Rust kernel check. The theorem uses
the Lean machine directly. Python, table export and simulation are outside the proof.

## Search context and limits

The background review included [Neary and Woods on small universal machines](https://dna.hamilton.ie/assets/dw/NearyWoods-FI09.pdf),
[Aaronson on Busy Beaver](https://www.scottaaronson.com/papers/bb.pdf),
[Ligocki on beeping machines](https://www.sligocki.com/2021/03/06/beeping-busy-beaver/),
[Coq-BBB4](https://github.com/carrino/Coq-BBB4), and
[Michel on machine search](https://bbchallenge.org/~pascal.michel/adv).
For compact logical independence machines, see the
[bbchallenge overview](https://wiki.bbchallenge.org/wiki/Logical_independence),
[Yedidia and Aaronson](https://arxiv.org/abs/1605.04343),
[O'Rear's compiler](https://github.com/sorear/metamath-turing-machines),
[the ZF-380 construction](https://github.com/google-deepmind/cryptids/blob/main/artifacts/zf_380/README.md)
and [the PA machine records](https://github.com/maxilism/busy-beaver-research/blob/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/beeping-independence/pa-milestones/README.md).
The practical idea we pursued was to trade a more specific tape invariant for fewer
control states. Searches for a 70-state machine included further writer sharing,
changes in the distance between rounds and a shorter pass changeover. These bounded
searches found no working 70-state prototype. Neither the search nor the formal proof
establishes minimality.
