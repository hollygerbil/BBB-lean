# A 52-state beeper

The [table](../machine/bbb52.txt) starts in A and beeps in U. See the
[annotated transitions](../machine/bbb52.pdf), [symbolic names](../machine/bbb52.names)
and [generator](../tools/sub100/m43.py).

## Reusing a placement transition

The [previous machine](proof-53.md) cleared and restored the left
delimiter to begin a decrement. The new machine crosses the intact
delimiter in the state PlBack. PlBack reads zero during placement
and one here. That change frees the zero transition of Q1v for use
by the writer, eliminating the separate state RnWf.

The [startup proof](../BBB/SubTop.lean) reaches the beginning of
budget two at step 79. The [writer](../BBB/SubPh1.lean) then takes
110 steps to produce the following layout.

| Part | Pairs | Meaning |
| --- | --- | --- |
| W | `00` | First pass |
| C | `10` | Temporary zero |
| LB | `11` | Left delimiter |
| P | `00 01 01 01 01` | 30, low bit first |
| Z, S | `00 11` | Extra zero and right delimiter |
| Fuel | `01 01` | Two free pairs initially |

## The temporary zero

The initial countdown visits programs 29 through 0. A zero value
immediately left of the delimiter triggers the same sweep as the
ordinary change of pass. This time the flag of the zero pair is one.
It becomes part of C, and the pass flag W is still clear. The five
bits of P, two separators and the temporary pair give eight unary
counter pairs. The new P consists of the normalized records.

[SubRound](../BBB/SubRound.lean) counts zeros in C as part of the
termination argument. [SubCode](../BBB/SubCode.lean) proves that the
temporary zero can occur only as the sole counter pair.
[SubPh4](../BBB/SubPh4.lean) proves that even a failure before this
zero is consumed can restore the tape. The same cleanup routine
handles both `10` and `11`.

Four merges in the ideal run give a width of at least 2^73. The fifth
adds at least 2 BB(N) + 5 pairs when N ≤ 16,384. Three more merges
increase the width before the pass flag changes.
[SubTstar](../BBB/SubTstar.lean) uses this to bound the final width w
below by BB^[BB(N)](N). [SubWidth](../BBB/SubWidth.lean) also covers
the extra initial sweep when comparing finite and ideal runs.
Each round adds between 6 and 2w + 2^(w−1) + 4 pairs to the budget,
small enough to retain the [late beep argument](proof-55.md).
The 400-state family covers N above 16,384. There is no minimality claim.

## Simulation

The [round test](../tools/sub100/test52.py) compares 1,058 prepared
rounds with a separate queue model. On blank tape it checks every
round through budget 76. At budget 86, the initial countdown supplies
77 program bits and leaves nine free pairs after the change of counter.
The first eight high bits are ones in each of the next 512 words.
The eighth append overflows. The test compares the entire tape after
each rollback through step 4,898,765.

The [guest test](../tools/sub100/guest52.py) checks 3,510 runs,
including 399 complete cycles and 567 rollbacks. These simulations
test finite runs. The Lean theorem handles all N ≥ 52.

## Reproduction

From the root of the 52-state revision, with the pinned Lean toolchain
and Mathlib cache available, run

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/52/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m43 python genlean.py && MACH=m43 python exportm.py)
cmp tools/sub100/bbb52.txt machine/bbb52.txt
cmp tools/sub100/bbb52.names machine/bbb52.names
python tools/sub100/test52.py
python tools/sub100/guest52.py
lake build
lake env lean tools/sub100/Ax52.lean
lake env lean tools/sub100/Dump52.lean > tools/sub100/lean52.dump
python tools/sub100/isocheck.py machine/bbb52.txt tools/sub100/lean52.dump U
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_52 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_52` to `pp_declars`. The simulator checks finite traces.
The Lean proof establishes the result for all N in the theorem.
