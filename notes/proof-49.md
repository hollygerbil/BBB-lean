# A 49-state beeper

The [table](../machine/bbb49.txt) starts in A and beeps in AU. See the
[annotated transitions](../machine/bbb49.pdf), [symbolic names](../machine/bbb49.names)
and [generator](../tools/sub100/m45.py).

## Two extra pairs save one state

Compared with the [50-state layout](proof-50.md), there are two
additional pairs `01 11` just before the phase bit. The writer uses
them to share more of the transitions for changing pass and finding
the program. The old NN state disappears. In the normal placement
routine, Z1, Z2 and Z3 now cross the delimiter and permanent zero in
three consecutive right moves.

On blank tape the [startup proof](../BBB/SubWriter.lean) reaches the
first restart marker after 144 steps. There are nine fuel pairs beside
it. A further 235 steps write the initial layout with budget three.
Startup can beep. All later visits to the writer are quiet.

The permanent part of the header has grown, and the writer shifts
left by only four cells. The restart marker shifts by eight cells
per round. In [SubTop](../BBB/SubTop.lean), `Kst g b` uses a marker
with g + 6 fuel pairs. If the final state of a round has counter C,
program width p and remaining budget f, its successor has budget
C + p + f − 1 + d, where d is 1 for a quiet round and 3 or 4 for a
beeping round. The budget still increases strictly. The earlier upper
bound still suffices to land in the final block of immediate deletions.

## Simulation

The [test](../tools/sub100/test49.py) uses the same [reference
model](../tools/sub100/guest50.py) with the extended header. It checks
11,956 individual placements and 1,060 prepared rounds. Starting from
blank, it compares all placements in the first seven rounds, with
budgets 3, 9, 15, 21, 28, 39 and 47. The eighth begins at step 49,082
with budget 56.

## Reproduction

From the root of the 49-state revision, with the pinned Lean toolchain
and Mathlib cache available, run

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/49/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m45 python genlean.py && MACH=m45 python exportm.py)
cmp tools/sub100/bbb49.txt machine/bbb49.txt
cmp tools/sub100/bbb49.names machine/bbb49.names
python tools/sub100/test49.py
lake build
lake env lean tools/sub100/Ax49.lean
lake env lean tools/sub100/Dump49.lean > tools/sub100/lean49.dump
python tools/sub100/isocheck.py machine/bbb49.txt tools/sub100/lean49.dump AU
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_49 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_49` to `pp_declars`. The simulator checks finite traces.
The Lean proof establishes the result for all N in the theorem.
