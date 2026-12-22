# A 61-state beeper

[The machine](../machine/bbb61.txt) starts in A on blank tape and beeps in Y.
The [annotated table](../machine/bbb61.pdf) lists all 122 transitions.

## Writing the initial counter

The [62-state machine](proof-62.md) already used a guest routine to
recover space after a beep. Its writer still needed a dedicated state
called `RnWf`. To eliminate that state we searched for other routes
through the existing transitions that produce a valid initial layout
on a stretch of fuel pairs. We tested candidates from blank tape as
well as on prepared tapes. The [generator](../tools/sub100/m35.py)
records the changes that worked.

The new writer starts in `Ff4` on a zero. It visits `Ea1`, which normally
finishes an append, then enters the rollback routine. The two branches
of `Wc2f` let the writer reach the counter logic while preserving the
ordinary rollback path. After 70 steps the unary counter C has five
pairs, the program counter P is empty and the head is in position to
reserve space for the first guest. The [writer proof](../BBB/SubPh1.lean)
works for any remaining budget, including zero.

Three facts make the shared transitions safe outside the writer.

- The query boundary enters `Ff4` on a one. On that input it acts
  exactly like the old destination `Xs`.
- To append a zero the guest must have made an odd number of deletions.
  At least one spent pair therefore precedes its live data. The value
  cell of that pair is one, which routes the head to the append scan.
- After appending a one, the next flag is zero whether there is another
  fuel pair or the machine has reached blank tape.

The [guest proof](../BBB/SubPh3.lean) checks the latter two facts
in `lastSpent`, `pa0` and `afterOne`. The new return path also has to
work on a rollback during a guest run and on cleanup at the end of
a round. See [SubPh2](../BBB/SubPh2.lean) and [SubPh4](../BBB/SubPh4.lean).

## Allowing the budget to jump by five

The first full round begins after 119 transitions with eight fuel
pairs. The writer takes six and uses two blank pairs on the left,
leaving a budget of two. A quiet round increases the budget by four.
A beeping round adds four or five.

Let T be the space used by the ideal computation. A positive append
cost in a halting run can only occur before the last two decrements of
a query. Those last two guests delete their seed immediately. After a
positive append cost the ideal run therefore still needs at least six
pairs for placements, including the final placement at zero. The proof
of [`beep_short`](../BBB/SubRound.lean) uses this to show that every
budget from T − 5 through T − 1 forces a beep. At least one of those
budgets must occur. Every round at or above T is quiet.

The ideal computation is unchanged. [SubTstar](../BBB/SubTstar.lean)
bounds T, and [SubTop](../BBB/SubTop.lean) proves the inequality for
61 ≤ N ≤ 16,384 using this machine. The earlier family covers larger N.
[Coq](../BBB/Coq.lean) proves `BBB.Coq.main` in the trusted definitions.
This gives an upper bound on the least threshold. Smaller machines or
other proofs remain possible.

## Reproduction

From the root of the 61-state revision, with the pinned Lean toolchain
and Mathlib cache available, run

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/61/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m35 python genlean.py && MACH=m35 python exportm.py)
cmp tools/sub100/bbb61.txt machine/bbb61.txt
cmp tools/sub100/bbb61.names machine/bbb61.names
python tools/sub100/test61.py
lake build
lake env lean tools/sub100/Ax61.lean
lake env lean tools/sub100/Dump61.lean > tools/sub100/lean61.dump
python tools/sub100/isocheck.py machine/bbb61.txt tools/sub100/lean61.dump Y
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_61 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_61` to `pp_declars`. The simulator checks finite traces.
The Lean proof establishes the result for all N in the theorem.
