# A 46-state machine that shifts the starting point

The [table](../machine/bbb46.txt) starts in A and beeps in AP. The
[annotated table](../machine/bbb46.pdf) also gives the names used in
the [source](../tools/sub100/m_46.py). This construction was developed
with Codex. The theorem is `BBB.Coq.main`.

## Using the complement twice

At state O the head is on the first flag of P. The tape from left to
right has the following form, with zeros elsewhere.

```text
marker    (10)^C   01   (1p₀) (1p₁) … (1pₙ₋₁)   00   1x   (01)^F
```

The marker is 01111011, 01110111 or 01110011. The program is low bit
first. For a positive budget f, x is one if f ≥ 2 and F = max(0, f − 2).

For a positive program value, the borrow runs over all low zeros and
the first one, **leaving them alone**. AW and AX complement all the
higher bits. The result is exactly the complement of the predecessor.
The cyclic guest starts after the first zero seen from the high end.
If there is no zero the machine executes a single delete. The rest
of the guest computation follows the [47-state design](proof-47.md).

When the queue empties, AU raises the flag of the next pair on the
way to D. If the value there is zero, D visits y to beep and replace
the missing pair. D, A, Q and BN prepare the new boundary and seed.
H and HD convert a record of r appends and the old separator to r + 2
new high zeros. J through M complement the command word again, restoring
the digits and their flags. With a zero seed all appends are inert and
the first delete always gives another beep.

On timeout the recovery sweep restores the fuel and uses the same
placement path to add a single high zero. The procedure works even if
the top command is zero. This removes the exceptional program and the
invariant about the top bit formerly required for recovery.

## Three passes starting on one unary pair

The first pass of each round starts with C = 1 and P = 3. When P reaches
zero a positive C decreases by one and P becomes all ones with one more
digit. If C is zero at the end of the first or second pass, a conversion
and an immediate merge give C = n and P = 3 in the next pass. This
costs two pairs and beeps if the remaining budget is at most two. The
third pass resets the tape for the next round.

Write Φ = C + n. The sum Φ + f never decreases. Each successful record
or conversion transfers fuel to Φ and each timeout increases Φ. At the
end of the third pass, the marker moves one cell to the left and the
new budget is Φ + f − 1. Since Φ starts at three, a round beginning
with g pairs guarantees at least g + 2 in the next round.

A beeping round ends with f = 1. At the last beep a marked cell lies
at least Φ places left of the head. Thus the time of that beep is at
least the budget of the next round. Quiet rounds use the comparison
in [SubWidth](../BBB/SubWidth.lean). With three passes the ideal search
can still have unary pairs when the finite one promotes to the last
pass. The lemma `advance` uses them up before comparing the incoming
widths. Each extra merge strictly increases the ideal width.

[SubTstar](../BBB/SubTstar.lean) bounds the final ideal query from
below. [SubTop](../BBB/SubTop.lean) proves that a sufficiently late
beep occurs, that beeps are finite, and that the result holds for
all N ≥ 46 using the earlier family above 400.

## Simulation

The first placement from blank tape is at step 92. The simulator
followed the first pass through step 18,875,870. There were 516 moves
between abstract layouts and 515 beeps after the initial placement.
The second pass then had C = 1031, P = 3 and one fuel pair.

There were also 32,096 tests of individual moves from prepared tapes
and 640 complete last countdowns through restart. These checks are
finite and separate from the Lean proof.

## Reproduction

Run the following from the repository root at the 46-state revision
with the pinned toolchain and Mathlib cache.

```sh
git show 1e4d935:BBB/Spec.lean | sed 's/74/46/g' | cmp - BBB/Spec.lean
(cd tools/sub100 && MACH=m_46 python genlean.py && MACH=m_46 python exportm.py)
cmp tools/sub100/bbb46.txt machine/bbb46.txt
cmp tools/sub100/bbb46.names machine/bbb46.names
python tools/sub100/test46.py
lake build
lake env lean tools/sub100/Ax46.lean
lake env lean tools/sub100/Dump46.lean > tools/sub100/lean46.dump
python tools/sub100/isocheck.py machine/bbb46.txt tools/sub100/lean46.dump AP
lake env leanchecker BBB.Coq
lake env leanexport BBB.Coq -- BBB.Coq.main_46 BBB.Coq.main > main.export
```

Use the nanoda configuration in [CHECKS.md](../CHECKS.md), adding
`BBB.Coq.main_46` to `pp_declars`.
