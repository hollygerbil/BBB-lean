# From 68 states to 67

The [67-state machine](../machine/bbb67.txt) uses a unary counter C.
It stores one `11` pair per remaining merge. The program counter P is
still binary and the [one-bit guest language](proof-68.md) stays the same.
The proof works with this single machine through N = 16,384 and uses the
existing family of machines for larger N.

## Why unary works

The machine keeps C immediately to the left of P, separated by a pair
`11`. At the end of a query, if C is nonempty, the last counter pair
becomes the new boundary. The old boundary becomes one more low bit of
P. This removes the separate state `Xf` used for a binary borrow.

If P had length n, the new P consists of n + 3 ones followed by the
bits committed by halting programs in the query. The machine therefore
recovers every unit it spends on the counter. The invariant `Unary` in
[SubCode](../BBB/SubCode.lean) ensures all counter pairs have the same
value. The three paths for query end are `qeM`, `qeR` and `qeQ` in
[SubPh4](../BBB/SubPh4.lean).

The challenge is that a second pass with a unary counter needs enough
physical cells for *every* merge it will perform. Here is how
[SubTstar](../BBB/SubTstar.lean) proves that it gets them.

1. The initial tape has five counter pairs and a one-bit P with value 1.
   The first four merges yield program lengths at least 4, 11, 512 and
   `2^128`. This covers the program length bound for the guests that
   simulate all machines through 16,384 states.
2. The simulation gives a halting program with at least twice the
   simulated runtime in appends. The factor of two comes from the
   intermediate cyclic tag simulation, as proved in `G_of_CTS` and
   `dom` in [SubGuest](../BBB/SubGuest.lean). The fifth merge therefore
   increases the length of P by at least `2 * BB N + 5`.
3. When C runs out for the first time, the machine turns P and adjacent
   pairs into a new unary counter. The first committed separator becomes
   the boundary. The counter has at least `2 * BB N + 12` pairs.
4. Five merges suffice to start growth again, even from an empty P.
   Each BB iteration takes two more merges. At least seven counter
   pairs remain after all `BB N` iterations. The initial C and P took six
   pairs. Conservation of space therefore gives a strict inequality for
   the ideal fuel consumption T.

## Starting and resetting the machine

The search worked backward from the required initial tape layout. The
first writer that produced five counter pairs and one program bit needed
an existing strip of fuel. A search over pairs of transition changes
found a way to reach that strip from a blank tape. The successful
prototype was tested before adapting the proof.

The [generator](../tools/sub100/m30.py) uses the rollback and cleanup
states in the writer. The machine starts in `A` (`Ff4`). After 107 steps
on a blank tape it reaches its first complete round with nine fuel
pairs. The writer takes 82 steps to prepare the first placement, leaving
a budget of two pairs. See `pre_round` in [SubTop](../BBB/SubTop.lean)
and `writer` in [SubPh1](../BBB/SubPh1.lean).

The next budget increases by four or five pairs. A placement failure
visits the beep state `AC`. The proof that shortfalls of one through six
pairs force a beep still applies. In particular, some round starts with
a budget between T − 5 and T − 1 and beeps after time T. Every budget
at least T is quiet. This proves a finite set of beeps with a late
enough last element.

## Reproduction

From the repository root with Python 3, run

```sh
python tools/sub100/test67.py
(
  cd tools/sub100
  MACH=m30 python exportm.py
  cmp bbb67.txt ../../machine/bbb67.txt
  cmp bbb67.names ../../machine/bbb67.names
  MACH=m30 python genlean.py
)
```

The [simulator](../tools/sub100/test67.py) checks the raw transitions
against the export and compares the machine with a separate queue and
counter model. It runs 677,049 transitions from blank through the end
of budget 82. It also tests 1,058 prepared rounds over 8,012,466 steps,
including 887 beeping and 171 quiet outcomes. The tests cover both passes.
The last beep is established by the proof and lies beyond these traces.

With the pinned Lean toolchain and Mathlib dependencies installed, run

```sh
lake build
lake env lean tools/sub100/Ax67.lean
lake env lean tools/sub100/Dump67.lean > /tmp/lean67.dump
cmp /tmp/lean67.dump tools/sub100/lean67.dump
python tools/sub100/isocheck.py machine/bbb67.txt /tmp/lean67.dump AC
lake env leanchecker BBB.Coq
```

See [CHECKS.md](../CHECKS.md) for the Rust kernel check. Only the threshold
changed in [Spec](../BBB/Spec.lean). The theorem uses the Lean machine
directly and has no dependency on the search or simulation software.

## Limits of the search

The 66-state experiments included reusing the transition that starts
decrement and changing the encoding of the pass flag. Some variants
worked on prepared tapes but lacked a working writer from blank. The
searches were bounded. The proof gives an upper bound of 67 on the
smallest sufficient threshold.
