# The beeping machines

Machines of the proofs by Alon Yuval; exported by Claude (Anthropic) at the author's request.

## The 84-state machine (`bbb84.*`)

`bbb84.txt` is the beeping Turing machine of the N0 = 84 theorem (`BBB.Sub.BBB_gt_iterBB_84`,
used for 84 ≤ N ≤ 2^14), on one line in the bbchallenge standard text format.

- 84 states, named A, B, …, Z, AA, … (bijective base 26); the last one is `CF`. `A` is the
  start state. Each state is `<write><move><next>` for read 0, then for read 1; states are
  separated by `_`. There are no halting transitions: the machine never halts.
- **Beep state: `AN`** (0-based index 39). The machine beeps at every step at which it is in
  `AN`; it is visited only in rounds that run out of space.
- `bbb84.names` gives, for every state, the states of the 100-state raw machine
  (`tools/sub100/m11.py`) that were merged into it; `bbb84.pdf` is the annotated table with a
  short description of how the machine works.
- The table is checked against the Lean machine `BBB.Sub.Mm` (the machine of the proof):

      lake env lean tools/sub100/Dump84.lean > tools/sub100/lean84.dump   # dump Mm.δ from Lean
      cd tools/sub100 && python isocheck.py ../../machine/bbb84.txt lean84.dump AN

  `isocheck.py` finds the two tables isomorphic (all 168 transitions, beep state ↦ `AN`).
  The PDF is made by `tools/machine_pdf84.py`.
- The last beep comes after more than BB^[BB N] N steps for every N ≤ 2^14.

## The 400-state machine (`bbb400.txt`)

`bbb400.txt` is the beeping Turing machine of the N0 = 400 theorem
(`BBB.BBB_gt_iterBB_400`), on one line in the bbchallenge standard text format.

- States are named A, B, …, Z, AA, AB, … (bijective base 26). There are 400 states,
  so the last one is `OJ`. `A` is the start state.
- Each state takes 6 characters plus its name: `<write><move><next>` for read 0, then the
  same for read 1. States are separated by `_`. There are no halting transitions (`---`):
  the machine never halts.
- **Beep state: `OI`** (0-based index 398). The machine beeps at every step at which it is
  in `OI`. `OJ` (index 399) is the "back" state, which returns to the body after a beep.
- Order of states: the writer (58 states, `A` … `BF`), the body (340 states, `IPS.Sx`), then
  `OI` and `OJ`.

This is the machine `topM (Wtr 0 4 10 2) Body` from `BBB/IPSmall.lean` for N = 400 (n = 0),
with no padding (58 + 340 + 2 = 400). It is produced by `tools/Export.lean`:

    lake build export
    .lake/build/bin/export > machine/bbb400.txt     # the table
    .lake/build/bin/export sim 200000000            # simulate, list beep times

The exporter reads the same transition functions that the proof uses (`IPW.δW`, `IPTM.δ`,
and `Rounds.topM`'s glue: the writer exits to `CONT 1`, a body exit `false` goes back to
`CONT 1`, `true` goes to the beep state). The exporter itself is not verified in Lean.
It checks that the state numbering is a bijection and that every transition target is in range.

Expected behaviour: the first beep comes very late. In a simulation of 2·10⁸ steps there was
no beep, consistent with the slow rounds.
