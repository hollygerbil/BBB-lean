# The 400-state beeping machine

Machine of the proof by Alon Yuval; exported by Claude (Anthropic) at the author's request.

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
