# Framework v4: design study for N0 < 150 (2026-12-03)

Written by Claude (Anthropic) under Alon Yuval's direction. Nothing here is built or proved yet.

## Where the 199 states are
DAG 124 + register chains 20 (`D false k`, `D true k`, k = 1..10) + framework 38 + writer 17
(22 − 5 merged) + beep 1 − (the 5 merges are counted in the writer).
Framework (IPTM.δ): SEL 7 (SELm g f f0 a b c), INC 4 (INCm g f f0), DNZ 12 (DNZm g, Pc1 Pd1, C1 C2 C3,
WL WLz, SK, Pc2 Pd2), return 6 (R1 R1z R1g, R2 R2z R2g), BRK 0, BRK 1, CONT 1, SEEK, W 0..3.

## How an instruction runs today (for reference)
Tape: marker, path q, selection counter 1^c, gap, register file (blocks 1^(v+1) 0, dummy first),
possibly a hole (extra 0) before one block.
1. Descend from the root to the leaf (one node state per DAG node).
2. Leaf `inc x` / `dnz x` enters the chain `D op k` (k = chain index of x). The chain reads the
   counter: with c < k ones it hits a 0 -> SEL pass (moves the hole one block left, adds a counter
   one, returns to the root, re-descends to the same leaf); with c = k -> `opStart op`.
3. INC fills the hole; DNZ deletes a one (shifting the right part) or detects zero.
4. Return R1 (result "advance", BRK 0) or R2 (DNZ zero, BRK 1) to the end mark; BRK updates the
   path (and clears the counter); W/SEEK walk to the marker; root.

## Options
| id | idea | saving (est.) | proof impact |
|---|---|---|---|
| A | **one chain for both ops**: op recorded on the tape (e.g. the end mark written one or two cells after the counter by a per-op pre-state), shared chain counting the counter, a state that reads the op mark at the end | R − 4 ≈ 6 (R = 10) | rewrite of the selection part of IPTM: tpc layout, reach_chain, pass_sel, op_prefix, all sim lemmas |
| B | **one return path**: DNZ-zero = "flip the dnz leaf's path bit (always 0, a left child) to 1, then the normal return": brk 1 q = brk 0 (q with that bit set) | ≈ 3 (R2 R2z R2g; BRK 1 stays for `brk 1` leaves of ifz) | the flip needs the head at the path end: either during the chain (before the file) or an extra walk; must be designed carefully |
| C | **bootstrap writer** (Wade): the program creates its registers on first use, the writer only writes marker + gap | ≈ 10–12 | needs "inc on a register beyond the file appends a block" in the framework (today the hole/selection cannot go past the dummy block) |
| D | more half-state merges (SELa, INCm, DNZm still have a free row) | 0–3 | needs new 1-only partner states (e.g. from a redesigned writer) |
| E | program-level: fewer registers (3 states each with K), cheaper guest | 3–30 | V3Sem / guest layers |

A + B + C ≈ 19–21 -> about 178–180. Below 150 also needs E (a smaller program).

## Recommended order
1. Prototype A + B in the C/Python simulator on top of the current table generator (tools/Export199
   style): measure the exact count and check behaviour (first beeps equal to bbb199) — no Lean.
2. If the saving is real, design the tape invariants for the new framework on paper (the analogue of
   `tpc`, `fileH`) before touching IPTM.
3. Only then C (bootstrap), which builds on the new framework.

## Detailed check of A and B (2026-12-03): both fail in the simple form
**A (one chain).** The leaf transition is the only place that knows the op, and it must jump to a
chain state that encodes k; any per-op state before the chain needs k too (2R states again). The op
must therefore be readable later from the tape. Candidates:
- the dnz leaf's path bit: dnz leaves are always left children (bit 0), but inc leaves are left
  children too (first element of a `seq`); forcing inc leaves to be right children costs a DAG node
  per occurrence;
- an op mark next to the counter: cannot be written by the leaf transition (one cell, and that cell
  is the last path bit); writing it later needs the op.
=> no saving without restructuring the tree or the tape. Open idea: put the op into the *counter
parity* written by SEL passes (the leaf re-descends on every pass) — not worked out.
**B (one return path).** brk 1 q = brk 0 (q with the dnz bit set) is true, but the bit sits left of
the counter while BRK works from the end mark leftwards: flipping it needs a walk left and back
right (2 states), and BRK 1 must stay anyway (brk 1 leaves of ifz). Marks in the gap do not give
brk-1 behaviour either (checked the brkR cases). => no saving.
**C (bootstrap).** The selection counts registers from the right end of the file, so blocks
appended at the right shift every index; a bootstrap needs a different file orientation (blocks
counted from the left / created on the left). Possible, but it is a new selection scheme.
**Conclusion.** The current framework is close to a local optimum; a real gain needs a new tape
design (orientation, op encoding) proved from scratch, or a smaller program (E). Below 150 most
likely needs E: a program of ~75–90 DAG nodes (now 124) with fewer registers.

## Profile of the 199 round (2026-12-02, tools/Nodes.lean `Prof.mainProf`)
Standalone DAG nodes of V3 parts: H 13, WRAP 9, HALT 10, START 39, SKIPM 53, APPM 67, AP 74,
MICRO 75, **RUN 90**, POW 16, GH 107, PASS 116, ROUND 123 (machine DAG 124).
=> the guest (RUN) is 73% of the DAG; POW + PASS + round glue only ~33.
Target < 150 with the current framework (38) + chains (2·regs) + writer (~17) + beep needs a DAG
of ~70-75, i.e. the guest at ~40 nodes.
Tried: G1 = one bit read per microstep with a 4-valued guest state g (dispatch by ifzD chain):
RUN 104, ROUND 137 (worse than 90 / 123). Rejected: the current guest is locally tight.
Tried: **G2 = counter-machine guest** (instructions read bit by bit from A: `0 r` = inc r,
`1 r 1^j 0` = dec r, on zero skip j bits / j = 0 halt; registers u, v, skip k, mode m with a
5-way ifzD dispatch): MICRO 92, RUN 104, ROUND 138 (worse than 90 / 123). Rejected: the mode
dispatch and the per-mode incs cost more than the halvings saved. Lesson: in this compiler a
guest that decodes its program bit by bit pays ~13 (H) + ~9 (WRAP) + dispatch; the cyclic-tag
guest is already the cheapest decoder found. Remaining idea (not measured): no decoding at all —
a FIXED universal register program (Korec-style) whose input is the code (no A, no H, no WRAP);
open problem there: fuel/events need a pc-dispatched microstep (costly) or a different beep rule.
Measured: **G3 = fixed register program with pc dispatch** (22 instructions, 8 registers, shape of
Korec's U22, unary pc consumed by an ifzD chain, `pc := j` by j incs): MICRO alone **177** nodes.
Rejected. A structured (pc-free) universal program would itself be an interpreter that decodes
its input with div/mod, i.e. the current guest again (~90).
**Conclusion (2026-12-02):** with the IP compiler/framework every guest measured is 90-105 (current
cyclic tag 90 is the best); the program floor is ~120 DAG nodes, total ~195. N0 < 150 needs a new
backend (tape design with native queue/stream operations), not a new program.
