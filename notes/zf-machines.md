# How the small ZF machines are built (research notes, 2026-11-29)

Sources: bbchallenge wiki "Logical independence"; sorear/metamath-turing-machines and
CatsAreFluffy/metamath-turing-machines (NQL compiler, `framework.py`, `zf2.nql`);
codeberg ajwade/turing_machine_explorer (`TMBuilder.py`, `zf2.py`, Andrew J. Wade).

Record line (wiki): 7910 (Yedidia-Aaronson 2016, Laconic) -> 1919 (O'Rear, NQL) -> 748
(O'Rear) -> 745 (Riebel 2023) -> 643, 636 (Ridenour 2024) -> 588, 549, 432 (Wade 2025).
None of them is formally verified.

## Architecture (NQL / Wade's TMBuilder)

Tape: `[IP] [zeros] [register file]`. Registers are unary blocks; the register to act on
is chosen by a chain of per-register states (about 3 states per register).

* The program is a binary tree of `cons` pairs whose leaves are register operations
  (`inc r`, `decnz r`) or control leaves (`break k`, `continue k`).
* **The instruction pointer lives on the tape**, as the bits of a path in that tree.
* **One TM state per tree node**: it reads one IP bit and goes to the left or right child.
  At a leaf the machine jumps into the shared *framework* (~68 states), which walks to the
  register file, performs the operation, walks back, advances the IP (`break`: binary
  increment along the path, `continue`: restart a loop), and returns to the root.
* Identical subtrees are merged (memoised subroutines, common subsequences, BDD-style),
  so the tree is a DAG. A macro used twice with the same arguments costs nothing extra.
* Cost: framework ~68 + ~3 per register + one state per distinct DAG node.
  Wade's `zf2.py` reports framework 68, decision DAG 324, total 392.

Further tricks: a 6-state bootstrap creates the 18 registers; peephole removal of no-op
transitions (636 -> 588); moving no-ops so that more subtrees coincide (588 -> 549).

## What this means for the BBB beeper

Our current backend inlines every operation (p + 6 ... p + 15 states, p = block position),
so the round program costs 3945 states for about 224 primitive register operations.
In the IP/DAG model the same program would cost about one state per operation:

    framework ~70 + registers 26 x 3 ~ 80 + DAG ~ 230 + writer/beep ~ 30   =>   N0 ~ 400-500

(estimate, not measured), against 4312 now.
