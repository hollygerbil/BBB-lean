# Handover and task list (updated 2026-11-30)

Read this first if you are a new session. Then `CLAUDE.md` (development log, newest entries
at the bottom), `README.md` (overview, file map, history table) and `BBB/Spec.lean` (the
trusted statement).

## State

* Proved: BBB(N) > BB^[BB N](N) for every **N ≥ 400** (`BBB/IPSmall.lean`,
  `BBB_gt_iterBB_400`, `BBBlit_gt_iterBB_400`; trusted statement `BBB.Coq.main :
  MainStatement` in `BBB/Spec.lean` / `BBB/Coq.lean`). Round program `BBB/BProg10.lean`; INIT = `IPS.INIT`.
* Standard axioms only, no `sorry`, no `native_decide`. Independent checks at 400:
  leanchecker exit 0, nanoda 11,198 declarations OK (`CHECKS.md`).
* Rule: do not change the definitions in `BBB/Spec.lean`. Only the threshold number in
  `MainStatement` (and the matching numbers in `Coq.lean`) may change.
* The repository has no git remote; commits are local only.

## How the threshold is made up (the accounting)

The beeping machine for N states = writer + body + 2 beep/back states (`Bits.topM`).
`IPSmall.G_lt_BBB a b e` needs `cIP a b e ≤ a * b ^ e` where

    cIP a b e = (a + b + e + 42)   -- writer states (looping writer, IPWrite)
              + (340 + 2)          -- body states (S.card) + topM's 2 states

and then N0 = K = a * b ^ e. Now a, b, e = 4, 10, 2: cIP = 400 ≤ 400 = K.

Granularity: K must have the form a·b^e with a + b + e + base ≤ K (base = 384 now). The next
reachable values below 400: **392 = 8·7²** (needs base ≤ 375, i.e. 9 more states saved),
384 = 3·2⁷ (base ≤ 372), 375 = 3·5³ (base ≤ 364). Changing a, b, e also requires re-running
the INIT prefix check (see "Gap" below).

Where the states come from: body = DAG nodes of the program tree (265) + register chain
states (2 per register, 26 registers) + shared framework (~29 + BRK/CONT/W/SEEK). Each DAG
node removed saves 1 state (DAG now 252 nodes); each register removed saves 2 chain states (plus writer cells
only if it changes the number of written blocks).

## The pieces added on 2026-11-30 (432 and 425)

### Looping writer (`BBB/IPWrite.lean`)
The old writer (`IPTM.writeR`) used one state per tape cell. The new one, `IPW.wrt C`
(a `Frag Q Unit` using states `Q.Wr i` and `Q.D false k`, k < 20, restricted to the finite
set `IPW.SW`), writes right to left:
1. straight part (`straight`, one state per cell): `C = Lr S0 v M 0` = the blocks of the
   INIT registers `S0 ++ [v]` (here `[b, n, 0, e]` and `a`), a spacing `0`, and a unary
   counter `1^M` (M = 11);
2. loop (`loop_iter`, `loop_all`): write two empty blocks `1 0 1 0` at the left end of the
   file, scan right to the end of the file (`reach_scan`), skip erased counter cells, erase
   one counter `1`; if ones remain walk back left (`reach_runL`, `reach_walkL`) and repeat,
   otherwise walk back in states 9-11;
3. finish (`finish`): gap of 8 zeros, path bit 1, marker 1, exit at the path bit.
The counter is consumed to zeros, so the final tape is exactly the old `Mw` tape
(`IPSmall.writer_tape`). Prototype: `tools/Boot.lean` (`lake build boot`).
IPTM's reach lemmas were generalised from exit type `Bool` to any `E` for this.

### Checked INIT prefix, smaller gap (`BBB/IPGap.lean`)
The machine needs, for each executed leaf, gap ≥ path length + chain index + 3 (`LeafOK`).
Static bound FI = 20 for INIT's leaves would need an initial gap of 19; but every nonzero
`dnz` moves the register file 2 cells right. `IPT.chk ok t F k c` runs k abstract steps,
checking each leaf against F + 2·(nonzero dnz so far) (`d2`/`stepD`/`grD` are structural
copies of `descend`/`step`/`gr`, so `chk` reduces by `rfl` even with symbolic n).
`IPTM.sim_chk` = machine run of the checked prefix; `IPT.CR_chk` = splits the prefix off a
counted run `CR`. In `IPSmall.abs_sim` (round 0): checked prefix (14 steps from F0 = 9,
6 nonzero dnz → F ≥ 21 ≥ FI) then `sim_reachC` with static FI, then the round.
The INIT registers sit at the end of the layout `IPSmall.lay` (tail `25, 9, 0, 23, 17, 10`),
chosen by `tools/GapScan.lean` (exe `gapscan`: `gapscan a b e 23,17,9,0,10` searches tail
orders, `gapscan a b e x trace` prints the first steps with their needs).
**If a, b, e change**: run `gapscan a b e x trace`, find the first step after which
9 + 2·cnt ≥ 20, and update `p13` (path after the prefix), the step count (14) and the
count (6) in `IPSmall` (`pre_map`, `pre_chk`, `abs_sim`).

### Smaller round program (`BBB/BProg8.lean`)
Copy of `BProg5` (which stays, older files use it) with a smaller `STEP`: one tape move
`LEFT` plus a conditional `SWAP` of L and R (`MOVE`), `divmodN` (nop instead of `skip`),
no redundant `clr L` after `half`, `PRE` computing 2q + a - 1 with one op less (needs
q ≠ 0, which `sem_STEP` has). 276 → 265 DAG nodes. `IPSmall` uses `BP8.ROUND`
(`ok_ROUND8`, `sem_ROUND8`). Measurement tool: `tools/Nodes.lean` (`lake build nodes`):
`roundWith step` rebuilds the round with a different STEP, `mainWith` the whole tree;
`nodesAux (mainWith st) []` counts distinct DAG nodes.

## Tasks

### Lowering N0 further (next target 392 = 8·7²: save 9 states)
- [x] DONE (BProg9, N0 = 405): consume `q` and `a` in `PRE` with `mv` instead of
      `add` (then drop `clr rq` in `DEC` and `clr ra` in `LEFT`): 265 → 256 DAG nodes, enough
      for K = 405 = 5·3⁴ (overhead ≈ 402). Variants `PRE2`, `DEC2`, `LEFT2` in
      `tools/Nodes.lean`. To prove: new `BProg9` (copy of BProg8), adapt `sem_PRE`, `sem_DEC`,
      `sem_LEFT`, `StepClear` (q, a are now 0 after PRE), `sem_STEP`; then IPSmall with
      a, b, e = 5, 3, 4 (rerun `gapscan 5 3 4 x trace` for the prefix).
- [x] DONE (BProg10, N0 = 400): `tmp` replaced by `dq` (register 23 is now a phantom at the
      front of the layout, never used: keeps the writer's 22 leading zero blocks), FT flag by
      `mv tc prev; ifzD tc SK (inc f)`. NOTE: `IPSmall.Sx` lists the chain states explicitly
      (`List.range 25`): adjust it when the largest chain index changes.
- [ ] `FT` (now 25 nodes) looks large for what it does (flag = [x ≠ prev], prev := x).
      Note: the flag must be exactly 0 or 1 (the round end does one `dnz f`).
- [ ] Fewer registers (2 chain states each): merge scratch registers with disjoint lifetimes.
- [ ] Beep states (1 state): a top level of our own with a single beep state.
- [ ] Bigger, semantic changes (need new Gh.lean math): simpler code enumeration
      (e.g. m < 2^(c·k)), cheaper digit decoding.

- Measured on BProg10 but NOT done (2026-11-30, the user chose to stop at 400): UPD with `mv`
      (−1 node), FT without `clr ph` (−1; ph is 0 after the first BODY), one beep state instead
      of two (−1), writer with 3 blocks per round (−1). Together ≈ 4, short of the 7 (396) / 9
      (392) needed. A real step down likely needs a different machine enumeration (e.g. base a
      power of 2 so digit decoding is repeated `half`), which changes the math in `Gh.lean`
      (garbage codes must not exceed BB(k)).

### After every new N0
- [ ] Update the threshold in `Spec.lean` / `Coq.lean` (number only), `README.md` (title,
      history table, file map), `AUDIT.md`, `CLAUDE.md`, `VIDEO_BRIEF.md` (note at top),
      this file. (`notes/ip-backend.md` still describes the state at 468.)
- [ ] `lake build`, `#print axioms BBB.Coq.main`, `grep -rn sorry BBB/`.
- [ ] Rerun the independent checks (commands in `CHECKS.md`; nanoda takes ~2 min) and
      update `CHECKS.md`.

## Where things are

| file | content |
|---|---|
| `BBB/Spec.lean`, `BBB/Coq.lean` | trusted statement, its proof `Coq.main` |
| `BBB/IPT.lean` | abstract tree machine, `compile = comp ∘ desugar ∘ rassoc`, `compile_correct'` |
| `BBB/IPTC.lean` | counted, localised runs `CR`, `compile_correctC` |
| `BBB/IPTM.lean` | the Turing machine `mach P`, tape lemmas, `sim_reach(C)`, `restrict` |
| `BBB/IPGap.lean` | checked prefix `chk`, `CR_chk`, `sim_chk` |
| `BBB/IPWrite.lean` | looping writer `wrt`, `writer_runs`, states `SW`, `card_SW` |
| `BBB/BProg10.lean` | the round program (current; BProg9/8/5 = older) |
| `BBB/IPSmall.lean` | concrete tree `mainT`, DAG table, kernel checks, state set (340), rounds, final theorem |
| `tools/Nodes.lean`, `tools/GapScan.lean`, `tools/Boot.lean`, `tools/IPSim.lean` | measurement / prototypes (not part of the proof) |

## Pitfalls

* `IPT.descend` is defined by well-founded recursion, so `decide`/`rfl` get stuck on it; use
  `simp [IPT.descend]` or the structural copy `IPT.d2` (`d2_eq`).
* Never run `St.sem` on function registers in compiled code (exponential); the test driver
  uses the array interpreter `semA`.
* `set x := e` also rewrites earlier hypotheses; prefer explicit expressions.
* State kernel checks on `P.tbl` / `P.root` directly (`den_main`).
* The kernel checks in `IPSmall` take about two minutes; a full `lake build` ~10 min.
* In `IPWrite`, `Reach` is `BL.Reach` (a def, not a structure): dot notation like
  `r.cast_end` fails; write `IPTM.Reach.cast_end r …`. Use `Reach.trans'` (with tape and
  position equalities) to chain steps; `stepX` does one step on a list tape.
* Local register notations (`rm`, `rq`, …) in `BProg*` files clash with binder names: don't
  name a parameter `rm`.
* Python on this machine needs `python -X utf8` for the Lean sources.
