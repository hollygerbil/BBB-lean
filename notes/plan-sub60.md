# Below 60 (user goal 2026-12-20: "below 60 at least, one day 40")

Written by Claude under Alon Yuval's direction, 2026-12-20. Read first: notes/dead-ends.md,
notes/design-v12.md (sections 7 and 10: what 50 would need), notes/plan-new-arch.md (2026-12-13 study),
notes/redesign-2026-12-14.md. This file adds the checks of 2026-12-20 and an honest budget.

## 1. Budget (raw counts of the 74's design m23, merge ratio ~0.81)
| part | today (raw) | needed for ~58 merged (~72 raw) | needed for 40 (~48 raw) |
|---|---|---|---|
| interpreter (microstep + wrap) | ~38 | <= 22 | <= 14 |
| enumeration (placement, normalise, dec P, rollback) | 16 | <= 12 | <= 8 |
| iteration (query end, rename, C bits, quiet end) | ~18 | <= 15 | <= 10 |
| reset (F-walk, round end) + writer + beep | ~19 | <= 13 | <= 8 |
Every part is required by the proof (section 2), so every row must shrink at once.
- 40 needs a sandboxed, fuel-aware universal engine in ~14 states. The smallest known STANDARD
  2-symbol universal machine is Neary-Woods U(15,2) (no sandbox, no fuel/halt hooks, free input
  encoding). So 40 would need a better universal engine than the published record, plus the rest
  of the machine in ~34 raw states. Not reachable with any known technique.
- Below 60 needs the interpreter at ~22 raw (Neary level plus hooks) AND cuts everywhere else.
  No concrete design for a 22-state interpreter exists (design-v12 section 10 said the same at 84).

## 2. Why every part is required (new checks today, plus the old ones)
- **Restarts are essential.** A design that runs one pass and then ends (halts, or loops in a
  detectable final phase) has its last beep before a halting computation of an (m+1)-state machine,
  so it is <= BB(m+1) < F(73). The Sigma-2 power needs a machine that never knows its last beep was
  the last one: an endless series of rounds with growing budgets (or an endless dovetail).
- **Monotone dovetail instead of rounds (new idea, rejected).** The ideal run is monotone (sums of
  runtimes; more halting information only makes x larger), so a dovetail of ALL runs with "beep when
  a guest halts" would need no rollback, no rounds and no F-walk: every x_i(t) converges upward and
  beeps are finite. But a dovetail keeps many live guest queues on one tape (interleaving or
  shifting loops), and restart-dovetailing with a time bound per program IS today's round design.
  The global fuel + "beep on placement failure" is the cheapest form known. ~0 or worse.
- **The host must count the iterations (new proof sketch; closes design-v12 10(c)).** Any host step
  of the form "x_{i+1} = contributions of all halting programs shorter than x_i" grows forever,
  because some program (independent of any counter in its input) contributes more than x_i once x_i
  passes a constant. So the guest cannot stop the growth; only a host-level counter can, and its
  start value must come from an earlier pass (~BB(73) iterations are needed: rename). Moving C, the
  flag or the rename into guest code is impossible, not just expensive.
- **Nested oracle calls instead of pass 2 (new idea, rejected).** A guest command CALL that runs the
  current data as an inner program with nested rollback works semantically (the fuel threshold
  argument C2/C3 carries over), so a short oracle program could replace the rename/pass 2. But the
  inner region sits inside the outer data (dead cells there collide with fuel = dead = 01, the
  pair-type budget again), and the outer must resume mid-microstep: estimated +10..15 raw for CALL
  against -8..10 for rename + flag + quiet end. ~0 or worse.
- **Queue that drifts toward the program (new layout, rejected).** Layout [P][fuel][data][dead]
  [committed] with appends on the left and deletes on the right puts the append point on the walk
  back (the x carry merges into the walk back), but committed then lies to the right of the fuel,
  so the query-end merge of P and committed needs the fuel moved: a transport loop. Same wall as
  "program beyond the fuel" (redesign-2026-12-14 section 5).

## 3. What is left (honest)
- No route to below 60 is known. Three sessions (2026-12-12, 12-13, 12-14) and today checked ~35
  ideas; all are ~0 or blocked by the in-place queue and the 4-pair-type budget.
- The only open line that could reach the 50s: a new guest whose programs are arbitrary bit strings,
  garbage-safe (every endless run drifts right without bound and never leaves its region), and run
  by a Neary-style engine in ~20 states. It needs a new dominance chain in Lean (days). No candidate
  guest yet; small UTMs fail the sandbox (checked by simulation 2026-12-06).
- Realistic smaller gains: the raw search on the 74 (GUI; clique 72-73 reached, merge still 74);
  the 1-bit guest (merge bound 70, universality open: notes/g1-guest.md); phase SAT synthesis
  (design-v12 section 8.1, est. 3-8 on the 84, partly taken by search since).

## 4. Guest research (2026-12-20, user: "start the research")
Question: is there a guest (programs = arbitrary bit strings, every endless run drifts right without
bound, universal with exponential slack, quick-halting majority for D2) whose engine fits ~20 states?

### 4.1 Information flow of any in-place queue guest (why the microstep costs ~30)
Positions: program cursor P, data front F, data end E (queue drifts toward the fuel, so dead cells and
all earlier runs' remains lie on the F side). Every step needs program information at F (delete or
test) and, for a universal guest, program-chosen content at E (otherwise the dead end "no append-0" /
"two command cases"). Cost of a carry walk ~ cases x region kinds crossed x 2 (pairs).
- P on the F side (the 74): P->F carries the command (3 cases: d, a0, a1) over two region kinds
  (P-rest/Z/S, committed/dead) = 12; F->E carries x over the data = 4; E->P one case over ~3 kinds
  = 6-8; plus cursor read ~4, front ops ~3-4, end ops ~3, wrap ~3-4: about 33-38. The 74 has ~38 raw
  (microstep + wrap): it sits at this floor.
- P on the E side (beyond the fuel): P->F still crosses two kinds (fuel, data), and the query-end
  merge then needs a transport loop (committed is on the far side). No gain.
- Always-delete guests (cyclic tag with productions, tag systems): nothing to carry to F, but the
  front bit must go back to P (2 cases on the walk back) and every production bit goes P->E over all
  regions (2 cases x 3 kinds): about 35. Not better than BCT.
So within pairs, no queue guest gets the engine much below ~30; only uniform (1-state) regions
or fewer carried cases would, and both are blocked by the 4-pair-type budget.

### 4.2 Guest families checked (old and new)
| family | verdict |
|---|---|
| BCT (today) | at the floor above (~34-38) |
| cyclic tag / tag with program productions | ~35 (4.1) |
| bi-tag, Neary U(15,2) engine | 15 states without hooks; fixed input format (P strings are not valid programs), leaves the sandbox (simulated 2026-12-06) |
| zigzag / forced-sweep UTM | ~44 vs the 44 it replaces (2026-12-13) |
| fixed universal tag / cyclic tag system in the states | productions too large |
| 1-bit guest G1 | merge bound 70; universality blocked on 7 routes (notes/g1-guest.md) |
| no append-0 | bound 67, not universal |
| CA (rule 110, weakly universal (6,2)) | needs periodic backgrounds; not usable |
| counter / register / Fractran / Collatz-like | no drift: needs a time fuel, jumps or residues; IP-framework size (DAG ~120) |
| stack guests | one stack is not universal; two stacks = TM guest (90-130) |
| data-as-program (self-reading) | bounded or Kolakoski-like, universality unknown |
| oracle-capable guest (nested CALL) | ~0 or worse (section 2) |

### 4.3 Encodings with mixed widths
encmodel.py assumes one width for all item types. Conversions in place (normalise, dec, rename,
delete, BK, ...) link every non-fuel type into one class (checked with the walk table: classes
{W0, W1}, {all P/C/Z/S/RS/DE/D types}, {F}, {E}). So mixed widths can only change the fuel (per-cell
fuel = I4, ~0) and the W marker. No new space.

### 4.4 Literature (web, 2026-12-20)
No new small Sigma-2 beeper and no sandboxed small universal machine found beyond what
plan-synthesis.md lists.

### 4.5 Conclusion
No guest opens a route below the 60s. The floors come from the problem's fixed assumptions (one
tape, 2 symbols, in-place queue so that endless runs eat fuel, global-fuel rounds). A machine near
60 would need an engine that breaks the information-flow floor of 4.1, i.e. a new idea about how
program information reaches the data, not a new guest model. Recommendation: stop this line;
keep the GUI search on the 74.

## 5. Below 74: merge-level ideas checked (2026-12-21, user: "find any idea below 74")
Tools (tools/sub100/ls): covermerge.py (exact closed COVER by SAT: states may be duplicated, one
successor class per class and symbol), rowblock.py (drop one read row, exact merge at k), guided.py
(copy the class mate's row into a blocking row, test, merge again), fonly.py (states visited only
after a round's failure), rowrounds.py (rounds / custom cases in which each row is read).
| idea | result |
|---|---|
| beep class may also hold states visited only in failing rounds | only Fv1 is failure-only (fonly.py: blank run 60 rounds + 69 quiet custom rounds); Fv1 conflicts with Ff1. 0 |
| Fv1 as the beep state instead of Ff1; or no beep constraint at all | still UNSAT at 73 (proved 74 clique 74; near70A/B UNSAT): the beep costs nothing |
| closed covers (state duplication) on near70A / near70B (clique 70, partition 74) | UNSAT at 73 in seconds: covers do not beat partitions here |
| single rows whose removal allows 73 | near70A: almost every row; near70B: 78 rows; proved 74: 63 rows (below) |
| guided single-row edits (blocking row := class mate's row) on near70A | 150 edits, all fail the tests |
Blocking rows of the proved 74 (each alone, if never read, gives an exact 73 merge): Wzv1 PlDv1
N1v1 N1f1 N2f1 N3v1 N3f1 D1-1 Q1f1 Cf0-0 Cf0-1 Z1-1 Bk2f1 RnSf0 RnSf1 RnWf1 RnB1-0 RnB2-1 Fv3-0 Mv0
Xv1 F1d0 F1d1 F2dv1 F1a0 0/1 F1a0v 0/1 F2a0v1 F2a1v1 F1a1v1 F1a1w 0/1 F2d1 Dn0 Dn1 F2a0-1 Ga0-0
Ga0v0 F2a1-1 Pa1 0/1 Ga1-0 Ga1v1 Ea1-1 B2v0 B3v1 B3f1 B4v 0/1 B4f 0/1 WL0 WLv 0/1 WM 0/1 WMv1
RbF1 0/1 RbF0 0/1 X100-0.
Lead: the RENAME rows (Cf0 0, Z1 1, RnSf 0/1, RnWf 1, RnB1 0, RnB2 1) are read once per round
(first C underflow only), so a different rename path through existing states would give 73.
Trace (first underflow): Z1 W.v := 0; RnSf skips 1-cells to the first f = 0; RnWv/RnWf set f := 1
on every pair up to S (RnWv = WMv, RnWf = WM except the exit on S.f); RnB1/RnB2 turn the pair
before S into a read Z (00); Bk2v/Bk2f go right to Xs.
Checked by hand: exit RnWf on S.f straight to Xs (Z left unread 10, RnB1/RnB2 unused) breaks the
next normalise (N2 converts unread pairs left of S until a read pair; with P = [] it reaches LB1).
Exit through the wrap (WM's exit B4v/B4f) walks left to W: wrong. Next: a small re-routing search
(rename rows + free rows of other states), tested on the rename episodes, then the full tests.

### 5.1 Phase costs and phase re-synthesis (2026-12-21 night)
Phase cost = 74 - exact merge of the proved 74 with the phase's rows unread (its states free):
| phase (raw states) | merge without it | cost |
|---|---|---|
| placement PlRv PlDf PlDv PlDw | 67 | 7 |
| wrap WL WLv WM WMv | 68 | 6 |
| query end Q1v Q1f Cv Cf1 Bk1f Bk2v Bk2f | 68 | 6 |
| F-walk (without the beep Ff1) | 68 | 6 |
| normalise N1v..N3f | 69 | 5 |
| rename Z1 RnSf RnWv RnWf RnB1 RnB2 | 70 | 4 |
| dec P D1 Df Dv2 | 70 | 4 |
| rollback RbV RbF1 RbF0 | 71 | 3 |
| round end K1f K2v K2f | 72 | 2 |
Placement and wrap cost more than their size: their rows (and the rows entering them) block merges
of other states (closure). In the 74 merge RnSf, RnWv, RnWf, Cf0 are singletons; RnWv/RnWf = WMv/WM
except the exit at S (rename: Z.f := 0 and on to Xs; wrap: walk back B4v/B4f to the marker).
Tools: rnsyn.py (phase = episodes from one entry row to a goal state, on a fixed merge), phsyn.py
(any phase: episodes = maximal raw runs inside F, on a fixed merge; free class rows and entry-row
targets are chosen; k new states), jsyn.py (JOINT: partition of the states outside F into K classes
+ every class row variable where no member reads it + the phase's episodes simulated; F empty =
exactmerge). Sanity: phsyn reproduces the placement on the 74 merge (k = 3, 15 min).
Results so far (slack 8 steps per episode, window = visited cells +- 3):
- rename on the norn 70 merge (Cf0 0 unread), k 3: UNSAT. Rename entry forced into a new state
  (ALONE=ZZ): clique 72. Entry row free (FREEROW=Cf0:0): merge 71.
- fixed minimal merges (no free rows): placement 67+6, wrap 68+5, query end 68+5, dec P 70+3: UNSAT.
- merges with the phase's entry rows free: placement 71+2 UNSAT, dec P 72+1 UNSAT.
- JOINT dec P at K = 73: UNSAT (33 s): no re-implementation of dec P (any rows, any merge) gives 73.
- BUG (fixed 03:20): rnsyn/phsyn/jsyn lacked the backward head constraints (head not one-hot). The
  encoding was a relaxation, so the UNSAT results above stay valid; the SAT answers were spurious
  (rnsyn "SAT, 66 of 66 episodes fail"). With the fix the solves are much faster.
- JOINT at K = 73 (fixed encoding, slack 8, margin 3): placement UNSAT (441 s), rollback UNSAT
  (CEGAR iteration 2), round end UNSAT, dec P UNSAT (relaxed encoding, valid). Rename on the free-entry
  71 merge with 2 new states (rnsyn): UNSAT. Running: rename, normalise, wrap, query end,
  rename + wrap together.
- candcheck.py: checks a merged candidate against the raw design on full test runs (lockstep
  outside F, episode replacement inside F). Sanity: the 74 merge passes drift78b (861 tests).
- jsyn speed: with exactmerge's closure clauses added (redundant with the TG links) and PRIO
  (branch on the partition first), the placement sanity at K = 74 solves in 2 s (was > 1 h,
  UNKNOWN). Iteration 1 of the CEGAR loops is now seconds; later iterations (more episodes) take
  20-60 min and the solvers grow to 3-4 GB each: at most 4 runs in parallel (6 filled 32 GB).
- JOINT at K = 73, state at 07:30: UNSAT = placement, rollback, round end, dec P. UNKNOWN (3600 s,
  3-8 episodes) = rename, wrap, rename + wrap, normalise, query end (stopped: memory), F-walk
  (stopped: memory). Still running (slack 4, margin 2, TL 7200, js2/ in the scratchpad): wrap_s4,
  renwrap_s4, append1 (Pa1 Ga1 X100 Ga1v Ea1), walkback (B2v B1v B1f B3v B3f).
  Bottleneck: our own CDCL solver on 1.5-2.5M clauses once a few long episodes are in; a
  stronger solver (kissat/cadical, not installed) would decide the UNKNOWN cases.
- kissat (2026-12-21, slack 8, margin 3, TL 7200): JOINT at K = 73: rename UNSAT (iteration 2, 735 s),
  query end UNSAT (4901 s), placement UNSAT (66 s). UNKNOWN after 7200 s: wrap, normalise, F-walk.
  So UNSAT at 73 now: placement, rollback, round end, dec P, rename, query end.
- kissat round 2 (K = 73, TL 7200): widened bounds (slack 30, margin 8): dec P UNSAT (51 s), round end
  UNSAT (32 s); placement, rollback UNKNOWN (rollback: 18.8M clauses, episodes up to 420 steps).
  Phase pairs (slack 8, margin 3): rename + query end, normalise + placement, rollback + round end:
  all UNKNOWN at iteration 1 (8-20M clauses). Pairs are beyond kissat in 2 h at this encoding size.
