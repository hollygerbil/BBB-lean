# Design v12 (from scratch): requirements and levers

Written by Claude under Alon Yuval's direction, 2026-12-12. Step 1-2 of the approved order in
notes/plan-synthesis.md ("Direction change"). Paper only; nothing built.

## 1. Hard requirements (from the proved argument, notes/paper-proof-sub100.md)
Anything below may change only if its proof is redone; the cost of each change is noted.
- **R1 Guest + dominance (SubGuest, V2 chain, Lean done).** A guest model with a program-length
  bound Lb(k): every halting k-state TM has a program of length <= Lb(k) whose run is at least as
  long. BCT has it (TM -> tag -> CTS -> G-machine -> BCT, `bct_dom`). A different guest (bi-tag,
  2-tag, ...) needs a new dominance chain: days of Lean. Keep BCT unless the gain is large.
- **R2 Sandbox (SubExh, A2).** Every program, including garbage, either halts or uses unboundedly
  many appends; so fuel exhaustion is the only other outcome. BCT with a final 0 has it; small UTMs
  do not (dead-ends).
- **R3 Enumeration (SubChain D1).** At length x the machine runs every program w0, |w| <= x-1
  (countdown of the binary counter P, LSB left, program = P[j+1:] ++ Z).
- **R4 Growth (D2, D3).** x_{i+1} >= x_i + 2 + 2^(x_i-1) (merge of committed pairs into P), and
  >= BB k once Lb k <= x_i.
- **R5 Iteration count (D4).** Pass 1 (C0 = 111) makes |C| >= BB 194 at the rename; pass 2 runs
  >= 2^(|C|-1) queries. This is what produces BB^[BB N].
- **R6 Rounds, fuel, beep (SubRound C1-C3).** Round g has fuel g; halting runs commit, exhausted
  runs are rolled back (consume nothing); a failed placement beeps and resets with fuel g+1; the
  ideal run I is finite with consumption T*; rounds >= T* quiet, round T*-1 beeps.
- **R7 Final (SubTop).** last beep >= T*-2 > BB^[BB N] N; card = number of states.
Abstract semantics = tools/sub100/ref6.py `round_`. Keeping it keeps SubGuest/SubRound/SubChain/
SubTstar (the mathematical half of the proof); only the machine half (SubMach..SubCode, the phase
lemmas) is redone for a new layout.

## 2. Where the 84 spends its states (raw 100 -> 84 merged)
microstep 38 | writer 13 | query end 11 | F-walk 8 | normalise 6 | rename 6 | placement 4 |
quiet end 4 | wrap 4 | dec 3 | rollback 3. Outer logic (everything but the microstep) = 62.

## 3. What is ALREADY known (do not rediscover)
- The 2026-12-06 session studied U(15,2) and took its tricks (notes/sub100.md "Research: small
  2-symbol UTMs"): progress pointer = marked/unmarked boundary with one unmark sweep; unique-pattern
  detectors; free cycle transitions; consumed data = dead garbage. So Neary's techniques are
  largely IN the 84 already. (My estimate of 2026-12-12 assumed they were new: too optimistic.)
- **Binding constraint (walk-class analysis, sub100.md):** P needs all 4 pair types
  (read/unread x value), so no pair type is free for a marker that a one-phase walk could skip or
  detect; every walk that must stop at a P boundary needs a second context. Mirrored layout,
  flipped polarity, single-mark cursor: all "one pair type short" (dead-ends). Triples cost
  3 states per carried context instead of 2.
- The carried bit: the forward walk cursor -> data front carries the command (delete / append 0 /
  append 1) across 2 phases (P, then past S): 3 cases x 2 phases x 2 states = 12 states;
  merging a0/a1 walks fails because x must reach the data end (dead-ends).
- Merges: 6,000 random orders give 84 (partitions only; covers never tried).

## 4. Open levers (first-cut estimates, to be checked one by one)
| # | lever | idea | est. gain | proof cost | status |
|---|---|---|---|---|---|
| L1 | exact merge with covers | MeMin / Spot on the final design | 1-4 | small (relation instead of map) | tool exists |
| L2 | break the 4-pair-type constraint | e.g. keep "read" status out of P: copy the current program next to the data once per run (copy loop ~8-10 states) into a region with 3 pair types, so interpreter walks become one-phase | ? (microstep 38 -> ~25, copy +8-10: net 3-5) | machine half only | idea, unchecked |
| L3 | fewer region kinds | 10 kinds now (W, C, LB1, P, Z, S, committed, run, fuel, END); each boundary costs detector states in several walks. Merge C into P's region or LB1/Z/S into fewer markers | 5-15? | machine half; maybe SubRound if C changes | idea |
| L4 | one generic walker | the outer logic is ~12 two-state walks with different stop patterns; a shared walker that dispatches on its stop pattern (Neary's u1-u3) needs unique stop patterns per purpose | 5-10? | machine half | idea; blocked by L2/L3 (pattern budget) |
| L5 | cheaper writer | 13 states write C0, LB1, Z, S; start-up rounds are free design space (v9 trick) | 2-5 | small | idea |
| L6 | local search / evolution | FireflySentinel-style moves (merge, dissolve, neutral edits) against the harness | 1-5 | per change | after a design exists |
| L7 | different guest (bi-tag) | Neary's 15-state interpreter style | large? | new dominance chain (days) | only if L2-L4 fail |

## 5. Revised estimate (2026-12-12, after re-reading the sub100 notes)
The earlier central estimate (62-68) counted Neary's tricks as new; most are already used. With
only L1 + L5 + L6: ~78-82. A real drop to ~65-72 needs L2/L3/L4 to work, i.e. a new idea about
the pair-type budget or the region structure. Below 60: no concrete route.

## 6. Components suited to evolutionary search (GPU)
Small, with a crisp input/output spec, 3-10 states: the writer (blank -> fixed initial layout),
each walker (start pattern -> stop pattern, tape unchanged or with a fixed rewrite), the F-walk
(any failed layout -> fuel), the wrap, the rollback. NOT the whole microstep (too large, spec
spans many cases) and not the whole machine from scratch.

## 7. Design study (2026-12-12, continued; user goal: ~50 in the long run)

### 7.1 What in the abstract round is inherent (ref6.round_)
- **Two-level iteration (C + flag + rename) is needed.** One query applies "BB" once (one level of
  halting queries over programs of length x). BB^[BB N] needs ~BB(N) queries, so the query count
  must come from an earlier result: pass 1 (C0 = 111) builds |C| >= BB 194, pass 2 runs 2^(|C|-1)
  queries. Variants tried mentally (merge into P after every halt; query count = fuel g; C = high
  bits of P) break termination or the T* argument. Keep: C, flag, rename.
- **Rollback is needed** (non-halting runs must consume nothing in the ideal run) but costs only 3.
- **Rounds + reset are needed** (beep = failure at fuel g; restart with g + 1). Cost now: F-walk 8
  + writer 13 + quiet end 4 = 25: a target for cheaper restarts (e.g. start-up tricks, writer that
  reuses the F-walk's sweep).
- **BCT stays** (R1, R2): every bit string is a valid program and every infinite run uses
  unbounded space, so fuel = free pairs works with no clock. Small UTMs/bi-tag fail R2 (sandbox).

### 7.2 Census by state kind (m11 raw 100)
- 35 **pure-move** states: both rows "write what you read, same move, same target" — they exist
  only to step over the second cell of a pair during a walk.
- 20 scan states (branch on the cell, no edit), 45 edit/turn states.
Insight: a third of the machine is the price of the pair encoding in walks. A walk over a region
whose skipped cells are UNIFORM (e.g. all 0, both cells of every pair) costs 1 state, not 2.
The pair-type budget (4 types) is why skipped regions are mixed. So the encoding question is not
only "how many types" but "which walks skip uniform cells".

### 7.3 Proposal: let the computer design the encoding (encoding optimiser)
1. Write the 84's skeleton abstractly: regions in tape order, the item types each holds, and every
   walk as (direction, start, items to skip, stop condition, information carried) plus local edits.
2. For a candidate encoding (each item type -> a cell pattern; pairs, triples, or variable width
   with separators), compute each walk's exact minimal automaton consistent with the region grammar
   (minimal DFA with don't-cares: the same ISFSM minimisation as Q1, tools exist), times the
   carried cases. Sum = state estimate.
3. Search encodings (and layout orders) exhaustively/evolutionarily; GPU only if needed.
This turns the "one pair type short" dead ends into a search over a precise cost model, and it
is cheap: small automata, no machine simulation. Each semantic variant (7.4) is a new skeleton.

### 7.4 Semantic variants to evaluate with the optimiser
- V1 per-cycle program copy next to the data (removes read marks from P; P bits need 2 types;
  normalise disappears; costs a copy loop; problem: the copy needs source marks in P during the
  copy, and the copied cells must not enter `committed`).
- V2 uniform regions: committed pairs and RS as one uniform type (e.g. 00), dead data = 00 too, so
  the cursor<->front walks skip uniform cells (1-state walks).
- V3 cheaper restart: F-walk + writer share one sweep (write the initial layout during the
  leftward cleanup).
- V4 mixed widths: data/program as pairs, markers as single cells in separator positions.
Each variant changes only the machine half if ref6 semantics are kept (V1, V2, V4) or SubRound
lightly (V3 none).

## 8. Research round 2 (2026-12-12): how others build tiny machines
Agent survey (Reams tinycryptids, Morse, DeepMind cryptids, Veljjanoski, Mira-Cult, wiki). Scratch
downloads: scratchpad/research/{tc,gm,dm,mc,vj}.
- Most hand tricks are already in the 84: pseudo-round start, failed area becomes fuel,
  termination by counting, beep merged into the F-walk, U(15,2) tricks.
- No smaller Sigma2 dovetailer over a Turing-complete guest is known: the next ones are
  Mira-Cult NP=coNP 266 and Morse ZP 278. No published on-tape cyclic-tag interpreter is
  smaller than our 38-state microstep.
- New and transferable: METHODS.
  1. **Phase SAT synthesis** (Reams `tools/synth_round.py`): loop states fixed, k free states, must
     reproduce reference tapes between leave/enter points of every round; UNSAT = certificate.
     Beat expert designs by 1-3 states per 7-9-state phase (Mersenne 19 -> 14, Sophie Germain
     20 -> 17). Limit ~8-9 free states. Candidates in B: query end (11), normalise + rename (12),
     placement/rollback/wrap (11), quiet end (4). Needs: several leave/enter points, pair windows.
     Est. 3-8.
  2. **Exact merge + clique lower bound** (Reams `minimize_clique.py`, exclusive beep): tells at
     once whether 84 is optimal for this design. Est. 0-3.
  3. **Local search** (Kurepa/WeakCollatz neighbourhood: delete a state, redirect, change <= 2-3
     cells; 1e8-1e11 candidates, GPU-friendly) against ref6 rounds. Est. 1-4.
  4. **Fused walks / termination by consumption** (Mersenne erases one cell per walk so an
     existing state sees the end; Kurepa starts the hole on the marker). Candidate pairs:
     rename/normalise, placement/rollback. Speculative, 2-6.
  5. **Seed fitting** (WallSunSun 48): merge the round machine without start logic, then fill
     the undefined transitions so the blank-tape run reaches round 1. For a redesign.
  6. Lean patterns: unroll the seed run + transfer by simulation; prove a component once for any
     machine containing its cells (Core12); reductions by embedding.
- Convention note: the wiki reports Drozd/Ligocki now favour counting beep TRANSITIONS. Our
  theorem is for the beep-state convention (BBBlit = Coq BBB). Morse's three table checks
  (BeepTr.lean) convert a beep state into a beep transition; open whether our 84 gives the same
  N0 under that convention.

## 9. My own deep dive (2026-12-12): stream / rotation / mode caching = old dead ends
I re-derived the in-place-append stream (semi-weak CT), a rotating program queue (time budget
for free, no cursor marks), and mode caching (front bit cached in the state; only deletes walk
to the front). All hit the known walls: the stream needs 6-7 cell classes (dead, d0, d1, u0,
u1, beacons, fuel) for 4 pair types; per-bit rotation must carry the context (mode, expecting-x)
across the rotation walk (8 cases); mode caching in the current layout costs as much as it saves
(delete path +4, append path -0). Matches dead-ends rows "rotating P" (+28) and "semi-weak
stream" (>= 5 types). Lesson: read dead-ends BEFORE a deep dive, not after (memory rule).
New, not in dead-ends: beacons "by order" (all beacons share pair type 00, told apart by the
order in which a walk meets them; content 1b, dead/fuel 01). This frees types, but only where
every walk meets at most one beacon on its way: not true for the cursor -> front walk.

## 10. What 50 would need (budget)
| part | now (raw 100) | for 50 |
|---|---|---|
| interpreter (microstep + wrap) | 42 | <= 20 |
| enumeration (place, normalise, dec, rollback) | 16 | <= 8 |
| query end + rename + quiet end | 21 | <= 12 |
| reset + writer + beep | 21 | <= 10 |
Merging already gives -16 on 100; a 50 needs ~60 raw at the same merge rate. The interpreter is
the big item: U(15,2) shows 15 states for a universal engine, but without a sandbox, without
fuel/halt hooks, and with free encoding of its input (ours must be the binary counter P).
No concrete route to <= 20 is known today. Candidate research lines:
- (a) **Every-string-valid guest with a Neary-style engine.** Find a guest model whose programs
  are arbitrary bit strings (as in BCT) but that a unary-indexing engine runs cheaply. A new
  dominance chain (Lean, days) is needed.
- (b) **Interpreter synthesis by SAT on sub-phases** (cursor->front, append, back walk:
  8-9 free states each) once a reference trace format exists.
- (c) **Outer logic as guest code**: move C, flag and rename into the guest's data, so that the
  machine only has "run program, commit, merge". Not yet analysed.

## 11. Roadmap (revised)
- M1 (tools, ~1-2 days): python-sat + exact merge with clique bound; phase SAT synthesis
  (synth_round-style) for B's phases; local search. Target ~74-78. Needs: install OK.
- M2 (design): lines (a)-(c) on paper, each with a state budget before any code.
- M3: only if M2 gives a budget <= 60 raw: prototype, harness, Lean.

## 12. Beep-transition convention (2026-12-12, user question)
- Wiki (oldid 12695): beep instruction = a slot (state, scanned symbol), incl. an undefined halting
  slot; score = last configuration index in the slot + 1 (same as for states). Drozd/Ligocki
  "supported using instructions by default" (10-11 Dec 2026). Values: n=2 state 6 / slot 8;
  n=3, 4 equal; (2,3) 59 / 67.
- **General fact: BBB_slot(n) >= BBB_state(n).** Take a state-convention witness with beep state q
  and last visit at index s; let a = symbol scanned at s. Slot (q, a) is visited only when q is,
  so finitely often, and its last visit is s. So every theorem of ours carries over unchanged
  (N0 = 84) with one generic lemma + a new trusted definition (check against Coq-BBB4's slot spec).
- Merge gain on the 84 with a slot instead of a state: none. slotmerge.py (scratchpad/slot): 300
  random orders give 85 for state, (Ff1,1) and (PlDv,0) alike; the slot state stays alone (its
  write/move-compatible partners fail closure: Fv1 vs RnB2/Zf, etc.).
- For a redesign it is a free extra: the beep slot can be the failing transition itself
  ((PlDv, 0) = D placement hits END, taken exactly in failing rounds that fail at D), so no state
  has to be reserved for the beep.
