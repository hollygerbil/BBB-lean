# Plan: a new machine architecture below 76 (written 2026-12-13, to be executed later on the user's word)

Design by Claude, under Alon Yuval's direction. Read first: notes/dead-ends.md (sub100 table),
notes/design-v12.md (levers L1-L7), notes/plan-synthesis.md (phase 1 findings), notes/sub100.md
(raw-level search, 77/76).

## Why a new architecture
- The current line (84 -> 76) is local search on one design: every merge was optimal for its raw
  design (clique bound = merged size), and the raw-level drift gives 1-2 states per find, now with
  hours between finds and no 75 yet (all 7 NEAR designs at clique 75/74 UNSAT at 75).
- design-v12 section 5: cheap levers only reach ~78-82 on the old design (we are past that through
  search); ~65-72 needs a structural idea: L2 (pair-type budget), L3 (fewer region kinds), L4 (one
  generic walker). Below 60: no concrete route yet.
- NEW since design-v12: we now have tools that did not exist when that estimate was made:
  rawls (raw-level drift with incremental tests, exact in-loop merge, prediction, GUI overnight),
  exactmerge (SAT), rawmin, harness7/lockstep, genlean. So a new design does not need to be tight on
  paper: a LOOSE raw design with the right structure can be compressed by search + exact merge
  (that is how 79 -> 76 came: +1 raw state let walks share states).

## Target and honest estimate
- Goal: a proved machine with N0 in the 60s. Central estimate 66-72, optimistic ~62, chance of any
  gain below 76 ~60-70 %, below 60 ~10 %. Uncertain because L2-L4 are unchecked ideas.
- Cost: large (tokens and wall time). Paper design ~3-5 h, prototype + harness ~4-6 h, search
  runs mostly free (overnight GUI), Lean proof of a new architecture: the machine half
  (SubPh2-SubPh4 style walk lemmas) is new, the dominance chain / round semantics (SubRound, guest)
  stay if the guest and round contract stay the same: ~1-2 days of proof work.

## Hard constraints (from the proof; keep, or the reuse above is lost)
1. Same guest (binary cyclic tag) and the same round contract as the 76: rounds with fuel g, beep
   only when a guest halts at exactly t, quiet end, rollback. Then SubRound/SubTop are reused.
2. Single tape, 2 symbols, one beep state, start on blank tape; writer n + const by padding.
3. The harness must decode the tape (abstraction function) at query starts, as harness7 does.
4. dead-ends.md items stay rejected unless a NEW reason is written next to them.

## Stages (each ends with notes + local commit; each gate = report to the user)
### Stage A: census and budget (paper + scripts, ~1-2 h)
- Per-state role census of the 76 (raw 89): which walk / region boundary each state serves, how
  many states each region kind costs (detectors spread over walks). Output: table "region kind ->
  states", "walk -> states". Tells which of L2/L3/L4 can pay at all.
### Stage B: two or three sketches (paper, ~2-3 h)
- B1 (L3): fewer region kinds: merge C into P's region, or LB1/Z/S into one marker family; count
  detector states saved vs added work.
- B2 (L2): program copy next to the data once per run (copy loop ~8-10) so the interpreter walks
  become one-phase (3 pair types); count microstep 38 -> ? .
- B3 (L4, needs B1 or B2): one generic pair walker dispatching on its stop pattern.
- For each: state estimate with the same census method; reject in dead-ends.md with the reason if
  the estimate is not below ~72. GATE: the user picks one sketch (or stops here).
### Stage C: prototype (~4-6 h)
- Python design file like m21.py (raw, loose is fine), reference model, harness (30 rounds + custom
  cases), export to the raw text format, tests for rawls (drift-style test set + long set).
- Exact merge of the raw prototype (exactmerge) = first real number.
### Stage D: compression (mostly unattended)
- rawls / GUI on the new raw design (new base; tests regenerated); rawmin on hits; exact merge.
- Optional: GPU evaluator only if test time dominates (it does now: 93 % of test time is accepted
  moves, so a GPU gives throughput, not new ideas; build only if stage D stalls).
### Stage E: Lean (~1-2 days)
- Paper proof first (notes/paper-proof-<name>.md): walk lemmas per region, phase invariants.
- genlean for the table, new SubPh-style files for the walks, reuse SubRound/SubTop; checks:
  axioms, leanchecker, nanoda, isocheck. Spec/Coq change only with the user's OK.

## Stop rules
- After stage B, if no sketch estimates below ~72: write it up and stop (keep the drift running).
- After stage C, if the exact merge of the prototype is not below the 76 by at least ~4 states
  before any search: reconsider before investing in the proof.

## Meanwhile (no tokens needed)
The overnight GUI keeps searching the 76 for a 75 (all variants restart fresh each session). A
verified 75 (ACCEPTED in the GUI log) is proved first, with the existing 76 pipeline; it does not
conflict with this plan.

## Stage A, first result (2026-12-13 evening; stopped here safely, weekly token limit at 98 %)
Raw states of the 76 (m21.py, counted per section by st/mv/wr calls; 82 of the 89 raw states,
the other 7 are defined outside these calls, e.g. in loops; merged size 76):
microstep 27 | writer 10 | query end 9 | fail/F-walk 8 | normalise 6 | rename 5 | placement 4 |
wrap 4 | dec P 3 | round end 3 | rollback 3.
Compared with the 84's census (microstep 38, writer 13, query end 11, F-walk 8, normalise 6,
rename 6, placement 4, quiet end 4, wrap 4, dec 3, rollback 3): the searches since the 84 took most
of their savings from the microstep (38 -> 27), the writer and the query end. Outer logic (all but
the microstep) is ~55 raw states: that is where L3/L4 (fewer region kinds, one walker) must pay.
CORRECTED census (all 89 raw states, each assigned to the section of its first definition; 15
microstep states are defined in loops):
| part | raw | states |
|---|---|---|
| microstep | 34 | B1f B1v B2v B3f B3v B4f B4v Cur Dn Dv Ef Mv Sk Xf Xv, F1a0 F1a0v F1a1 F1a1v F1a1w F2a0 F2a0v F2a1 F2a1v, F1d F2d F2dv, Ea0 Ea1 Ga0 Ga0v Ga1 Ga1v Pa1 |
| writer | 10 | Wc0f Wc1f Wc1v Wc2f Wlf Wlv Wv Wzf Wzv Xs |
| query end | 9 | Bk1f Bk2f Bk2v Cf0 Cf1 Cv Q1f Q1v Z1 |
| fail (F-walk, beep Ff1) | 8 | Ff1-4 Fv1-4 (4 phases x v/f) |
| normalise | 6 | N1-3 f/v |
| rename | 5 | RnB1 RnB2 RnSf RnWf RnWv |
| placement | 4 | PlDf PlDv PlDw PlRv |
| wrap | 4 | WL WLv WM WMv |
| dec P | 3 | D1 Df Dv2 |
| round end | 3 | K1f K2f K2v |
| rollback | 3 | RbF0 RbF1 RbV |
Microstep 38 -> 34 since the 84; outer logic 55 raw (84: 62). Merging 89 -> 76 saves 13.
Pair walks (one v-state + one f-state) make up 2/3 of the outer logic: fail 4 walks, normalise 3,
wrap 2, round end 1-2, rename 2, query end 2-3, rollback 1-2: about 16 two-state walks.

## Stage B: sketches (paper estimates, 2026-12-13; GATE: the user picks one, or stops)
Method: savings counted against the census above, before merging; the final merge typically saves
another ~12-15 % (89 -> 76 now). Numbers are rough; each sketch lists what could kill it.

### B1. Counter C inside the program region (L3: one region kind fewer)
Today C (round counter, LSB right, bits 1c) sits between W and LB1 and is decremented at every
query end (Cf0/Cf1/Cv + borrow bounce), renamed (rename 5) and bounded by LB1. Idea: keep the count
as the number of READ program bits instead (P already has read/unread marks), i.e. the round
counter becomes the cycle position, so "C hits 0" = "wrap at cycle end" (already 4 states).
- Saves: query end C part (~4-5), LB1 detection in several walks (~2-3), rename shrinks (~2).
- Costs: the dominance chain needs C to count rounds independently of the program length: the guest
  contract changes (SubRound proof partly redone). Risky; likely changes the beep/fuel schedule.
- Estimate: -6 to -10 raw. Killer: round-count semantics (fuel g growth) tied to C.

### B2. One generic pair walker (L4)
Replace ~6 of the 16 pair walks (normalise 3, wrap 2, round-end 1) by ONE 2-state walker that stops
on the first pair of a given type and dispatches on (pair type, mode bit kept in the tape next to the
head). Needs distinct stop patterns per purpose; today only 4 pair types exist (the pair-type budget,
dead-ends: "one pair type short" several times).
- Saves: ~6-8 raw (6 walks x 2 = 12, minus a 4-6 state dispatcher).
- Killer: the pair-type budget; likely needs B3 first.

### B3. Program copy next to the data (L2: frees a pair type)
Once per run copy the current program bit-string next to the data (copy loop ~8-10 states), so the
interpreter reads a region with 3 pair types; microstep walks become one-phase.
- Saves: microstep 34 -> ~24-26 (-8 to -10), copy +8-10: net ~0-2 alone; its value is that it
  frees a pair type for B2 (enables -6 to -8 there).
- Killer: copy cost and the rollback (the copy must also roll back).

### B4. Writer/start-up (L5, small, independent)
Writer 10: start-up rounds are free design space (v9 trick). Search already pushed it 13 -> 10.
- Saves: 1-3. Do last, by search.

### Combined estimate
B1 alone: 76 -> ~68-71 after merge. B3+B2: 76 -> ~70-73. All: ~62-68. The central figure in the
plan (66-72) stands; B1 has the best ratio but touches the proof's round contract.
RECOMMENDATION: B1 first, as a paper check of the round contract: does the dominance chain survive
"round counter = cycle position"? If yes, prototype B1 (stage C). If no, B3+B2.
B1 PAPER CHECK (2026-12-13, ref6.py header): the premise is WRONG. C is not a round counter: it is
the second level of the program enumeration. Each query end decrements C (LSB right); P := merged
(the committed output becomes the next program). First underflow: flag set, C := ones(len C) + [1]
+ merged[:-1] (C GROWS by absorbing the whole program: rename), P := []. Second underflow: the
round ends quietly. So C bounds how many programs are chained before restarting, and its growth is
what makes the chain reach large programs. "Round counter = cycle position" would remove that.
B1 as stated is rejected. A variant could still pay: keep C's role but store it in P's region
(bits interleaved with P, or C as a prefix of P with its own mark), saving the LB1 boundary
(~2-4) and part of rename (~2): -4 to -6, smaller than estimated, and the enumeration contract
(SubRound) is unchanged only if the C/P semantics stay exactly as in ref6.
REVISED RECOMMENDATION: B3+B2 (microstep + generic walker, guest contract unchanged) as the main
line; B1' (C stored in P's region) as an add-on. Next step: B3 on paper: how many states the copy
loop needs on this layout, and which microstep walks become one-phase (list them from the census).
B3 PAPER COUNT (2026-12-13, from m21.py lines 137-185). Microstep 34 raw:
cursor read 4 (Cur Mv Xf Xv) | carry the case (d / a0 / a1) to the data: walk F1 over the rest of P
+ Z to S, walk F2 over committed/dead pairs to the data front, 2 states each: 11 (F1a1 has a third,
F1a1w) | delete front 3 (F2d Dv Dn) | append: front-bit check Pa1, walk G to END 4, write E 2 + Ef |
walk back to the cursor: B2v B1v B1f (to S), B3v B3f (to LB1), B4v B4f + Sk (to the cursor): 8.
The cost of carrying the case does not depend on distance but on the number of region kinds
crossed (two: P-rest/Z, committed). A program copy next to the data removes ONE crossing: -6 (one
walk per case) and the walk back loses B3v/B3f or B1x (-2..-3): microstep about -8..-9.
Copy loop + its rollback/wrap handling: +8..+11. Net -1..+1: B3 alone does NOT pay, and its only
value would be a freed pair type for B2, which is unproven.

## Stage B result (GATE)
| sketch | raw saving | confidence |
|---|---|---|
| B1' C stored in P's region | -4..-6 | medium (enumeration contract unchanged only if C/P semantics stay) |
| B2 generic walker | -6..-8 | low (needs a free pair type) |
| B3 program copy | -1..+1 | medium; only an enabler for B2 |
| B4 writer by search | -1..-3 | medium |
Realistic (B1' + B4): raw -5..-9 -> merged ~69-72 (at the stop-rule line 72). Optimistic (all):
~63-67. By the plan's stop rule this is borderline: no sketch alone clearly gets below 72.
Honest reading: the new-architecture estimate is lower than the plan's central 66-72 suggested;
the cheap, safe part (B1' + B4) is worth about as much as 3-5 more raw-search finds.
Options for the user: (a) prototype B1' (stage C, ~4-6 h) and let the search compress it;
(b) look for a genuinely new idea first (pair-type budget, region structure) before prototyping;
(c) stay with the raw search on the 76 (overnight GUI).
NEXT: the user's choice at this gate.

## Option 2 chosen (user, 2026-12-13): look for a genuinely new idea before prototyping
Candidate ideas (checked against notes/dead-ends.md sub100 table; each with its decisive check):
I1. Drop the rename / second pass. The flag W, rename (5), W detection in query end and part of the
   F-walk exist only for the second pass (C grows to the merged program's length). Alternative:
   one pass with a larger initial C written by the writer. Dead end "C0 = 2 bits" says pass 2 is
   needed for C0 = 2; the question is how many C0 bits make ONE pass enough (x after c queries vs
   log2 BB(N-ish)), and whether writer bits (about 1 state each after merging?) cost less than
   the ~8-10 states of the second pass. CHECK: growth of x per query from ref6 (numbers), then
   bits needed. Cheapest check (an hour), biggest possible gain (~6-9).
I2. Interleave C with P (B1'): one region kind fewer, -4..-6 (see stage B).
I3. Cell-pattern region boundaries instead of pair types (Neary technique 1, extended): mark the
   few boundaries (LB1, Z, S) with a pattern that cannot occur inside regions (e.g. 111 with the
   data/program encoded so that 11 never repeats), so the ~16 pair walks become 1-state cell
   scanners where the pattern allows. CHECK: list every walk with its stop condition and whether a
   1-state cell scanner can stop on it; dead ends warn that 00 occurs inside used regions, so the
   pattern must be 1-based. Potential -6..-12, high risk (encoding of P, data and fuel all change).
I4. Fuel as the absence of data (END blank = fuel): rollback/placement/fuel pairs 01* become blank;
   saves the F-walk's fuel conversion and maybe rollback (3). CHECK: the rollback must restore fuel
   counts exactly; with blank fuel the count is the distance to the last mark. Potential -3..-5.
Order of checks: I1 (numbers only), I3 (walk table), I4, then I2.
I1 CHECK (2026-12-13, paper-proof-sub100.md D4): REJECTED, fundamentally. Each query end gives
x_{i+1} >= BB(x_i) once x is large (pass 1 with C = 111: x_4 >= 2^39, x_5 >= BB 194). The target
BB^[BB N](N) iterates BB about BB(N) times, so the number of query ends must itself be ~BB(N):
it can only come from the computation (rename: |C| >= x_8 >= BB 194, pass 2 has >= 2^(BB 194 - 1)
query ends), never from a writer constant. The second pass (or an equivalent self-sizing counter)
is required by the statement, not by the design.
I3 CHECK (2026-12-13, m21.py lines 73-185): the search has ALREADY harvested most of it. The pure
scans that stop on a cell pattern are 1-cell alignment-free scanners now (K1f over 1-cells, RnSf,
Bk1f/Bk2v/Bk2f, B2v/B1v walk-back: v13/v14/v17/v18). The remaining 2-state walks REWRITE per pair
(normalise N1-N3: unread -> read; F-walk Fv/Ff: pairs -> fuel 01; wrap WL/WM: marks; G/F carry the
case and must step pairs to keep the parity of the append position), and a pair-dependent rewrite
needs the v/f state pair whatever the stop pattern. Uniform per-cell rewrites would need fuel = 00
or 11, both taken (RS 00, D/S 11). Remaining potential -2..-4. Low value.

## Option 2 conclusion (2026-12-13, honest)
I1 rejected (fundamental), I3 mostly already done by the search, I2 = B1' (-4..-6), I4 open
(-3..-5, unchecked). The current architecture is close to a local optimum: the raw search has
already taken the alignment-free and sharing gains the paper ideas offered. A real drop (to the
60s) needs a DIFFERENT GUEST / ROUND CONTRACT (L7: a Neary-style interpreter for bi-tag or another
guest with a smaller interpreter), which means a new dominance chain proof (SubRound redone):
days of proof, gain unknown (interpreter 15 states for bi-tag vs our microstep 34, but the outer
logic 55 must then be redesigned around it).
Remaining cheap checks: I4 (blank fuel) on paper, then I2/B1' prototype. Next decision: the user.

## L7: a new guest (started 2026-12-13 on the user's word "go for it")
### Requirements on the guest (from paper-proof-sub100.md C-D; everything else is reused)
G1. Programs are ARBITRARY bit strings w (the countdown of P enumerates every w with
    1 <= |w| <= x-1, last w = 0, run as w ++ [0]): every string must be a legal program (total
    decoding), started on a fixed data word ([1] today).
G2. Garbage safety: a run that never halts must use unbounded space (appends), so that a finite
    fuel ends it by rollback. (Why small UTMs were rejected: garbage loops in bounded space.) Tag
    and cyclic-tag systems have it by nature: every step deletes, so an endless run appends forever.
G3. Growth (D2): at least ~2^(x-2) programs of length < x halt quickly with small usage (today: w
    starting with 0 halts at once). Any guest where "first bit 0 = immediate halt" keeps D2.
G4. Dominance (D3): for each k-state TM there is a program of length <= Lb k with usage >= runtime.
    KEY SLACK: the chain only needs Lb y <= 2^(y-1) for y >= 194, so ANY encoding of TMs with at
    most exponential blow-up works. The guest only has to be Turing-universal with usage >= time,
    the encoding can be very wasteful. This frees the choice of guest almost completely.
G5. Usage accounting: usage = appends (fuel pairs), r = appends of a halting run; rollback must
    restore the fuel exactly (A1/A2 of the paper proof).
### What the interpreter must do on the tape (machine side)
read the next instruction of the program, carry it to the data, delete/append at the data, detect
the cycle end (wrap), detect halt (data empty) and fuel exhaustion (END), walk back. Today: 34 raw.
### Candidate guests (to compare on paper: interpreter states under G1-G5 and our pair layout)
- current BCT (baseline 34).
- bi-tag (Neary U(15,2): 15 states, but no fuel/rollback/garbage handling, productions padded to a
  stride: G1 total decoding of an arbitrary string is the open question).
- 2-tag with a binary alphabet and productions read from the program (G4 via Cocke-Minsky, slack
  allows the exponential encoding).
- "program-free" guests: the data word IS the program (e.g. a self-reading tag system), which
  would delete the carry-the-case walks entirely (the instruction is already at the data).
First paper pass on "program-free" (2026-12-13): it does NOT remove the carry. In any queue guest
the symbol read at the FRONT decides what is appended at the END, so one case must be carried across
the data (today: the G walk, 4 states). What a different layout can remove is the OTHER carry: from
the program cursor to the data front across P-rest/Z/S/committed (the F1/F2 walks, ~11 states). A
fixed universal tag system in the states (no program region) is dead-ends "productions too large".
So the honest lever is: put the program cursor ADJACENT to the data front (one region crossed
instead of two, F1 walks gone: about -6), e.g. by moving the committed region to the other side
of the data, or by keeping the program read pointer inside the data region (bi-tag style: the
production table lives after the data and the read head marks it). Each is a layout change of the
whole round, so it needs the full walk table of the round, not only the microstep.
L' check: fails as stated. The data queue drifts RIGHT (appends at the end need fuel there, deletes
leave dead pairs at the front), and "committed" is exactly the dead remains of earlier runs left in
place. So committed is necessarily between S and the live data; moving it right of the data would
need a copy per halt. The cursor-to-data carry over committed is a consequence of in-place
consumption. Ways around it: (a) copy the program forward (B3, net ~0); (b) make the program region
drift WITH the data (program copied behind the data at each wrap: the wrap already touches every
program bit, so a "copy at wrap" might cost only a few states more than today's 4-state wrap);
(c) a guest that reads its instructions from the data itself.
NEXT (resume here): (b) on paper: wrap = copy P to just before the data front; then the F1 walk
(over P-rest/Z/S) and the committed crossing both vanish for the next cycle. Count: copy loop under
the pair encoding (each bit: mark, carry 1 bit right across the program and committed, write,
walk back) ~8-12 states vs savings F1 walks 6 + part of B walk-back 2-3 + normalise?
(b) estimate: the copy carries one bit per program bit across (program + committed), so it needs a
mark state pair, two carry walks (bit 0 / bit 1) of 2 states, a write and a walk back: ~8-12; the
savings are the same ~8-9 as B3. Net ~0 again: (b) is B3 done at the wrap. LAYOUT LEVERS ~0.
Summary of L7 so far: the guest is free (G4 slack), but the microstep's cost is dominated by the
layout (in-place queue, program left of the data), and every layout variant found trades the
carry for a copy of equal cost. A smaller total needs an idea that removes a whole phase of the
round (query end / rename / normalise / F-walk = 28 raw), not the microstep.
NEXT (resume here): look at the round's PHASES: can normalise (6) be folded into the F-walk or the
wrap? can the F-walk (8) and rollback (3) share (both turn pairs into fuel 01)?
Phase-sharing check (part21.txt, the merged 76): the F-walk states are already partly shared with
other phases by the exact merge (RnB1|Fv1, PlDf|RnB2, Wv|N3f, Dv|Xs); further sharing (e.g. rollback
with the F-walk, both write 01 leftwards) needs RAW changes, which is exactly the neighbourhood the
raw search (rawls) explores. Paper work adds little there.
## Status at the end of 2026-12-13 (honest)
No paper idea found today clearly reaches the 60s. Rejected or ~0: I1 (fundamental), I3 (done by
search), B3 / copy-at-wrap / L' (layout trades the carry for a copy). Open, each -3..-6: B1' (C in
P's region), I4 (blank fuel). Best bets, in order: (1) raw search overnight (GUI) for 75/74;
(2) prototype B1' + I4 together as a new raw base for the search (~4-6 h), expected ~69-72;
(3) a genuinely different guest/round (no concrete design yet).

## Option 2 prototype (user chose B1' + I4, 2026-12-13). Step 1: I4 on paper
Reference semantics ref6.py count fuel abstractly, so they stay; only the tape encoding, the
machine and harness7's decoder change.
Encoding I4: fuel pair = 00 (was 01); END = a marker pair right of the fuel (was blank 00), because
an unbounded blank region would be infinite fuel. Candidate END = 01 (the old fuel type, now free
outside the run region? NO: dead = 01 inside the run region) -> END must be a pair type that never
occurs right of the live data: after the data come only fuel pairs, so END = 01 or 11 is
unambiguous IF the walks that reach END come from the data side (G walk, placement, K walk).
Where 00 = fuel meets 00 = RS:
- G walk (front -> END over data pairs 1x): stops at the first 00 = the first fuel pair. Today it
  stops at END (blank) after skipping fuel? CHECK m21: Ga/Gav skip ALL pairs to END, then E writes
  at END and Ef walks back; the append position is END (fuel is consumed from the right?). If the
  append consumes the fuel pair next to the data instead, then append = write 1x over the first
  00: no walk over fuel, and the fuel-exhausted test = "next pair is END": E's job.
- Placement writes RS (00) + D (11) into fuel: RS over a 00 fuel pair is free (no write).
- Rollback (leftwards from the data end, data/dead -> fuel 00, stop at RS 00): reads before it
  writes, so it stops at the first 00 it reads = RS. OK.
- F-walk at round end turns everything into fuel: with fuel 00 the rewrite is UNIFORM (write 0 on
  every cell), the one case I3 said would allow 1-state walkers; but the F-walk's 4 phases count
  region boundaries to find W, read as pairs, so the gain is in the write, not in the phase count.
- New END: the quiet end today walks to END and turns END into fuel (fuel + 1). With END = marker
  the round end must ALSO move the marker one pair right: + about 2 states.
Estimate: F-walk 8 -> ~5-6 (uniform write, phases kept), rollback 3 -> ~2, G walk shorter only if
appends consume fuel from the left; END move +2. Net about -2..-4 raw. CHECK FIRST (cheap): in
m21, does an append write at END (right end of fuel) or next to the data? (Ga/Gav/Ea/Ef rows.)
I4 CHECK RESULT (m21 lines 34, 48, 162): appends ALREADY consume fuel from the left (the G walk
stops at the first pair with f = 0 = the first fuel pair 01; E tests its v: 1 = fuel -> write the
appended bit, 0 = blank END -> rollback), and fuel + 1 at the round end is done by shifting the
layout left (END never moves, v13/v19). So I4 gains nothing in G/E/placement; the only gain is a
uniform write in the F-walk, but its v/f states stay for the phase count: about 0..-2, and END
would need a written marker (+). I4 REJECTED (net ~0). Added to dead-ends.md.
Remaining from option 2: B1' alone (-4..-6 raw, ~-3..-5 merged): 76 -> ~71-73. Below the 4-state
stop rule of stage C at best; prototype only if the user still wants it after this.
B1' CHECK (before coding, 2026-12-13): blocked by the pair-type budget. C bits are 1c (f = 1) and
unread P bits are 1p (f = 1): the two regions are told apart ONLY by the LB1 separator (11). Putting
C inside P's region without LB1 needs C to have its own pair type; all 4 are used (00, 01, 1x), and
the variant "C bits f = 0" is already dead-ends (rename +2, terminator +2-3, no gain). Interleaving
C with P bits doubles the program walks' period (every P walk must skip C pairs: +1 state per walk).
B1' REJECTED (net ~0). Added to dead-ends.md.
## Option 2 result: exhausted
Every paper lever (B1/B1', B2, B3, I1, I3, I4, L', copy-at-wrap) is ~0 or blocked by the same two
facts: (1) the in-place queue layout, (2) the 4-pair-type budget, both already optimised by the raw
search. A real drop needs a design that changes one of the two at the root: e.g. a 3-cell (triple)
encoding in some regions (8 types; walks get 3 states but phases may merge), or a guest whose
queue does not drift (data consumed and appended on the same side, i.e. a stack/counter guest).
Until then: the raw search (GUI overnight) is the best tool.

## Root-level ideas to design properly (after the token reset; user: "the GUI will not reach 70")
R1. STEP-TRAIL fuel (makes ANY guest garbage-safe). Today G2 forces a queue guest (usage = appends).
    If every guest STEP consumes one fuel pair (a trail), every non-halting run exhausts the fuel,
    so the guest can be anything small: a 2-counter machine, a 2-stack machine on the pair tape,
    a TM-like guest with a local head (no front-to-end carry, no drifting queue). Cost: each step
    must reach the trail end. If the guest's working area sits right next to the fuel (the trail
    IS the right end of the work area), the trail write is local. Question to answer first: a guest
    whose step is local (head moves one cell) and whose space use is the trail: e.g. the guest is
    a small TM simulated directly? (dominance G4 then is trivial: the guest simulates TMs with
    exponential slack). Rollback = erase the trail back to RS. This could replace the 34-state
    microstep AND the drift problem. Biggest open idea; check G1 (every bit string a legal program)
    and D2 (2^(x-2) quick halts) for it.
R2. UNARY regions where only a LENGTH matters. D1 needs only |P| and its top bit; committed only
    contributes its length to the merged program. A unary region (all-1 cells) is crossed by ONE
    state per carried case (skip 1s), not two. Candidates: committed (dead + RS), C (rename makes C
    from merged: only |C| and the count matter?). Check which regions are pure lengths.
R3. Start with x_0 > 0 (P written non-empty by the writer) so that pass 1 needs fewer query ends:
    C0 = 2 bits instead of 3 (x_0 = 2: x_1 >= 6, x_2 >= 40, x_3 >= 2^39, x_4 >= BB). Trade: one C
    bit vs two P bits in the writer; ~0..-1. Low value, only as an add-on.
Order: R1 (could change everything), then R2.
R1 first obstacle (paper, 2026-12-13): a guest step that must also write a trail far away has to
carry the guest's state to the trail and back (one walk pair per guest state: a 15-state guest
would pay ~30 walk states). R1 only pays if the trail is LOCAL to the guest head (e.g. the guest
works on the right end of its area and every step extends it, or the trail is written behind the
head as it moves). Design question for the reset: a universal guest whose every step extends its
own used area by one cell (space = time), with total decoding of arbitrary bit strings.
RESUME HERE after the token reset (2026-12-14 ~05:00).

### R2 check (paper, 2026-12-13): committed region, blocked
Only |P| and its top bit matter (D1), so committed's content is irrelevant; but a 1-state crossing
needs UNIFORM cells (all 1 or all 0). In the pair encoding committed is RS 00 + dead 01 (cells
alternate). All-00 committed (dead := 00) loses the current run's RS (rollback must stop exactly at
the run's left end: dead 00 = committed 00 = RS 00); all-11 collides with data pairs 1d (front pair
10 starts with 1, a skip-1s walker stops inside it). Converting the RS on halt needs a walk back
over the run (+2). Gain at most the 3 F2 states, minus that: ~0. R2 for committed REJECTED.
### R1 variant: a cellular-automaton guest (space = time by construction)
A 1-D radius-1 binary CA (e.g. rule 110) updated by one sweep per generation, the row growing by one
cell per generation into the fuel: the sweep remembers the previous 2 cells (4 states) and writes,
so one generation is ~6-10 states, and the growth IS the fuel use (G2 for free: every endless run
eats fuel). No program region, no cursor, no carry walks: it would replace the 34-state microstep
and the drift. OPEN (decisive, check first after the reset): (a) universality from FINITE seeds on
a quiescent background (Cook's rule 110 needs periodic ether on both sides; a different rule or a
radius-2 rule designed for a quiescent background may be needed: states ~2^(2r)); (b) a halting
event detectable in a sweep (e.g. a marker cell pattern) with D2 (2^(x-2) quickly halting seeds of
length < x: e.g. seeds whose first bit is 0 halt at once by definition); (c) G4 with exponential
slack: a TM -> CA seed encoding of length <= 2^(y-1).
CA guest, first literature pass (web search 2026-12-13): rule 110 (2 states, r = 1) is universal
(Cook) but its proof uses periodic backgrounds; Lindgren-Nordahl: a 7-state r = 1 universal CA;
a TM with m symbols, n states -> r = 1 CA with m + n + 2 states. A 7-state cell needs 3 bits, so a
binary sweep must remember ~6 bits of neighbourhood: ~64 sweep states. TOO BIG unless a 2-state
(rule-110-like) CA is universal from finite seeds on a quiescent background, which the search did
not settle. Also: a TM-simulating CA is active only near the head, so a full sweep per generation
wastes nothing in states but the state count is set by the CA's alphabet. Next check after the
reset: rule 110 from finite seeds (Cook 2004, NKS ch. 11), and 2-state r = 2 rules.
CA guest CHECK RESULT (web, 2026-12-13): rule 110 universality (Cook 2004, MathWorld, NKS p. 689ff)
needs an infinitely repeating ether background (period 14 in space) AND a periodic right side that
carries the cyclic tag productions; no finite-seed / zero-background universality is known. Our
machine would have to generate the ether and the periodic program side at the growing edges each
generation (phase tracking ~14+ states plus the program pattern), on top of the sweep. Rule 110 is
itself an elaborate cyclic-tag interpreter, so interpreting BCT directly (today's microstep) is
cheaper. CA guest (rule 110 form) REJECTED. Remaining form of R1: a guest whose every step extends
its area by one cell with a LOCAL trail (no design yet).
R1 CLOSED (paper, 2026-12-13): (1) G2 is essential, not a design choice: a guest run that loops in
bounded space would stall the ideal run I itself (the enumeration reaches that program), so no
later beep. (2) "Every step uses fresh space near the head" means the head always moves into fresh
cells, i.e. the configuration is copied forward: that is a queue / tag system, i.e. today's BCT.
(3) Non-local trail: 2 walk states per guest state. (4) Zigzag variant (a hardwired small UTM made to
turn only at the ends, extending the tape by one cell per turn, so endless runs eat fuel): U(15,2)
x ~2 for zigzag ~30 + copying w onto the work area ~8-10 + turn/fuel logic ~4 = ~44, versus what it
replaces (microstep 34 + normalise 6 + wrap 4 = 44): no gain on paper.
OVERALL (end of 2026-12-13): every idea checked today is ~0 or rejected; the current architecture
(BCT guest, in-place queue, pair encoding) looks near-optimal for this proof structure. A drop to 70
probably needs a different PROOF STRUCTURE (not only a different machine), e.g. a different way to
emulate the BB oracle than fuel-limited rounds with rollback. Next session: think about that level.
Proof-structure level, first thoughts (2026-12-13, tokens out): what the round/restart costs:
F-walk 8 + round end 3 + writer 10 (re-run every round) + rollback 3 = 24 raw. Ideas to examine:
P1 restart from the first WRONG decision instead of from scratch (fuel only grows, so a rolled-back
program may halt later; everything after it is invalid): saves nothing in states unless the restart
point is free to find. P2 keep the layout across rounds (F-walk only clears the run area, the
writer runs once): the writer's 10 states are already shared with round-start logic (v18/v19),
check how many are round-0-only. P3 fuel as the round number itself (no separate fuel region:
the round counter IS the space bound), merging F-walk with the round end.
RESUME HERE (next session): P2 count (which writer states are round-0-only), then P3.
P2 CHECK (part21.txt, 2026-12-13): REJECTED. The writer runs every round (it resets C := 111,
LB1, Z, S after the F-walk), and in the merged 76 nine of its ten raw states share a class with
other phases (Wv|N3f, Wc1v|Ef, Wlv|Sk, Dv|Xs, Wc0f|D1, Wlf|Q1v, Wc2f|Z1, Wzf|Cur, Wc1f = Xf's
row); only Wzv is alone. The writer costs ~1 merged state: keeping the layout saves nothing.
Lesson: count MERGED costs, not raw ones, before proposing to remove a phase. The F-walk is the
opposite case (Ff1-4, Fv2-4 stand alone, ~7 merged): it is the most expensive restart part.
P3 (fuel = round number, no 4-phase F-walk): the F-walk's phases exist because it must stop at W
and 00 pairs occur inside the used area (dead-ends "blank END with gap 00"); each phase knows which
00s are legal. A cheaper restart needs W findable without phases, i.e. a unique pattern at W:
NEXT: can W be the ONLY place with three consecutive 1-cells (111), so that a cell-level walker
(3 states, no rewrite) finds it, and the rewrite to fuel happens on the way back right?
P3 CHECK: REJECTED. 111 is not unique: C bits are 1c pairs (C0 = 111 gives cells 111111), LB1 and
S are 11, unread P bits 1p, data 11; a unique W pattern would need a new encoding of C/P (pair-type
budget again). The 4-phase F-walk stays.
## End of the 2026-12-13 study
Checked and ~0 / rejected: B1, B1', B2 (blocked), B3, I1, I3, I4, L', copy-at-wrap, R1 (all forms:
step trail, CA / rule 110, zigzag UTM), R2, P2, P3. The 76 looks near a local optimum of this
proof structure. Not yet examined: P1 (partial restart) and genuinely different oracle-emulation
schemes. Concrete open questions for the next session are in this file.
