# Plan: going below N0 = 84 with searched components

Written by Claude under Alon Yuval's direction, 2026-12-12. Builds on
notes/search-existing-machines.md (survey + TODO, 2026-12-09) and notes/dead-ends.md.

User's rules for this phase (2026-12-12):
- Build an orderly plan before starting.
- Before inventing a tool, look for existing software that does it (or something close).
- Learn as much as possible BEFORE running anything heavy on the computer.
- GPU available (RTX 4060 8 GB, CUDA 11.8) for search steps.
- Local commits only; no push before the user announces; never type in Discord.

## Phases and gates
| phase | what | output | gate (who decides) |
|---|---|---|---|
| 0 | this plan | notes/plan-synthesis.md | - |
| 1 | LEARN: answer Q1-Q7 below from the literature and existing code | "Findings" section below, one subsection per question | report to the user; user approves phase 2 |
| 2 | Cheap experiments with EXISTING tools: exact merge of m11, component census of the 84 | numbers + notes | report; decide whether phase 3 is worth it |
| 3 | Component synthesis (microstep first) using an existing synthesiser if one fits, else our own | candidate fragments + tests | report; decide on architecture |
| 4 | New architecture from searched components, paper proof, then Lean | new machine + proof | user approves Spec/Coq change |

Each phase ends with documentation (this file + dead-ends.md) and a local commit.

## Refined plan after phase 1 (2026-12-12) — each step needs the user's go-ahead
**Phase 2a — exact merge with existing tools (hours).** Inputs: m11 table + read sets
(re-collect over more rounds/custom cases first, so no rarely-read entry is missed).
1. Partition minimum: Morse `exact.py` (needs `pip install python-sat`), protect = BEEP, START.
2. Cover minimum (can be smaller): MeMin (C++, build with g++/MinGW if available) and/or Spot
   (Linux; needs WSL or conda) on a KISS2 export (input = bit read, output = write bit + move bit
   + beep flag bit so the beep state cannot merge with anything that is not itself).
3. Lower bound: Reams clique bound (pairwise incompatible states) — tells whether 84 is optimal for
   this design and these read sets.
4. Any gain: check with the harness (lockstep vs ref, beep times), then Lean (state map, or a
   relation for a cover), then Spec/Coq only with the user's OK.
Local environment (checked 2026-12-12): g++ 16.2 (MinGW/WinLibs) + cmake, no make; WSL Ubuntu is
installed (MeMin's Linux binary / Spot could run there); Python 3.13 without python-sat (networkx
present); CUDA 11.8. Installs (python-sat, Spot in WSL) need the user's OK.
**Phase 2b — FireflySentinel-style local search (a day of tooling).** Moves beyond merging:
dissolve a state (redirect incoming arms), neutral 1-edit rewrites, multi-merge. Empirical spec =
our harness (decoded abstract state at every query start + exact beep times for the first R rounds
from blank, plus the custom start cases). Read their `fast_synth_o1.cpp` (MIT) first and adapt
rather than rewrite. GPU only if candidate evaluation becomes the bottleneck. Proof cost: changes
that are not merges must be re-proved in the affected SubPh* files, so prefer changes confined to
one component.
**Phase 3 — redesign the microstep (38 raw states) with Neary-style techniques** (see Q4) and
synthesise/verify small sub-fragments (5-10 states) with a SAT-with-tape encoding (fbSAT-style:
BFS symmetry breaking, incremental state count, CEGIS). Paper design first, measured in the
harness, then proof.
**Phase 4 — architecture**, only if phase 3 shows a component-level gain worth a new proof.
**Ask the community (the user):** whether anyone has a smaller BCT stepper on a pair encoding, and
whether Spot/MeMin has been used on BB machines.

## Research questions for phase 1
- **Q1 Exact state minimisation.** Our merge problem = minimising an incompletely specified
  machine: unread (state, symbol) pairs are don't-cares, merged states must agree on read pairs and
  their successors must merge too (closure). Which existing exact tools solve this (ISFSM
  minimisation literature, SAT-based Mealy minimisers, Morse `exact.py`, Reams
  `minimize_clique.py`)? Can one be used directly on m11 with our read sets?
- **Q2 TM synthesis / AI search.** How were ZF185 (FireflySentinel), Riemann95 (DeepMind
  cryptids, AlphaEvolve?), the Graham 9 (Teruhashisama + Gemini) found? What does the search
  optimise, what is the spec, what runs where (CPU/GPU/LLM)? Is any of it reusable?
- **Q3 Spec-based synthesis of transducers.** Existing SAT/CEGIS tools that synthesise minimal
  finite-state machines from a behavioural spec (DFA identification with SAT, EFSM/fbSAT,
  bounded synthesis, superoptimisers). Is there anything that synthesises a TM fragment from
  input/output tape pairs?
- **Q4 Small universal interpreters.** Neary's thesis / Neary-Woods: design techniques for small
  tag-system interpreters on a binary tape; known lower bounds; how our ~39-state BCT microstep
  compares; whether bi-tag/2-tag would be cheaper for OUR use (program generated by the machine,
  garbage programs must stay sandboxed).
- **Q5 GPU simulators / enumerators.** Existing CUDA TM simulators or enumerators (bbchallenge
  community) that we could adapt for fragment search.
- **Q6 Proof cost.** How others verify searched machines in Lean (bb9-gt-g64-lean, Morse formal/,
  tinycryptids, Palomar, BusyLean). Any generic framework that would make a new machine cheaper to
  prove than our hand-written SubPh*/SubCode route?
- **Q7 Composition theory.** Ben-Amram & Petersen 2002 and related: known overheads for "write n
  then run" and for composing machines; anything that bounds what our writer/bookkeeping must cost.

## Findings (phase 1, 2026-12-12)
Sources were read by web-fetch agents and local pdftotext; claims are as the sources state them,
not verified by running anything.

### Q1 Exact state minimisation — EXISTING TOOLS FIT DIRECTLY
Our merge model (tools/sub100/mergesearch.py, mergeclosure.py: states compatible iff rows agree on
symbols both read, targets identified recursively = closure, BEEP never merged) is exactly
minimisation of an incompletely specified Mealy machine (ISFSM; NP-complete for incompletely
specified machines, polynomial for complete ones). Ready-made exact solvers:
| tool | method | closure | protect beep/start | input | licence |
|---|---|---|---|---|---|
| Morse `native/exact.py` (GregoryMorse/NP-complete) | SAT, pairwise merge vars + transitivity + closure clauses, descending at-most-k, CaDiCaL via python-sat | yes | yes: beep always, `protect=(...)` | Python table `t[q][s] = (w, d, next)` or falsy if unread; `apply_map` re-checks | Apache-2.0 (repo) |
| Reams `tools/minimize_clique.py` (calr3/tinycryptids) | networkx max clique = lower bound, then SAT upward (first SAT = optimal), cadical195 | yes | beep only partial (needs a 1-line patch: forbid any pair with the beep state) | text table | see repo |
| Reams `tools/minimize.py` | SAT with K class vars, 600 s timeout per K | yes | no | text table | see repo |
| MeMin (Abel & Reineke, ICCAD 2015, github.com/andreas-abel/MeMin) | polynomial partial solution + series of SAT problems (MiniSat bundled); "orders of magnitude" faster than older exact tools | yes (ISFSM semantics) | no option (workaround: give the beep state a unique output bit) | KISS2; unread entries = omitted lines; outputs must be binary (encode write+move as bits) | AGPL-3.0 (run only, do not vendor) |
| Renkin et al. 2022 (LRDE/Spot group) | MeMin-inspired exact + simulation-based heuristic | yes | ? | ? | implementation not confirmed |
Plan for phase 2: port m11 + reads_m11.pkl into Morse's table format, run exact.py with
protect=(BEEP, START); cross-check with the Reams clique bound (gives a proof of optimality for the
given read sets) and optionally MeMin. Needs `pip install python-sat` (not installed; ask first).
Caveat: read sets come from finite simulations; any new merge needs the Lean invariant that the
dropped (state, symbol) pairs are never read (as for the 84's 8 half-state merges).
**Important (Renkin et al. 2022, paper read locally):** with don't-cares compatibility is NOT
transitive, so the true minimum is a minimum CLOSED COVER (a state may belong to several classes =
be duplicated), which can be smaller than every closed PARTITION. Our random merger and Morse's
exact.py search partitions only, so "84 is the floor of 6,000 random orders" is not even the
partition minimum, let alone the cover minimum. Exact cover solvers: MeMin (KISS2) and Spot >= 2.10
(Python bindings; Renkin's SAT encoding: s_{q,j} membership, incompatible pairs precomputed and
propagated backwards, closure vars z_{i,k,j}, lower bound from a greedy set of pairwise
incompatible states; 634 benchmarks, faster than MeMin on 457, no timeouts vs 10 for MeMin).
Lean side: a cover needs a simulation RELATION (original state q ∈ class k) instead of a state map;
a modest generalisation of the V3Merge/SubTop merge argument.
"Exact" is relative to the read sets: it does not consider behaviour-changing rewrites.

### Q2 How recent records were found — mostly NOT machine search
- **DeepMind arXiv:2610.22603** (Dos Santos et al., Oct 2026): Gemini pipeline that discovers and
  proves ACCELERATION RULES for given BB(6) holdouts (compress traces into block/exponent form,
  LLM conjectures a rule as Python, test against the simulator, informal proof, Lean proof on
  BusyLean, 72 h agent limit). It analyses machines; it does not design them. Pipeline code not
  released; Lean proofs in github.com/google-deepmind/cryptids (Apache-2.0).
- **Riemann 104 -> 95** (DeepMind cryptids): hand/agent re-design (stage counter kept in a register,
  operand banks permuted so the initializer runs from blank), not a search. Checks: lake build,
  comparator, verify.py (table hash, initializer replay).
- **FireflySentinel ZF192 -> 191 -> 189 -> 187 -> 185 -> 172** (MIT, "written largely by LLM"):
  `synth/fast_synth_o1.cpp` = multi-threaded randomised LOCAL SEARCH over the transition table:
  merge compatible states, DISSOLVE a state (redirect incoming arms), multi-merge, 1-edit neutral
  rewrites, random neutral perturbations, elite pool of 24; objective = number of live states;
  correctness during search is EMPIRICAL (spec test cases with 450-step limit + 120,000-step blank
  start-up run). Spec format: header `N HALT root readSuccess readZero protCount ...`, state
  names, two lines `w d n` per state, then cases `site_id exp_kind exp_q s0 s1` (exp_kind 0 HALT /
  1 EXIT_LEFT / 2 ROOT). Then the Lean proof of the underlying register program is adapted (ZF185:
  one tree node removed, one instruction changed, new calibrated start). Agents (Claude, Gemini)
  drove it; ~12 USD cloud, 96-core VM, ~1.5 h per step; savings of 1-2 states per step.
- **Graham 9** (Teruhashisama + Gemini): no search code or method published; the 7-state core is the
  known champ_231, the 2-state controller hand-added.
Lesson: the "search" that pays is (a) local search on a hand-designed table against an EMPIRICAL
spec, with moves richer than merging (dissolve, neutral rewrites), then (b) a Lean proof that
reuses the structured proof of the design. Nobody synthesises a large component from scratch.

### Q3 Spec-based synthesis — methods exist, scale is small (~5-10 states)
- Hamza & Kunčak (SYNT 2018, Z3): minimal Mealy-like machine consistent with I/O examples; NP-complete
  even for 3 states; 2-3-state targets in < 1 s, random 5-state targets ~0.5 s each, "hard above
  ~10 states". Advice: many SHORT examples beat few long ones; examples at least as long as the
  state count.
- fbSAT (Chukharev & Chivilikhin, github.com/ctlab/fbSAT, Kotlin): scenario prefix tree with a state
  variable per node, BFS-order symmetry breaking (Ulyantsev 2015), incremental SAT upward on the
  state count, CEGIS with a model checker; 6-8-state controllers in seconds to ~1 h.
- tuzz/machine_maker (Ruby, Cook-Levin style TM-from-I/O SAT): "prohibitively slow for all but
  trivial machines". ctlab/DFA-Inductor-py (MIT, PySAT): min-DFA SAT encoder, a template only.
- Nothing synthesises TM fragments with a tape. A TM encoding must unroll time: per example and
  step, state one-hot, head one-hot over a window, cell bits, frame axioms; ~Σ_e T_e(|Q|² + |Q|W)
  clauses; BFS symmetry breaking; CEGIS (synthesise on few tapes, simulate on many, add failures).
  Realistic: fragments of ~5-10 states with tens of short examples. The 39-state microstep would
  have to be decomposed into sub-fragments (the per-walk pieces are already 2-3 states each, so
  the gain must come from re-designing interfaces, not from synthesising walks).

### Q4 Small universal interpreters — Neary's thesis (read locally from the gwern PDF)
U(15,2) (Table 6.2.14, p. 102; re-simulated by the reading agent on Example 5.2.1, it works;
p. 105 "(u10, c)" looks like a typo for b) interprets BI-TAG systems in 15 states / 29 rules.
- Encoding = PAIRS (flag, type) like ours: cc untouched transparent, cb untouched counted unit,
  bc/bb touched. Symbols are unary runs of cb; productions padded to a constant stride so the
  production index is linear in the symbol (unary indexing by marking: each unit of the read symbol
  marks one table entry, target = first unmarked entry).
- States: u1-u3 right scan for the cell pattern "cc" (ignores pair alignment) — consume a unit
  (ccb -> cbc) or append at the tail (ccc -> print cb); u4-u6 indexing left scan; u7-u11 print
  phase reads the next codeword of the chosen production on a LEFT scan, u12-u13 second print
  scanner; u14-u15 restore = one right sweep unmarking, which also stops at the next data symbol.
- Deletion = consumed cells become transparent; nothing is compacted (the queue drifts right).
- Halting is free (index overshoots the table into an undefined pair). Ill-formed input: no
  sandboxing (overshoot loops forever marking blank pairs) — consistent with our dead-end entry.
Techniques that save states (thesis §3.2, §6.2, §6.3, Ch. 7):
1. Scanners that look for CELL PATTERNS ignoring pair alignment (no v/f parity states).
2. One shared scanner dispatching on the pattern where it stops (consume / append / phase end).
3. Read on left scans, write on right scans; a long scan carries at most one bit of choice.
4. Transparent consumed cells, no compaction (we already do this: dead pairs 01).
5. Marked-prefix pointer + one 2-state restore sweep that also seeks the next item (our wrap is
   similar: WL/WLv/WM/WMv).
6. Separator recycled as the next start marker; parity of runs as a sentinel; padding to strides.
7. "One group of instructions should serve several operations" (§6.3).
Lower bounds: 2-symbol universality is open for 4-14 states; nothing for non-halting machines.
Reading agent's estimate (its own, not from the thesis): a BCT interpreter built with 1-3 and 5
could need ~15-22 states vs our 38 raw. Treat with caution: our microstep also handles fuel,
rollback at END, the cycle end and garbage programs, and dead-ends.md already rejected merging the
a0/a1 walks because x must be carried from the cursor to the data end (technique 3 still carries
one bit). The concrete new levers vs our design are 1 (alignment-free patterns: each of our pair
walks costs 2 states; a pattern scanner may serve several walks) and 2 (shared scanners).
This is the biggest potential gain found (microstep 38 -> ~20-25 would give ~65-70 overall).

### Q5 Simulators / GPU — nothing on GPU exists
No CUDA/GPU TM simulator or enumerator found (benbarsdell/busy-beaver C++ BSD-3, sligocki/busy-beaver
MIT Python/C++, bbchallenge-seed Go, quick_sim.cpp of int-y1/busy-beaver-cpp). A GPU evaluator
would be our own code. Natural use: evaluate many candidate tables x many test cases in parallel
(FireflySentinel-style local search runs 8 CPU threads; a GPU batch evaluator could replace that).

### Q6 Proof frameworks
- BusyLean (int-y1/proofs, MIT): Mathlib `Turing.Tape`, step/multistep lemmas, `step`/`execute n`
  tactics, list-power tapes and block-repeat lemmas (`l1 ⊢* l2` ⇒ `l1^n ⊢* l2^n`). Nothing for
  beeping. Our own SubLay/SubZip infrastructure (zc, `stp`, walks) is at least as strong for our
  layout; no reason to switch.
- Palomar registry (palomar-registry.org): pinned public commit, Comparator checks Challenge.lean vs
  proof, allowed axioms, Lean kernel + an independent kernel, LLM check of statement fairness,
  formalization.yaml disclosure. Morse registered 15 beeping machines there. Possible future venue
  for our result (the user decides).
- Proof cost lesson (ZF185, Riemann95): the record holders keep a STRUCTURED proof (register program
  + simulation) so a small table change only touches a few files. Our 84 proof is per-phase
  (SubPh1-4, SubCode): a merge-only change is cheap (state map), a changed transition is not.

### Census of the 84 (m11 raw design, 100 states before 16 merges; counted from tools/sub100/m11.py)
microstep 38 (cursor read 4, three 2-state skip walks x 3 cases, delete/append, G/E append walk,
B1-B4 return walks, Zv/Zf/Sk) | writer 13 | query end 11 | F-walk 8 | normalise 6 | rename 6 |
placement 4 | quiet end 4 | wrap 4 | dec 3 | rollback 3. Most states are 2-state pair walks
(one v-state, one f-state); the design is a chain of walks between region markers.

### Q7 Composition / number writing — not found in readable form
Ben-Amram & Petersen 2002 is paywalled; Ben-Amram-Julstrom-Zwick 1996 (docs.bbchallenge.org) is a
scanned PDF (no text layer). Andreev 2017 (Kolmogorov) works in bits, not states. Low priority:
our writer is already small (n + const by padding).

## Summary of phase 1 (for the user)
1. Exact merging: ready-made tools exist (Morse exact.py, Reams clique, MeMin, Spot). Our 84 was
   never checked against an exact minimum, and covers (state duplication) can beat partitions.
2. Nobody "searches" machines from scratch: record breakers do local search (merge / dissolve /
   neutral edits) on a hand design against empirical tests, then adapt a structured Lean proof.
3. Spec-based synthesis with SAT works only for ~5-10-state fragments.
4. Neary's U(15,2) uses our exact pair encoding and interprets bi-tag in 15 states; its
   alignment-free pattern scanners and shared scanners are the strongest idea for our 38-state
   microstep.
5. No GPU TM tools exist; a GPU evaluator would be ours (only if phase 2b needs it).
6. BusyLean/Palomar give nothing we lack for proofs; Palomar is a possible venue later.

## Sources (phase 1)
- MeMin: https://embedded.cs.uni-saarland.de/MeMin.php , https://github.com/andreas-abel/MeMin
- Renkin et al. 2022: https://arxiv.org/abs/2206.10228 (Spot >= 2.10)
- Morse: https://github.com/GregoryMorse/NP-complete (native/exact.py, native/dcmin.py)
- Reams: https://github.com/calr3/tinycryptids (tools/minimize.py, tools/minimize_clique.py)
- DeepMind: https://arxiv.org/abs/2610.22603 , https://github.com/google-deepmind/cryptids
- FireflySentinel: https://github.com/FireflySentinel/busy-beaver-llm-experiment (ZF185/synth)
- Teruhashisama: https://github.com/Teruhashisama/bb9-gt-g64-lean
- Hamza & Kuncak: https://arxiv.org/abs/1710.09208 ; fbSAT: https://arxiv.org/abs/1907.03285 ,
  https://github.com/ctlab/fbSAT ; https://github.com/tuzz/machine_maker ;
  https://github.com/ctlab/DFA-Inductor-py
- Neary thesis: https://gwern.net/doc/cs/computable/2008-neary.pdf ; survey arXiv:1110.2230
- Simulators: https://github.com/benbarsdell/busy-beaver , https://github.com/sligocki/busy-beaver ,
  https://github.com/bbchallenge
- Lean: https://github.com/int-y1/proofs (BusyLean), https://palomar-registry.org/about
- Not readable: Ben-Amram & Petersen 2002 (paywall), Ben-Amram et al. 1996 (scanned PDF at
  docs.bbchallenge.org/papers/Amram1996.pdf).

## Direction change (user, 2026-12-12)
The user asked to design a NEW compact machine from scratch first (not shrink the 84), and to use
evolutionary search where it fits (components with clear specs, GPU; final local search on the
whole design), then exact merging last. Approved order: (1) hard requirements from the proof,
(2) 2-3 architecture sketches on paper with state estimates + list of components suited to
evolution, (3) prototype in the DSL + harness, (4) component evolution (GPU) + whole-machine local
search + exact merge, (5) Lean. Phase 2a/2b on the old 84 are dropped (exact merger only as a
sanity test of the tool).
Estimate given before starting: conservative 74-78, central ~62-68, optimistic 55-58, below 50
~10 %; any improvement ~80 %. Time: paper hours, prototype ~1 day, GPU evolution tooling ~1 day,
Lean 1-3 days.

REVISED (same day, after re-reading notes/sub100.md): Neary's tricks were already studied on 2026-12-06 and are largely in the 84. See notes/design-v12.md section 5: cheap levers only ~78-82; ~65-72 needs a new idea on the pair-type budget (L2) or the region structure (L3/L4).
