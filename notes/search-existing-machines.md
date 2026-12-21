# Search: existing small machines relevant to lowering N0 below 84

Written by Claude under Alon Yuval's direction, 2026-12-09. Nothing built; literature and
record-table survey only. Sources were read through web fetches; machine strings and claims are as
printed by the sources (most entries are self-reported and NOT independently verified).

## Motivation
BB vs Graham's number went 64 -> 9 states (2010-2026) mostly by SEARCH + small controllers, not by
engineering. Question: can similar ideas lower our N0 = 84 (BBB(N) > BB^[BB N](N))?

## 1. Graham's number record (bbchallenge wiki "Graham's_number")
- Bounds: 6 <= NG <= 9. History: 91, 72, 64 (2010), 25, 24, 23, 22, 19, 18, 16 (Nagaj 2021),
  14 (Racheline 2024), 13 (Mar 2026), 10 (Ketchersid Oct 2026), 9 (Teruhashisama Nov 2026).
- 9-state machine P6_G64 `1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH---`
  (repo Teruhashisama/bb9-gt-g64-lean, ~3,300 Lean lines, std axioms, AI-assisted):
  A..G = the KNOWN 7-state engine champ_231 (clearing a length-k sequence gives a counter >= 3↑^(k-1)5);
  H, I = 2-state mod-3 controller that rebuilds a sequence from the counter; halting forced by a
  descending 3-adic valuation. Growth ~ f_{ω+1}. Proof = parameterised configuration rules + round
  induction (same style as our CurB/walk lemmas).
- Ligocki's analysis of Nagaj's 16: components Doubler 4, Ackermann 10, Expandal 12,
  Multiexpandal 15, Setup 1 (each level = previous level iterated).
- Lesson: found engine + tiny controller. BUT Graham is computable: a pure growth engine suffices.
  Our target is uncomputable, so the machine must contain something universal (dovetailing over a
  Turing-complete guest). A growth engine alone can never be enough.

## 2. Beeping Busy Beaver records (wiki "Beeping_Busy_Beaver", edited 8 Dec 2026)
- BBB(1..4) = 1, 6, 55, 32,779,478 (4: Coq). BBB(5) > 10^14006 (Drozd) and probably much more
  (4 probviously quasihalting cryptids, e.g. Mother of Giants `1RB1LE_0LC0LB_0LD1LC_1RD1RA_1RC0LA`).
- BBB(2,4) = 205,770,076,433,044,242,247,860 (Carrino, Rocq), BBB(3,3) > 10↑↑10↑↑10↑↑3.5.
- The page cites our N >= 400 result (to be updated to 84 by the community).
- Consequence: the true threshold is >= 5 (BBB(4) is known and tiny). Nothing better is provable
  without settling BBB(5)-level questions.

## 3. Universal machines (wiki "Universal_Turing_Machine"; Neary-Woods)
| type | size | simulates | note |
|---|---|---|---|
| standard | 15x2 | bi-tag systems | `0RB1RA_1RC1RA_0LG0LE_0LF1LE_1RA1LD_1LD1LD_0LH1LG_1LI1LG_0RA1LJ_1LK---_0RL1RN_0RM1RL_0LB1RL_0LC0RO_0RN1RN` |
| standard | 9x3, 6x4, 5x5, 4x6, 3x9, 2x18 | bi-tag / tag | |
| weakly | 6x2 `0LA1LB_0LF0LC_0RB1LC_1RE0RF_1LD1RD_1LA0RD`, 3x3, 2x4 | Rule 110 -> cyclic tag | needs infinite repeated words on both sides; does not halt |
- Invalid-input behaviour is documented nowhere. Our dead-ends already rejected U15,2 / Rogozhin
  24,2 as the guest: garbage codes loop in bounded space or leave the sandbox, which breaks our
  "infinite run => unbounded space/fuel" argument.
- Weakly universal machines need an infinite background: impossible from a blank tape unless the
  machine generates it lazily (extra states).
- Our BCT microstep is ~39 states (v6 count) inside the 84; the 15x2 UTM is not a drop-in
  replacement (needs a bi-tag encoding of every guest, halting convention, sandbox).

## 4. Conjecture machines (wiki "Cryptids", edited 7 Dec 2026) — size landmarks
- Universal-search machines (contain an interpreter/proof checker): ZF 185 (FireflySentinel, based
  on Chang's ZF192, Lean), NF 161, PA 184 (Glazer, paper) / 196 (Chang, Lean, "proof-command search"
  with a register program inside), Riemann 95 (DeepMind, register-style, operand banks, 3,634-step
  initializer from blank). All far above 84: as far as found, **our 84 is the smallest known
  2-symbol machine that dovetails over a Turing-complete guest**.
- Arithmetic Π2 beepers (no universality): Fermat primes BBB(16), Mersenne BBB(14)/(22),
  Sophie Germain BBB(17), twin primes BBB(18)/(19) (Reams, Morse), Collatz BBB(17).
- Growth/Collatz cryptids: Hydra BB(9) compiled, Antihydra BB(6), 5n+1 BB(9).
- Other models: BB_PT (2-tag) size 11 >= 196,841; Fractran BBf(22) Fenrir (Yuen + Claude);
  BBλ(179) (lambda calculus).

## 5. Tooling / tricks from other projects
- **Gregory Morse (GregoryMorse/NP-complete):** counter-program compiler 1371 states (walking 43%,
  DEC 46%), native designs: 4-symbol logical machine -> pairs (B=00, M=01, 0=10, 1=11) with
  pair-skip / known-symbol / known-cells / write-skip, then greedy don't-care merge (`dcmin.py`)
  and an EXACT SAT minimum partition (`exact.py`, CaDiCaL): 285 -> 278, 301 -> 295, 296 -> 291
  (2-3 % below greedy). Beep and halt states protected.
- **Charlie Reams (calr3/tinycryptids):** hand designs + `minimize_clique.py` (SAT/clique merge of
  states that never disagree on a used transition), "pseudo-round seed" saves 2 states, scanners that
  count zeros instead of parsers, Lean proofs per machine, binary counter with marker bits.
- **Teruhashisama:** reuse of a found engine; Lean proof by configuration rules.

## 6. What this tells us
- The Graham-style "found engine" idea applies only to the parts of our machine that are pure
  bookkeeping (counters, fuel growth, iteration of g), not to the guest interpreter.
- Our merges came from 6,000 RANDOM merge orders (floor 84). Others use an exact SAT search with
  don't-cares; this was never tried on m11 and is the cheapest concrete lead.

## TODO (ideas, ordered by expected value / cost; none started)
1. [ ] **Exact SAT minimisation of m11** (Morse `exact.py` / Reams `minimize_clique.py` style):
   compatibility graph from the recorded read sets (tools/sub100/reads_m*.pkl), protected beep
   state, minimum clique cover / partition. Expect 0-3 states. Cost: hours. Proof impact: the merge
   proof already handles a state map (V3Merge-style), so a new partition reuses it.
2. [ ] **Measure the 84 by component** (microstep, writer, query end, rename, F-walk, rollback,
   wrap) and write the table into notes/sub100.md: where would a found sub-machine help most.
3. [ ] **Search for a smaller BCT microstep:** specify the microstep as an input/output relation on
   pair-encoded tapes and run a bounded exhaustive/SAT search for a k-state fragment (k < current).
   Graham-style "find the engine". Cost: a day of tooling; a positive result needs a new proof.
4. [ ] **Re-check the guest model:** 2-tag (Post tag) or bi-tag vs BCT interpreter cost on paper;
   read dead-ends first (fixed universal tag rejected, Fractran rejected for exponential codes).
5. [ ] **Pseudo-round seed / initializer tricks** (Reams, Riemann95 "operand banks permuted so the
   initializer runs from blank"): compare with our start-mid-writer trick; maybe 1-2 states.
6. [ ] **Morse pair-encoding tricks** (pair-skip, known-symbol, write-skip): check which ones m11
   does not already exploit.
7. [ ] **Fuel / iteration bookkeeping as a found engine:** our iteration of g and the P/C counters
   are pure growth bookkeeping — the place where a champ_231-like engine + controller could
   replace hand-built counters, if the dominance proof can use a faster-growing fuel.
8. [ ] **Read the Lean proofs** of bb9-gt-g64-lean, tinycryptids, Morse formal/ for proof-engineering
   ideas (accelerated rules), to make any future smaller machine cheaper to verify.
9. [ ] Not pursued: weakly universal 6x2 (needs infinite background), lambda/Fractran
   (interpreter on a TM tape far larger than BCT).

## Sources
- https://wiki.bbchallenge.org/wiki/Graham's_number
- https://github.com/Teruhashisama/bb9-gt-g64-lean
- https://www.sligocki.com/2022/07/11/bb-16-graham.html
- https://wiki.bbchallenge.org/wiki/Beeping_Busy_Beaver
- https://wiki.bbchallenge.org/wiki/Cryptids
- https://wiki.bbchallenge.org/wiki/Universal_Turing_Machine
- https://wiki.bbchallenge.org/wiki/Generalized_Collatz_Function
- https://wiki.bbchallenge.org/wiki/Post_Tag_System
- https://wiki.bbchallenge.org/wiki/Fractran
- https://github.com/GregoryMorse/NP-complete
- https://github.com/calr3/tinycryptids
- https://github.com/jamesyc/BusyBeaver/tree/main/PA196
- https://github.com/google-deepmind/cryptids/tree/main/artifacts/riemann_95
- https://www.arxiv.org/abs/0707.4489 (Neary-Woods weakly universal)

## Better plan (agreed direction, 2026-12-09; resume "next week", user's tokens permitting)
Estimate given to the user: SAT merge alone 81-83 (~60% that anything drops); improvements inside
the current architecture 70-78 (~50%); new architecture with searched components 50-65 (~20-25%);
central estimate ~70; below 50 no known route. Caveat: my past floors (200, 1000) were too
pessimistic.

Diagnosis: the 84 was DESIGNED by hand; the computer only merged states at the end. Recent record
breakers (Graham 9, ZF 192 -> 185, Riemann 104 -> 95, Morse exact SAT) let the computer SEARCH
against a human-written spec. Our real sub-problem is a tiny universal interpreter (the BCT
microstep, ~39 of 84 states), which has its own literature we have not read.

### New knowledge sources (study before building anything)
1. Turlough Neary, PhD thesis "Small universal Turing machines" (2008), and Neary & Woods survey
   "The complexity of small universal Turing machines" (2009/2011, arXiv:1110.2230): how to
   minimise a tag-system interpreter on a binary tape (15x2 bi-tag UTM; input encodings exploiting
   the machine structure). Related: Rogozhin, Kudlek, Margenstern.
2. Automated synthesis tools (most important):
   - FireflySentinel ZF185: github.com/FireflySentinel/busy-beaver-llm-experiment
     (synth/fast_synth_o1.cpp).
   - Google DeepMind cryptids: github.com/google-deepmind/cryptids (riemann_95, compressed from
     Riemann104; probably evolutionary search).
   - Gregory Morse: GregoryMorse/NP-complete native/exact.py (SAT exact partition), dcmin.py,
     compile2.py.
   - General: superoptimization (Massalin), CEGIS / SAT synthesis of finite-state machines.
3. Ben-Amram & Petersen, "Improved bounds for functions related to busy beavers" (2002) (and
   Ben-Amram, Julstrom, Zwick 1996): cost of composing machines (write n, then run): ideas for a
   cheaper writer / bookkeeping.
4. Stefan O'Rear's NQL and James Chang's ZF192 / PA196 (github.com/jamesyc/BusyBeaver): how ZF
   went 432 -> 185: interpreter compression methods.
5. The community (the USER asks; I never type in Discord): Morse, Reams, Chang compress such
   machines daily. Example question: "does anyone know a BCT stepper smaller than X states on a
   pair encoding?"

### Plan order
1. LEARN (a few hours, cheap in tokens): Neary thesis + FireflySentinel / DeepMind / Morse tools.
   Goal: how they search, not only what they found. RECOMMENDED FIRST STEP when resuming.
2. BUILD OUR OWN SYNTHESISER: input/output spec for one component (start with the microstep),
   then SAT or evolutionary search.
3. Only then design a new architecture from searched components.
The TODO list above (SAT merge of m11 etc.) stays valid; TODO 1 can run alongside step 1.

### Hardware for the search phase (user, 2026-12-09)
The user has a GPU and allows using it for search steps: NVIDIA GeForce RTX 4060, 8 GB, driver
610.60, CUDA toolkit 11.8 (nvcc). Good fits: brute-force/evolutionary search of small TM fragments
(many candidate machines x many test tapes in parallel, bbchallenge-style simulators), fitness
evaluation for evolutionary synthesis. SAT solving stays on the CPU.
