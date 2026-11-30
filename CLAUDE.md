# BBB Lean formalization — project context

Language: talk to the user in Hebrew. Code and comments in English.

## Goal
Formalize in Lean 4 (+ Mathlib) a direct, constructive proof that the Beeping Busy
Beaver function BBB dominates every function computable by a Turing machine with a
BB oracle. Long-term: get explicit constants a, c with BBB(a·n + c) ≥ BB₁(n), which
would give an explicit N for statements like "BBB(n) > BB(BB(n)) for all n ≥ N".

## The user's construction (agreed design)
- A "super machine" S has an oracle for BB(k).
- A plain beeping machine B simulates S without the oracle:
  - When S queries BB(k), B branches: one branch per k-state machine M_i, assuming
    "BB(k) = runtime of M_i". A branch only becomes active once M_i halts.
  - All k-state machines and all active branches run by fair dovetailing (rounds).
  - When some M_j halts with a larger runtime, every branch (with its whole subtree)
    that relied on a smaller value is pruned.
  - B beeps ONLY when a simulated S on an active branch halts (not when ordinary
    machines halt).
- Ties (two machines with equal runtime) need no tie-break rule: both branches are
  identical correct simulations; only finiteness of beeps and the lower bound matter.
- Why it works: the BB(k) champion halts last among k-state machines, so when the true
  branch activates, all its activated siblings are already pruned. Finitely many
  machines per query ⇒ finitely many prunes ⇒ finitely many beeps. Last beep comes
  after the true simulation of S halts.
- Output of S is in unary ⇒ S runs ≥ f(n) steps ⇒ last beep ≥ f(n). No artificial waiting.

## Key simplification (found 2026-11-28, see proof.md)
- Branch active at round t ⟺ each answer equals g_t(k) = max runtime of k-state
  machines halted within t steps. So the live tree is a single run S^{g_t};
  beep when a new answer-list completes S. Proof only needs g_t → BB on the
  finitely many k the true run queries.

## Status (2026-11-28)
- Lean 4.36 + Mathlib installed (elan in ~/.elan). `lake build` passes.
- BBB/Oracle.lean: abstract model fully proved (`main`, `main_concrete`), only
  standard axioms.
- BBB/TM.lean: real TMs, BB, BBB; `BBB_ge` proved modulo explicit hypothesis
  `hB` (compilation obligation: an (n+c)-state beeping TM `Realises` abstract B).
  champ2 sanity check: halts at 6. Remaining: discharge `hB`; S as a real oracle TM.
- BBB/Compute.lean: computable `approxC = approxOf rtsTM`, `beepB ↔ Beep`.
  #eval: approxC t 2 = t for t ≤ 6 then 6; S without waiting beeps at 1..6,
  S counting down the answer beeps only at 8.
- BBB/GTM.lean: machines with any finite state type; renumbering to Fin n proved
  behaviour-preserving; `BBB_ge_of_GTM` = hB in compiler-facing form.
- DECISION (2026-11-28): drop the Mathlib-chain route — Mathlib has no
  Primcodable for function types (TM k), and its chain gives eval-level results,
  not beep timing. Instead: own verified compiler to GTM (also yields explicit c).
  Roadmap: L1 GTM combinators (seq/branch/loop, state count additive, step
  simulation lemmas) → L2 tape routines with pre/post specs (unary/binary
  counters, copy, compare) → L3 universal sub-machine simulating encoded k-state
  TMs for t steps → L4 B program (round loop, approxC, run S, compare, beep) and
  S as concrete oracle TM → discharge hB.
- BBB/Frag.lean (L1, done): `Frag Λ E` (labelled exits), `Runs` spec (exact
  step count, no early exit), `wire` (seq/branch), `loop`, `atom`, bridge
  `toGTM` (exit = halt). Next in L1: track beep-state visits through
  combinators (needed for `GRealises`), and non-terminating top-level loop.
- BBB/Rounds.lean (done): `topM` = writer + body + beep/back states; exact beep
  times proved; `BBB_ge_of_body`: hB reduces to (writer with n+cw states) +
  ONE n-independent `Body : Frag Λ Bool` with round spec
  Runs (T t) → (T (t+1)), exit = beepB S (inp n) t.
- Body plan (speed irrelevant ⇒ unary everywhere):
  L2 counter machine (regs in unary, register i = column i of blocks of width R:
     cell b*R+i = (b < reg i); no shifting) → Frag, proved per op (inc/dec/test)
     + seq/while via wire/loop.  File BBB/CM.lean.
  L3 Mathlib `Nat.Partrec.Code` → counter program (Nat-level proof, scratch regs
     return to 0).  L4 round function (n,t,prev) ↦ (n,t+1,new) and beep bit are
     Primrec (needs list-based TM semantics ≡ function-tape semantics; S must be
     a concrete oracle TM).  Writer: n states writing unary n + fixed init code.
- BBB/CM.lean (L2 DONE): column layout `tapeOf`, inc/dec/test fragments,
  `Prog R` (inc/dec/seq/loop), `Prog.compile_correct` (Eval ⇒ Runs).
- BBB/Body.lean (DONE): writer (n+2 states, ones n = tapeOf (raw R n)),
  `BBB_ge_of_progs`: hB ⇐ init program Pi (run once inside writer) + round
  program P + flag f, with register sequence r: Pi: raw R n ⇒ r 0;
  P: r t ⇒ r', r (t+1) = r' with f decremented, (0 < r' f) = beepB t.
  NO tape reasoning left — only counter-program semantics.
- L3 DONE: BBB/NProg.lean (NProg, toProg_eval, addTo/clr/copy/ite, frame),
  BBB/Arith.lean (ltF, mulAdd, pairInto, nextP/unpair loop; tactic `regs_ext`:
  omega BEFORE simp [*], else hyps like x = x+2 make simp loop),
  BBB/CodeC.lean: `compileC_eval : ∀ c, CSpec c` — verified Code → NProg
  (base reg b, `Clean b r` invariant). Lesson: normalize register files with
  `Eval.cast` to canonical forms (stP/stQ/stR/stS) or terms blow up.
- BBB/Final.lean DONE: `BBB_ge_of_codes` — given Codes cInit (n ↦ st n 0) and
  cRound (st n t ↦ pair bit (st n (t+1)), bit = beepB S (inp n) t) there is c
  with BBB(n+c) ≥ runtime. Uses Mathlib Hermite (Int.sum_range_add_ediv).
- L4 DONE (BBB/TMCode.lean, BBB/Prim.lean, BBB/Run.lean): **`BBB_ge_POM`**:
  ∀ primrec oracle machine S (Cfg = ℕ) and primrec inp, ∃ c, ∀ n F res,
  run S.toOM BB F (inp n) = some res → res.1 ≤ BBB (n + c). Fully proved.
- BBB/Example.lean DONE: **`BBB_gt_iterBB : ∃ N0, ∀ N ≥ N0, BB^[BB N] N < BBB N`**
  (POM that only QUERIES G j = BB^[BB j] j for j ≤ 2n and halts; N0 = 2c).
  Whole project: no sorry, axioms = propext, Classical.choice, Quot.sound.
- BBB/OTM.lean DONE (2026-11-28): literal oracle TMs `OTM q` (binary work tape +
  binary query tape, zippers; δ : state → work sym → query sym → halt | step | query r;
  query: k = #ones on query tape, next step query tape = unary BB(k), head on first 1).
  `BBB_ge_OTM`: ∀ M, ∃ c, runtime of M^BB on unary n ≤ BBB(n+c). Via `PrimData`
  (primrec step data on any Primcodable cfg type ⇒ POM, `run_toPOM`), finite tables
  primrec by `Primrec.dom_finite`. Open item (2) below is now closed.
- EXPLICIT CONSTANTS DONE (2026-11-28): BBB/Cert.lean (`Cert f` = Code + proof
  eval = f, as data; combinators comp/pair/prec/iter/loopR/bex, arithmetic, div/mod/pow,
  Pred + ite), BBB/CertTM.lean (binary-number tapes `bin`, `nstepN`, `approxC'`),
  BBB/CertRun.lean (`CPOM` = POM + certs; numeric run `stepN`/`curN`, `roundC`,
  `initC`), Final.lean now gives explicit `cOf cI cR` (via `nsize`, `card_St`),
  BBB/Explicit.lean: `BBB_ge_CPOM` (c = `S.const inp cinp`) and
  **`BBB_gt_iterBB_explicit : ∀ N ≥ 2 * cIt, BB^[BB N] N < BBB N`**.
  #eval: cIt = 137947743620, so N0 = 275895487240. Round code: 3.6M nodes, W = 126.
  Size drivers: unary column registers (each op = 3R..4R states, R = 151) and
  Code-level arithmetic. A smaller N0 needs a hand-optimised compiler/program.
  `cIt_value : cIt = 137947743620` by native_decide (kernel `decide` too slow on the
  3.6M-node tree); `BBB_gt_iterBB_numeric : ∀ N ≥ 275895487240, …` uses it. Idea for a
  kernel proof: prove nsize∘compileC is a structural sum over Code (independent of base
  reg b) so the kernel's whnf cache exploits sharing.
- CONVENTION CHECK DONE (BBB/Lit.lean): literature (bbchallenge wiki, Coq BBB(2..4)
  proofs) = designated beep state, score = (0-based index of last config in beep
  state) + 1. Ours scores the index itself, so `BBBlit_eq : BBBlit n = BBB n + 1`;
  `BBBlit_gt_iterBB_explicit`. #eval: champions give last index 5 (BBB(2)=6) and 54
  (BBB(3)=55). BB convention (halting transition = a step) matches the wiki.
  The beep-TRANSITION variant (BBB(2)=8) is a different function, not covered.
- KERNEL VALUE DONE (BBB/Count.lean): `nsize_mul` (nsize R p = R * nsize 1 p),
  `csz` structural count, `nsize_compileC`, `cOf_eq` → `cIt_value_kernel` by
  `decide +kernel` (seconds; sharing). `BBB_gt_iterBB_numeric`,
  `BBBlit_gt_iterBB_numeric : ∀ N ≥ 275895487240, …` — standard axioms only; no
  native_decide anywhere. c = R * (csz-ish) with R = 151.
- SHRINK DONE (2026-11-28): c 137,947,743,620 → 69,623,756, N0 = 139,247,512 (now lower, see ANSWER BOUND)
  (`cIt_value_kernel`, `BBB_gt_iterBB_numeric`, `BBBlit_gt_iterBB_numeric`).
  How: Cert.ifz (prec-based branch, each arg once), ite/isZero/andP/orP/notP via ifz,
  eqP/ltP/max via ap2 on projections, `letC` (n ↦ g (pair n (v n))) to compute
  digit / approx / curN once, `half` for /2,%2, `step2` (firstC with one simulation),
  example certs dispatch on phase via pred. Now R = 13+63+12 = 88; round csz 788,576
  (approx 365K: nstep 266K incl. digit 117K; divmod2 38K uses eq2 25K — next lever:
  divide by succ with `d - r = 0` test). Floor is set by Code primitives
  (left/right 343, prec 1009, id 1029 per R).
- DEFINITION AUDIT DONE (BBB/Coq.lean, AUDIT.md): transliteration of carrino/Coq-BBB4
  BBB4_Statement.v/BBB4_Spec.v (generalised to Fin n): CTM, Tape, step, stepn, InitES,
  VisitsAt, QuietAfter, Attains, BBB_is; plus BB_is (halting time = first index with
  no config). Proved: `corr_at` (our cfgAt ↔ their stepn), `BBBlit_is`, `BB_is_BB`,
  uniqueness, and **`Coq.main_coq`**: stated ONLY with BB_is/BBB_is:
  ∀ N ≥ 112607096, bb^[bb N] N < B. Trusted base ≈ 60 lines at top of Coq.lean.
- Open: (1) explicit c / N0 (c comes from Mathlib exists_code — needs an explicit
  Code and state counting; likely astronomically large; a hand-optimised
  compiler would be needed for a meaningful number). (2) POM ↔ literal oracle
  TMs with query tape not formalised (standard; example machine is a POM).
  (3) BBB convention: beep = being in beep state at time τ (τ = 0 counts).
- (old) L4 plan: show round function computable ⇒ codes via
  Nat.Partrec.Code.exists_code. Plan: TM k as base-4(k+1) digit codes
  (tmOfCode/codeOfTM, surjective), zipper tape (l, a, r) simulation ≡ cfgAt,
  approxC via List.range/foldl, `run` as iteration of a step on states,
  S given with Cfg = ℕ and computable kind/nxt/qk/cont.
- (old) Next (L3): macro library (clear/move/copy/add/mul/compare/pair/unpair, ℕ-indexed
  regs then Fin R), compile Mathlib `Nat.Partrec.Code` (base-register scheme:
  input/output at reg b, scratch > b zero before/after) with eval correctness.
  (L4): round function g(n,t,prev) Primrec, assuming S given by Primrec step
  data on ℕ codes; approxC Primrec via ℕ-encoded k-state TMs.
- (old, superseded) Plan for `hB` (existence of c): B = small hand-written TM loop
  "t:=0; loop { if beepB t then beep; t++ }" + beepB compiled via Mathlib's
  verified chain (Partrec → TM2 → TM1 → TM0 → Bool alphabet, ToPartrec.lean,
  StackTuringMachine.lean, PostTuringMachine.lean). Needs: beepB Computable
  (assuming S's step is), and step/beep-preserving (not just eval) simulation.
  Gives c but not small; explicit small c needs own compiler later.
- User target later: explicit N for f(n) = BB iterated BB(n) times.

## Oracle convention (agreed)
- Separate query tape. S writes k in unary (k ones), enters query state `q?`;
  next step the query tape holds BB(k) ones, head at start, state = return state r.
- In Lean: δ(state, symbol) returns either an ordinary action (write, move, next state)
  or "query with return state r".

## Concrete example to implement first (as `#eval`)
- S: writes `11` on query tape → q? (gets BB(2)=6) → query again with 6 ones
  (gets BB(6)) → copies result to work tape, erases one at a time, halts.
  (Dependent second query, to exhibit pruning of a whole subtree.)
- Toy timeline for a single query BB(2) with representative machines:
  M₁ halts at 1, M₂ at 3, M₃ = 1RB1LB_1LA1RZ (champion) at 6, M₄ never halts.
  Branches [1],[3],[6]; 3 beeps; last beep after S with v=6 halts.

## Plan
1. Definitions: ordinary TM, super machine (oracle TM), branch = list of oracle
   answers, state of B (round, step of each ordinary machine, live branches with
   S-simulation state), one scheduler step. Within a round, fix an order for
   prune vs. beep.
2. `#eval` the example and check it matches the timeline above.
3. Prove in an abstract model: finitely many beeps; last beep ≥ runtime of S.
4. Stage 2: g(n) ≤ a·n + c with symbolic constants (state counting). Translation to
   real single-tape 2-symbol TMs may be an explicitly marked axiom at first.
5. Stage 3 (big): explicit numeric a, c (likely needs a verified compiler to TMs).

## Background
- BBB defined by Aaronson (2020 survey); known that BBB dominates functions computable
  with a halting/BB oracle (Σ₂ level). The theorem is not new; the Lean formalization
  and explicit constants likely are. BBB(4) = 32,779,478 (proven in Coq, Aug 2026).
- Related: Isabelle AFP "Busy Beaver Upper-Bound Principle" (June 2026); BusyLean
  (Lean library used by DeepMind's arXiv:2610.22603).
- ANSWER BOUND (2026-11-29, user's idea): a simulated oracle answer a only becomes
  available at a round t ≥ a (approxOf_le: g_t(k) ≤ t). So the main theorems now
  conclude `Below res (BBB (n + c))` = runtime < BBB ∧ every oracle answer < BBB
  (`main_concrete`, `BBB_ge`; `Realises` now also requires 0 < time 0, so t < time t).
  The example machine no longer writes / counts down answers: config (m, it, x),
  just asks G j for j = 2n..0 and halts. c 69,623,756 → **56,303,548**,
  N0 = **112,607,096** (round csz 788,576 → 637,210, R = 88).
- PLAN "SMALL c" (2026-11-29, user approved all stages). Research: ZF machines went
  7910 → 192 states (register machine, unary blocks `1^{v+1}0`, shared 7-state
  arithmetic, selectors); Gregory Morse's beeping compiler (github GregoryMorse/NP-complete):
  counter program ~177 instr / 17 regs → 1371 states, native 278, Lean-verified.
  Our c is big because (a) Code-level program ~640K instr, (b) column layout R = 88.
  Stage 1: specialised B (no POM): round t computes V_t = ĝ_t(ĝ_t^[ĝ_t N - 1] N),
  ĝ_t(k) = max runtime ≤ t of k-state TMs (0 if none) ≤ t; beep iff V_t ≠ V_{t-1}.
  Last change t1 has V_{t1} = G N ≤ t1. Hand-written NProg + Lean proof, old backend.
  Stage 2: block-layout backend with shared routines. Stage 3: hand tuning.
  N: add constant K in program (binary), pad states (BBB monotone / card ≤) → N0 ≈ c.
- STAGE 1 DONE (2026-11-29): specialised beeper, hand-written. N0 = **137,781**
  (`BBB_gt_iterBB_small`, `BBBlit_gt_iterBB_small`, `Coq.main_coq` now ∀ N ≥ 137781).
  Files: Bits.lean (generic: any eventually-false bit sequence; padding GTM.pad ⇒ any
  N ≥ n + c), SL.lean (structured language Stmt: inc/dec/clr/add/seq/rep/ifz, TOTAL
  `sem`, compiler `comp S d` with depth-indexed scratch S+3d.., `comp_eval`,
  `comp_bounded`, Bool checkers okB), SLMacro.lean (sem_rep_eq workhorse, mov/dbl/sub/
  half/divmod/skip, tactic `regs` — never put `rfl` in it, Nat div whnf blowup;
  clear big hyps before regs; raise maxHeartbeats per theorem), Gh.lean (spec:
  gh t k ≤ t, = BB k for t ≥ BB k; chain V; `beeps`), BProg.lean (STEP/SIM/GH/BODY/
  CHAIN/ROUND, sem_ROUND), Small.lean (INIT N := n + 7·3^9, G_lt_BBB, cB_value by
  decide +kernel: overhead 136,939 ≤ K = 137,781). R = 45 regs, round 2396 units.
  Stage 2 (next): backend cheaper than column layout (each unit costs R states now).
- STAGE 2 (2026-11-29): SL2/SLMacro2/BProg2/Small2 = v2 language `St` with mv/mv2
  (destructive moves), ifzD (destructive test), ONE shared temp + TWO shared ifz flags
  (semantic ite lemmas ite_pos'/ite_neg': branches leave regs ≥ S at 0 by sem_hi), so
  R = 25 + 3 = 28; half via ifzD. Round 1593 units, overhead cB 2 13 4 = 56,648.
  **N0 = 57,122** (`BBB_gt_iterBB_57122`, `Coq.main_coq` ∀ N ≥ 57122). Stage-1 files
  (SL/SLMacro/BProg/Small, N0 137,781) kept. Next lever: a real TM backend (block
  layout, ~8 states/instr à la Morse) instead of column layout (cost ∝ R per unit);
  also gather costs 10R² (writer layout), sinit-q trick (k ≥ 1 only) saves ~60 units.
- BLOCK BACKEND DONE (2026-11-29): BL.lean (tape = tapeL (encL blocks), block `1^(v+1)0`,
  generic lemmas reach_blocks/reach_carry (insert)/reach_del (look-ahead delete)/
  runs_home, fragments incB p+6, decB p+12, testB p+8 states, p = layout position),
  BLC.lean (NProg → Frag on layout list, compile_correct, size), BodyB.lean (writeL
  writer: writes the initial blocks directly, no gather; clrBodyB), Small3.lean (layout
  sorted by usage). **N0 = 8,640** = 5·12³, overhead cB3 = 8,604 (kernel).
  `BBB_gt_iterBB_8640`, `Coq.main_coq` ∀ N ≥ 8640. Next lever: compile St directly to
  Frag (ifz = one testB instead of ~14 NProg prims; fused test-and-dec for rep).
- DIRECT St COMPILER (2026-11-29): BLS.lean compileS lay T : St → Frag (ifz = testB,
  rep = loop on fused tdB (test-and-dec, p+15), add/mv/mv2 desugared to rep loops,
  correctness vs St.sem via runs_repF/runs_ifF/runs_seqF/runs_clrF). Small4.lean:
  26 registers (flags no longer needed), **N0 = 5,120** = 5·4⁵, overhead cB4 = 5,101
  (kernel). `BBB_gt_iterBB_5120`, `Coq.main_coq` ∀ N ≥ 5120. Round = 4,525 states.
- TUNED (2026-11-29): St gets `.nop` (2-state fragment); BProg5 = BProg2 with SK = nop,
  UPD by one loop (y := max y cnt consuming cnt), FT (flag+tail in one loop moving x into
  prev). Small5 (layout re-sorted): **N0 = 4,608** = 9·2⁹, overhead cB6 = 4,546, round
  3,945 (kernel). `BBB_gt_iterBB_4608`, `Coq.main_coq` ∀ N ≥ 4608. Remaining levers:
  STEP (1.7K: PRE copies, DIG/divmod 320), CLRS, GH copies; granularity of K (~2%).
- REVIEW HARDENING (2026-11-29): BBB/Spec.lean = trusted defs + `MainStatement` (imports
  only Mathlib); `Coq.main : MainStatement`; stray `{n}` in main_coq fixed (tactic proofs in
  statements pull section vars: use explicit terms). Independent checks passed:
  leanchecker BBB.Coq; leanexport + nanoda_bin (10,177 decls, only standard axioms) —
  commands in CHECKS.md. README.md (English): how it works, file map, history.
  Lint: 579 → ~50 warnings (renamed deprecated lemmas to identical successors, removed
  unused simp args by position via script, `_` unused vars, no-op tactics); build after
  each step.
- PRE-LOAD (2026-11-29): Small6.lean (BP7): writer writes a,b,e into Mc,B,tc directly;
  INIT = POW; mv N Mc; clr B. Base overhead (a=b=e=0) 4256; best K = 22·14² = 4312,
  cB7 = 4294 (kernel). **N0 = 4,312**; Spec/Coq updated. Next levers (est.): divmod's
  `skip z` → nop (~30, needs BProg6 copy), LEFT/RIGHT merged by orientation-flag
  mirroring (~150-300), backend constants (clr = p+15, home walk 3/op), then hand TM.
- RESEARCH ZF MACHINES (2026-11-29, notes/zf-machines.md): NQL/Wade architecture = IP on
  tape as path in a binary cons tree, ONE state per (shared) tree node, shared framework
  ~68 states for register ops + IP advance (break/continue), ~3 states/register.
  Our round ≈ 224 primitive ops ⇒ estimate N0 ≈ 400-500 with such a backend.
- IP BACKEND DESIGN (2026-11-29, notes/ip-backend.md): measured DAG of ROUND+flag = 258
  distinct cons nodes (316 unshared), depth 42, 62 leaf kinds; estimate N0 ≈ 550.
  Files planned: IPT (tree machine), IPC (St → Tree), IPDag (hash-consing), IPTM (TM +
  tape: marker, path, end mark, gap, BL register file), IPTop (writer, beeps, N0).
- IP PROTOTYPE DONE (2026-11-29): BBB/IPProto.lean (not imported by BBB.lean) +
  tools/IPSim.lean (exe `ipsim`). All macro/round tests agree with semA; full machine beeps
  correctly. Measured 566 + a + b + e states ⇒ N0 = 588 (K = 3·14²), unproved yet.
  Pitfall: never #eval/compile St.sem on function regs (exponential), use array semA.
- IP PROTOTYPE 2 (2026-11-29): BBB/IPProto2.lean = Wade-style hole selection (2 states per
  register, framework 41). Measured 434 + a + b + e (initial gap 11 with INIT registers at
  the end of layout `lay2` in tools/IPSim.lean) ⇒ K = 7·4³ = 448, **N0 = 448** (unproved).
  ipsim modes: p2 (tests), gap (initial gap scan), full2 (full machine beeps).
- IPT.lean DONE (2026-11-29, imported by BBB.lean): abstract tree machine (path = List Bool
  root first, `descend`, `brk`/`cont` via reversed lists, `norm` drops trailing falses,
  `step`, quiet `Reach`), `SpecF` = position-independent correctness via `sub t q`,
  `comp_cs` (core St: inc nop dec seq rep ifz ifzD), `desugar S` (clr/add/mv/mv2 → loops,
  temp S), **`compile_correct`**: Ok S s ∧ r S = 0 ⇒ Reach to `brk 0 q` with `sem s r`.
  Standard axioms only. Measured with proto 2 framework: structural comp = 435 + a+b+e
  (flattened right-assoc 434 ⇒ K 448; structural ⇒ K = 17·3³ = 459). TODO: `rassoc`.
  Proto-2 full run with the real round: no beep in 3e10 steps (quadratic slowdown from the
  growing gap, not a detected bug); toy round body: beeps every other round as expected.
- IPTM.lean (2026-11-29, in progress, no sorry): machine `mach P : Frag Q Bool` (proto-2
  transitions; exit leaves `IPT.Lf.exit b` = Frag exit for Rounds.topM/lt_BBB_of_body; body
  restart state will be CONT 1). PROVED tape lemmas: reach_scan, reach_pass(+'), reach_sel,
  reach_inc, reach_walkL, reach_ret(1/2), reach_dnz0, reach_dnzS, reach_brk, reach_cont,
  reach_seek, reach_walk (RunLe Z), Den + reach_descend (DAG), reach_chain, swap_first,
  pass_sel (full SEL pass), op_prefix, finish_brk, op_inc, op_dnz0, op_dnzS, leaf_brk,
  leaf_cont. Encodings: fileH vs j (hole before block j), tpc q c g vs j.
  NEXT: abstract step ⇒ TM reach (k passes + op), Valid-path invariants (RunLe, cont
  count, depth bound, kOf ≥ 1), induction over IPT.Reach; round = INIT/ROUND + exit leaf;
  writer; Fintype subtype + kernel count; final theorem. Static gap first (F ≥ D+R+4).
- IPTM MILESTONE (2026-11-29): `sim_step`, **`sim_reach`**: IPT.Reach t c c' (quiet) with
  Valid t c.p, TreeOK P lay Dmax t, Den P (.node root) t, F := |p|+g ≥ Dmax+R+3 ⇒ TM Reach
  node root/tpc c.p 0 g (lay.map c.r) R at head 1 → same form for c', F non-decreasing.
  IPT: Valid, descend_valid, sub_descend, step_valid, Reach.valid; compile = comp∘desugar∘rassoc.
  REMAINING PLAN: (1) program tree main = cons(INIT, LOOP), LOOP = cons(ROUND,
  cons(cons(dnz f, exit true), exit false)); body.start = CONT 1 (restarts LOOP from both
  exits; round 0: writer leaves path bit 1 at cell 1, head there). (2) round lemma: Runs CONT 1
  T t → exit (Gh.bit) T (t+1), T defined by choice (gap not explicit). (3) writer Frag
  (cells right-to-left, marker last, moves R) + translation lemma for Reach/Runs (marker at
  negative cell). (4) Fintype subtype of reachable Q, kernel count, TreeOK/Den by decide,
  apply Bits.lt_BBB_of_body (topM adds beep+back = 2 states). (5) static gap first
  (writer gap ≈ Dmax+R+3), later the dynamic-gap argument (gap 11).
- **N0 = 539 PROVED (2026-11-30)**: BBB/IPSmall.lean `BBB_gt_iterBB_539`, `BBBlit_gt_iterBB_539`,
  Spec/Coq updated (`Coq.main` ∀ N ≥ 539), standard axioms only. Machine: 366 states (276 DAG
  nodes + 52 chains + 29 framework + BRK0/1, CONT1, W0..4, SEEK), writer n+a+b+e+145 (static gap
  g0 = 89 = Dmax 61 + R 26 + 3 - 1), topM +2. K = 11·7², overhead 533.
  Kernel checks: den_main, leaves_main (TreeOK), closedB, card_S (~2 min total).
  NEXT: dynamic gap (g0 ≈ 11, needs dnz counting through compile_correct) ⇒ ≈ 460; then
  program-level savings (fewer registers: 4 states each; LEFT/RIGHT mirror; divmod nop).
- **N0 = 507 PROVED (2026-11-30)**: per-leaf gap need (LeafOK: |q| + kOf x + 3 ≤ Fmin), layout
  sorted by max use depth (IPSmall.lay), Fmin 66, g0 65, writer n+a+b+e+121, K = 3·13².
  `BBB_gt_iterBB_507`, Spec/Coq ∀ N ≥ 507. Checks (leanchecker, nanoda) last run at 539.
  NEXT: dynamic gap (INIT's dnz grow the gap: count dnz through compile_correct) ⇒ ≈ 459.
- **N0 = 468 PROVED (2026-11-30)**: dynamic gap. BBB/IPTC.lean (CR = localized counted reach,
  SpecC/CSC, comp_csC, compile_correctC), IPTM.sim_stepG/sim_reachC (+2 gap per nonzero dnz),
  IPSmall: lay with INIT regs last, FI 17 (INIT leaves), Fmin 71 (all leaves), g0 16,
  cnt_init (≥ a·b^e), abs_sim (round 0 = INIT dynamic + round static), K = 13·6², overhead
  461. `BBB_gt_iterBB_468`, Spec/Coq ∀ N ≥ 468.
  NEXT levers: program-level (registers 4 states each, DAG nodes 1 each), writer blocks
  (bootstrap), K granularity (461 vs 468), the 2 topM beep states (own top-level → 1).
- **N0 = 432 PROVED (2026-11-30)**: BBB/IPWrite.lean = looping writer (straight part: INIT blocks
  b,n,0,e,a + spacing + unary counter 1^11; 12-state loop writes 2 empty blocks per counter cell,
  counter consumed to zeros; 8 finish states: gap 8, path bit, marker), writer n+a+b+e+42.
  BBB/IPGap.lean = `chk` (structural d2/stepD copies), `CR_chk`, `sim_chk`: first 13 INIT steps
  checked with F growing +2 per nonzero dnz (F0 = 9), then static FI = 20. IPSmall: layout tail
  [..., 25, 9, 0, 23, 17, 10], g0 = 8, a,b,e fixed to 3,12,2, cIP = a+b+e+42+368 = 427 ≤ K = 432.
  IPTM reach lemmas generalised to any exit type E. Tools: tools/Boot.lean, GapScan.lean, Nodes.lean.
  Checks rerun at 432: leanchecker exit 0, nanoda 11228 decls OK (CHECKS.md).
- **N0 = 425 PROVED (2026-11-30)**: BBB/BProg8.lean = BProg5 with smaller STEP (MOVE = ifz idx SK SWAP;
  LEFT; ifzD idx SK SWAP, divmodN with nop, LEFT without clr L, PRE = 2q+a-1), DAG 276 → 265,
  machine 355 states. IPSmall: K = 17·5², checked prefix 14 steps (p13 = [f,f,t,f,f,t]),
  cIP = a+b+e+42+357 = 423. Checks: leanchecker OK, nanoda 11239 decls OK.
  Next K below 425 is 405 = 5·3^4 (needs base ≤ 393, i.e. 6 more states). tools/Nodes.lean
  measures STEP variants via roundWith.
- **N0 = 405 PROVED (2026-11-30)**: BBB/BProg9.lean = BProg8 with PRE using mv for q and a (no clr q
  in DEC, no clr a in LEFT), DAG 265 → 256, machine 346 states. IPSmall: K = 5·3⁴ (same 14-step
  prefix, path p13, count 6), cIP = a+b+e+42+348 = 402. Checks: leanchecker OK, nanoda 11241 OK.
  Next K below 405: 400 = 4·10² (base ≤ 384; base now 390), 392 = 8·7² (base ≤ 375).
- **N0 = 400 PROVED (2026-11-30)**: BBB/BProg10.lean = BProg9 with notation rtmp := 21 (= dq; zero at
  every use of tmp) and FT flag via `mv tc prev; ifzD tc SK (inc f)`. INIT now `IPS.INIT` (POW of
  BP10). Layout: phantom 23 at the front (never used; keeps 22 leading zero blocks for the writer),
  21 takes 23's tail slot: tail [25, 9, 0, 21, 17, 10]; chain states 2·25 (Sx range 25).
  DAG 252, machine 340 states, prefix 15 steps (path [f,f,t,f,t,t], count 6), K = 4·10²,
  cIP = 16+42+342 = 400. Checks: leanchecker OK, nanoda 11198 decls OK.
  Next: 392 = 8·7² needs base ≤ 375 (base now 384): 9 more states.
