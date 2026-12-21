# Proof plan for the small-v2 machine (cyclic-tag guest, program R4)

Status 2026-12-01: prototype only (branch `small-v2`). Nothing here was proved in Lean at that date.
Authorship: designed and written by Claude (Anthropic) under Alon Yuval's direction; "hand-written"
/ "native" in the notes means "designed directly", not written by hand by Alon.

Where the code is: `tools/Nodes.lean`, namespaces `CT3` (guest runner `GH`, reference `refGH`),
`R4` (round `ROUND`, reference `ref`). Tests: the `main` functions there (array interpreter
`semA`, never `St.sem` on function registers). Design history and measurements:
`notes/native-design.md`, `notes/plan-small-v2.md`.

## 1. Objects (exact semantics to formalise)

### 1.1 Guest: cyclic tag systems read from a code m (bits low first)
- Stream A = bits of m (least significant first), followed by zeros forever.
- Appendant syntax on the stream: bit `1` = end of appendant; bit `0` followed by bit `c` = symbol c.
- State: data word D (list of bits), current bit b, phase ph ∈ {start, in-appendant}, stream A.
- Initial: A = bits m, D = [], b = 1, ph = in-appendant. (So the first appendant is appended
  unconditionally: it is the initial data word.)
- One microstep:
  - ph = start: if D = [] then HALT (this microstep counts). Else b := head D, D := tail D,
    ph := in-appendant; if A is all zeros then A := bits m (wrap to the start of the code).
  - ph = in-appendant: read f from A. If f = 1: ph := start. Else read c from A; if b then
    D := D ++ [c].
- runtime(m, t) = the microstep index i ≤ t at which HALT happens, if any.
- Reference implementation: `CT3.refRun` (list based). The register program `CT3.RUN` matches it.

### 1.2 g'(x, t) and the flag
- g'(x, t) = max { runtime(m, t) : m < 2^x, guest m halts within t microsteps } (0 if none).
- flag(x, t) = some m < 2^x halts at exactly microstep t.
- Register program: `CT3.GH`/`R4.GH` computes slack Y' = min remaining fuel at a halt
  (initial t), then y = t - Y', flag iff Y' = 0. Codes are enumerated as the loop counter
  Mc (descending 2^x - 1 .. 0).

### 1.3 Round R4 (round t, registers N/A: no input register)
```
f := 0; x := 4
repeat 2 times:
  c := x
  repeat c times:  x := g'(x, t); x := g'(x, t)      (each call may set f)
x := 0; t := t + 1
beep iff f != 0 (end tree: dnz f -> exit true)
```
Reference: `R4.ref t`. Tested t = 1..9: flags equal, registers clean.

### 1.4 Current best variant: CT5 (supersedes 1.1 initial state)
- Initial state: D = [1], b = 0, ph = start, A = [] (all zeros). The first START reads the dummy
  bit 1, sees A empty and wraps A := bits m, so appendant 0 is appended as the data word.
  Every runtime is 1 larger than in 1.1. Reference: `CT5.refRun`, `CT5.refGH`, `CT5.ref`.
- Program: `CT5.ROUND` (= x := 4; PASS; PASS; x := 0; t := t + 1 with
  PASS = if c = 0 then (c := x; repeat c: (x := g'(x)) twice), f cleared at round start).
  Registers: 0 x, 1 t, 2 Y', 3 f, 5 Mc, 6 A, 8 D, 9 P, 10 b, 11 ph, 15 tc, 16 h, 17 r, 20 c
  (+ the add temp SR). 171 DAG nodes.

### 1.5 Current best variant: CT7 (supersedes 1.4's program; guest semantics = 1.4)
- GH(x, t): POW counter := x (x cleared), Mc := 2^x, for each code (loop counter Mc, descending):
  run the guest with fuel t; microstep counter cnt (reg 12) counts up; at the halting microstep:
  if tc = 0 (last microstep) then f += 1; x := max(x, cnt) (cnt consumed); A := 0, b := 0,
  ph := in-appendant, so the halted guest spins harmlessly (reads zeros, appends nothing).
  Result: x = g'(x_old, t) (max halting microstep index), f > 0 iff some guest halts at exactly t.
- ROUND: f := 0; x := 4; PASS; PASS; x := 0; t := t + 1,
  PASS = if c = 0: (c := x; repeat c: GH; GH)  (GH wrapped as `.ifz 16 GH SK`, h = 0 there).
- Registers: 0 x, 1 t, 3 f, 5 Mc, 6 A, 8 D, 9 P, 10 b, 11 ph, 12 cnt, 15 tc, 16 h, 17 r, 20 c
  (+ add temp SR). 158 DAG nodes. Reference semantics: `CT5.refGH`, `CT5.ref`.
- Invariants for the proof: h = 0 and r = 0 between halvings; all guest registers (6,8..12) zero
  between guests; tc and Mc zero after their loops; c zero outside PASS.

### 1.6 Current best: CT8 / TM12 (248 states), supersedes 1.4/1.5 guest semantics
- Guest microstep (reference `CT8.refRun`): before the loop, data = [] with b = 1 and A = bits m
  (the dummy first read already happened). Each microstep: cnt += 1; read f from A;
  if f = 1 (end of appendant): if D = [] then HALT at cnt, else b := pop D, and if A is all
  zeros then A := bits m; if f = 0: read c; if b then append c.
- Program `CT8.ROUND` (same chain as CT7). Registers 0 x, 1 t, 3 f, 5 Mc, 6 A, 8 D, 9 P, 10 b,
  12 cnt, 15 tc, 16 h, 17 r, 20 c, 25 add temp.
- Machine: IP backend, layout [1, 3, 15, 12, 8, 9, 5, 10, 16, 0, 25, 20, 6, 17], initial gap 20,
  looping writer K = 17 (output: marker, 20 zeros, 17 empty blocks). Proof obligations for the
  writer: output tape and head position; extra leading empty blocks = phantom registers.

### 1.7 Current best: TM14 = 244 states (supersedes 1.6's round)
- Round `V.ROUND5` (tools/Nodes.lean): x := 5; PASS; PASS; x := 0; t := t + 1; PASS as before with
  GH inlined twice behind `.ifz 16 _ SK` wrappers; flag saturated in HALT (`ifz tc (ifz f (inc f))`),
  no `clr f` (endT's `dnz f` resets it). Compiled with desugar temp S = 16 (= h).
- **x0 must be >= 5** (g'(4) = 4 is a fixed point; see native-design.md).
- Layout [1, 15, 12, 3, 8, 9, 5, 10, 6, 17, 16, 20, 0], gap 18, writer K = 15.

### 1.8 Current best: TM15 = 242 states (supersedes 1.7)
- GH over codes m < 2^(2^x) (`V.GHe2`: Mc := 2^x, then Mc := 2^Mc), one GH per chain step,
  x0 = 3 (`V.ROUNDe3`: x := 3; PASS; PASS; x := 0; t := t + 1). Desugar temp S = 16.
- This removes the need for any growth lemma on g' beyond the trivial quadratic family; see
  native-design.md "Double exponent".

## 2. Mathematics still to prove (sketch, to be checked carefully)
1. **Monotonicity / limit.** g'(x, t) is nondecreasing in t and in x, bounded by t, and equals
   BBct(x) := max halting runtime over codes < 2^x once t ≥ BBct(x) (finite class).
2. **Embedding of TMs.** For every k-state 2-symbol TM M there is a code m with bit length
   ≤ L(k) whose guest halts iff M halts, with runtime ≥ runtime(M). Route: TM -> clockwise TM
   (Neary-Woods, Lemma D.15 in Cotler et al. arXiv:2510.08342) -> cyclic tag
   (z = 30m + 61, 2z appendants of length ≤ 3z, Lemma D.16 / Neary-Woods ICALP'06)
   -> our code format: (a) input word w placed as appendant 0, (b) parity trick: encode
   every data/appendant bit b as `b 0`, real appendants at odd positions, empty appendants at
   even positions, so appendant 0 (= w) is only reached on pad (0) reads after the start,
   (c) halting convention: the TM halting must lead to an empty data word. All of this needs a
   careful own construction; the published ones are sketches (Neary-Woods give details).
   Alternative to avoid most of this: a direct TM -> cyclic-tag compiler of our own with a
   simple size bound, proved in Lean.
3. **Size bound.** L(k) ≤ C k^2 (or any explicit polynomial). Then BBct(x) ≥ BB(k) whenever
   2^x > codes of length L(k), i.e. x ≥ L(k).
4. **Two applications per BB.** Need g'∘g' ≥ BB on the chain values: BBct(BBct(x)) ≥ BB(x).
   With BBct(y) ≥ BB(s(y)), s(y) = largest k with L(k) ≤ y ~ sqrt(y/C): need
   s(BBct(x)) ≥ x, i.e. BBct(x) ≥ L(x) = C x^2, i.e. BB(s(x)) ≥ C x^2. Requires an explicit
   lower bound BB(n) ≥ f(n) growing faster than (C n^2)^2-ish for the relevant n — e.g.
   from explicit machine families (binary counters give BB(n) ≥ 2^(Ω(n))). Check constants.
5. **Start value.** x0 = 4 and the first pass of the chain (c = 4 double steps) must reach a
   value ≥ the state count N (plus padding). Earlier idea: BB(4) = 107 and BB(m+1) ≥ BB(m) + 1;
   redo with BBct and the actual chain.
6. **Chain dominance.** Final value ≥ BB^[BB N](N) once all g' are correct; the second pass
   iterates c := x (≥ BB(N)-ish) double steps.
7. **Beeps.** Beep iff some queried size had a guest halting at exactly t. Finitely many beeps
   (queried sizes stabilise; each size has finitely many halting times); some beep at round
   t ≥ final value (the champion of the last query halts exactly at its runtime).
   Same pattern as Gh.beeps, but with the "exact halt" flag instead of V_t ≠ V_{t-1}.

## 3. Lean work items (later)
- St programs for CT3/R4 as definitions; sem lemmas (as BProg10: loop invariants with
  `sem_rep_eq`, `regs` tactic; use `Eval`-style normal forms).
- Guest semantics as a Lean function, equality with the St program.
- Items 1-7 above.
- Backend: reuse IPT/IPTC/IPTM (compile_correct, sim_reach); new writer (tiny bootstrap);
  kernel state count.
- Final statement unchanged: `Coq.main : MainStatement` with the new N0.

## 4. Pitfalls found while prototyping
- `ifzD x s t` CLEARS x when nonzero (it does not decrement). Only use it on 0/1 registers.
- `IPT.rassoc` flattens `seq`, so repeated code is not shared unless wrapped as a subtree
  (`.ifz r P SK` with r known to be 0 there).
- Primitive DAG costs: inc 0-1, clr 1, mv 2, add 6, dbl 6, half+mv 10, ifz 1-4, rep 2.
- t = 0 is a degenerate round (flag would be set with Y' = t = 0); rounds start at t = 1.

## 5. Embedding TM -> our guest: paper proof, layer by layer (tools/native/embed.py)
### Layer 1 (done, tested): standard CTS -> our guest code
- Standard CTS: appendants a_0..a_{p-1}, data w, pointer i: if w empty halt; x := pop; if x append
  a_i; i := i + 1 mod p.
- enc(word) = each bit x as "x 0". Code appendant list (cycle length 2p):
  [enc w, enc a_0, (), enc a_1, (), ..., (), enc a_{p-1}] (empty appendants between).
- Claim: data bit number j (1-based) decides code appendant j mod 2p; odd j = real bits, even j =
  pads (0). Index 0 (enc w) is reached only by bits number 2p·n (even) = pads, so it is never
  appended again; odd indices 2i+1 see exactly the CTS's i-th decisions. Hence the guest halts iff
  the CTS halts, and then guest data pops = 2 · CTS steps (so microsteps >= CTS steps).
- Test: 3000 random CTS (p <= 5, |a_i| <= 4, |w| <= 6), all halting ones: halts, pops = 2·steps.
- Code length (tokens): 2·(2|w| + 1) ... precisely sum over appendants (2·|enc a| + 1) =
  (4|w| + 1) + sum_i (4|a_i| + 1) + (p - 1).
### Layer 2 (done, tested): 2-tag' -> standard CTS (Cook)
- 2-tag' (exact CTS behaviour): if empty halt; a := pop; append P[a]; if empty halt; pop.
- Symbol a in {0..k-1} -> one-hot e(a) (length k); appendants [e(P[0]), ..., e(P[k-1])] + k empty;
  data e(w). One 2-tag' step = 2k CTS steps (k for the read symbol, k for the deleted one).
- Tests: 1698 halting random 2-tag systems (k <= 4): CTS halts, steps >= tag steps; layers 1+2
  chained: 775 halting cases, guest halts with microsteps >= tag steps.
### Layer 3 (done, tested): TM -> 2-tag' (own Minsky-style design, `tm_to_tag` in embed.py)
- Config (q, h, L, R): h head bit, L/R left/right tape as binary numbers (LSB next to the head).
  Word = units (two equal symbols) of family (q,h): [H H] [a a]^L [M M] [b b]^R.
- One TM step δ(q,h) = (w, d, q2) = 3 rounds (a round = one pass over the whole word; all reads
  of a round are at positions of one parity):
  * Round 1. d = R: H -> r1H r1H (+ r1a r1a if w), a -> r1a ×4 (L := 2L + w), M -> r1M (single),
    b -> r1b (single: block of R symbols). d = L: H -> r1H (single), a -> r1a (single),
    M -> r1M r1M (+ r1b r1b if w), b -> r1b ×4 (R := 2R + w).
  * Round 2. The single-symbol block is entered at offset 1, so it is read floor(N/2) times
    (N = R or L): the halving. Every r1X -> (r2X, r2X') (a unit of two different symbols).
    The parity of the round-2 word is 1 + N mod 2, so round 3 starts at offset o = 1 - N mod 2.
  * Round 3. o = 0 (N odd, new head bit h' = 1) reads the unprimed r2X -> config units of
    (q2, 1); o = 1 (h' = 0) reads the primed r2X' -> config units of (q2, 0), and the primed
    header emits a dummy z first, so the next round is aligned again (z is skipped).
  * Halt family (q2 = 0): empty productions, the word empties -> the tag system halts.
- Initial word (blank tape): [H H M M] of family (1, 0).
- Alphabet size 32k + 9, productions of length <= 4. Tests: 916 random halting TMs (k <= 3):
  tag halts, steps >= TM steps; TMs not halting within 60 steps: tag never halted unless the TM
  halts later; champions 1RB1LB_1LA1RZ (6 -> 98 tag steps), 1RB1LB_1LA0LC_1RZ1LD_1RD0RA
  (107 -> 145,199).
### All layers chained (tested)
- `tm_to_code`: TM -> 2-tag' -> CTS -> guest code m. 146 random halting TMs (k <= 2): the guest
  halts, microsteps >= TM steps. BB(2) champion: guest halts at microstep 2,089,553 (code 42,340
  bits).
- Code length (bits): k = 1..8: 11,644; 41,172; 87,780; 150,700; 231,868; 332,052; 448,292;
  573,460 -> about 9,000·k^2. To be proved: L(k) <= C·k^2 + D with explicit C, D (count symbols
  32k + 9, production lengths <= 4).
### Consequences for the chain argument (to settle on paper)
- g'(x) >= BB(k) whenever x >= L(k). Small x: g'(2j+1) >= (j+1)^2 (codes 1 0^{2j}).
- h = g'∘g' >= BB(x) needs g'(x) >= L(x) ~ 9000 x^2, i.e. a super-quadratic explicit lower
  bound for g' (binary-counter guests: g'(y) >= 2^(y/c) for y >= y0); then h dominates BB from
  some explicit Y0 on, and the chain from x0 = 5 (+ n padding) passes Y0 within the first pass.

## 6. Lean progress (branch small-v2)
- **BBB/IPTG.lean (done, builds, standard axioms only):** `OkG` = `St.Ok` with the weaker loop
  condition `LoopOK x b := ¬ b.W x ∨ (AddFree b ∧ ∀ r, sem b r x = r x)`; `GoodG`, `spec_loopG`,
  `comp_csG`, `sem_desugar_af`, `good_desugarG`, `sem_desugarG`, `OkG_rassoc`,
  **`compile_correctG`** (same statement as `compile_correct'` under `OkG`), and `OkG_of_Ok`
  (conservative). This lets the 242 round read the code from its loop counter: inside the guest the
  copy `addh 6 5` always follows `mv 8 16` (h = 0), so RUN restores register 5 in every state.
- **BBB/V2Prog.lean (done, builds, standard axioms):** the program (variant Xa: flag test after the
  fuel loop; P halved before D with remainder into b; WRAP = mv 8 16 ; ifz 6 (addh 6 5)),
  `sem_addh`, `sem_half'`, `Pres` calculus (pres_seq/ifz/ifzD/rep/of_notW), `pres_WRAP`,
  `pres_RUN` (RUN restores register 5 in every state), Bool checker `okGB` with the single
  exception `rep 5 RUN`, **`okG_ROUND : OkG 26 ROUND`**.
- Next: the round semantics (sem of HALFA/SYM/START/APP/RUN/GH/PASS/ROUND as functions of a guest
  state), then the guest-level theorems.
- **BBB/V2Sem.lean (in progress, builds, no sorry, standard axioms):** `sem_HALFA`, `sem_SYM`,
  `sem_HALT` (x := max x cnt, consuming cnt; A, b := 0), `sem_START` (P = 1 -> HALT on P := 0;
  else pop the front bit, wrap A := Mc if A = 0), `sem_APP`, numeric guest model `GS`/`put`/`mu`
  /`Inv`, and **`sem_micro`**: `sem (inc 12; APP) (put r g) = put r (mu m g)` (h = r = 0, r 5 = m,
  Inv g). Next: Inv preserved by mu; RUN = init + t microsteps + flag (cnt = 0) + cleanup; then
  relate the numeric `mu` to the list semantics of the paper (stream bits, queue), then GH/PASS/ROUND.
- **V2Sem.lean, round semantics complete (no sorry, standard axioms):** `inv_mu`, `runN`,
  `sem_RUN` (one guest, t microsteps, max into x, flag iff cnt = 0 at the end), `sem_rep_eqN`
  (loops whose body depends on the counter value), `sem_pow`, `sem_GH` (codes 2^2^x - 1 .. 0 via
  `ghStep`/`ghRes`), `sem_PASS`, **`sem_ROUND`**: from clean registers the round sets the flag to
  `(roundRes t f).2` and t := t + 1 (`roundRes t f = pass t (pass t (3, f))`).
  Next: relate `runN` (numeric) to the guest's list semantics: (runN m t x).x = max x (halt time
  if <= t) and the cnt-flag = "halts exactly at t"; then ghRes = (G(x,t), flag(x,t)) and the
  chain/beep theorems of the paper.
- **V2Guest / V2Query / V2Chain (no sorry, standard axioms):** halting time of a guest from the
  numeric model (`HaltsBy`, `HaltAt`, `ht`), `run_spec` (what a run records), `ghRes_eq` (a query =
  max halting value over codes `< 2^2^x`, flag = some code halts exactly at t), `Γ`, `iterQ`, and
  **`round_late`**: assuming growth `∀ y ≥ 3, y ≤ Γ y`, for every round `t ≥ F`
  (`F = Γ^[X1] X1`, `X1 = Γ^[3] 3`) the round beeps iff `t = F`. Growth hypothesis to discharge
  with the quadratic family (Γ y ≥ 4^(y-1)).
- **V2Family (no sorry, standard axioms):** `sym_run`, `end_step`, `cycle`, `fam_states`,
  **`haltAt_family`/`ht_family`**: code 4^j halts first at (j+1)^2; **`Γ_ge`**: Γ y ≥ 4^(y-1);
  **`growth`**: ∀ y ≥ 3, y ≤ Γ y (discharges the hypothesis of `round_late`).

## 7. STATUS / HOW TO CONTINUE
**DONE (2026-12-02): N0 = 242 fully proved; the complete record and handoff is notes/proof-242.md.
The remaining list below is historical.**

### (historical, 2026-12-01)
Lean files on branch small-v2 (none imported by BBB.lean yet; build each with
`lake build BBB.<File>`), all without sorry, standard axioms only:
- IPTG (compiler with semantic loop condition, compile_correctG),
- V2Prog (program, okG_ROUND), V2Sem (sem_micro ... sem_ROUND),
- V2Guest (halting times, run_spec), V2Query (ghRes_eq), V2Chain (Γ, iterQ, round_late),
- V2Family (ht_family, Γ_ge, growth).
Remaining, in order:
1. **Embedding (largest):** Γ x ≥ BB k whenever L(k) ≤ 2^x, i.e. for every k-state TM M a code
   m(M) with m < 2^L(k), guest halts iff M halts, ht(m(M)) ≥ halting time of M. Three layers
   (proof-plan §5, paper §8, tools/native/embed.py is the executable reference): layer 1
   (CTS -> code, parity trick), layer 2 (2-tag' -> CTS, Cook), layer 3 (TM -> 2-tag'). Work on
   lists, with a bridge numeric <-> lists (A = bits of the stream, D/P = queue with P = 2^len).
   Use the project's TM type and BB (tmOfCode/BB_is_BB) for the input side.
2. **Dominance (paper §6):** X1 = Γ^[3] 3 ≥ BB(399) (from Γ_ge and the embedding with
   L(399) = 1,427,701,980 ≤ 2^(4^15)); Γ y ≥ BB y for y ≥ 23; F = Γ^[X1] X1 ≥ BB^[BB N](N) for
   N ≤ 399.
3. **Machine level:** IP backend for V2.ROUND with compile_correctG (adapt IPSmall: tree, DAG
   table, layout [1, 15, 12, 3, 8, 9, 5, 10, 6, 0, 16, 20, 17] padded with leading phantoms, gap
   proof for the first steps, Fmin/LeafOK checks by decide +kernel), the looping writer (25
   states; prove its output tape), round boundaries -> beep times (as IPSmall.seqB/tm_round), beep
   bits: round t beeps iff (roundRes t 0).2 ≠ 0; finitely many (round_late) and one at round F.
4. **Final theorem:** state count 242 by decide +kernel; G_lt_BBB for 242 ≤ N ≤ 399 via padding;
   combine with the existing `Coq.main` for N ≥ 400 into `∀ N ≥ 242`; update Spec.lean only if the
   user agrees (MainStatement's 400 -> 242).
- **Embedding layer 1 done (V2Embed1, V2Embed1b; no sorry, standard axioms):** bits (`ofBits`),
  tokens/codes (`tokB`, `toks`, `codeOf`), numeric microsteps on tokens (`mu_sym`, `mu_syms`,
  `mu_end`), G-machine (`Gstep`, `Grun`), `Gsim` (one appendant = one G-step), `Grun_sim`,
  **`guest_halts`**; CTS (`CTSstep`, `CTSrun`), parity-trick appendant list `βsOf`,
  `G_first`/`G_second`/`Grun_aligned`, **`guest_of_CTS`**: CTS empty after k steps => guest halts
  with ht ≥ k. Only the forward direction is needed (Γ ≥ BB).
- **Embedding layer 2 done (V2Embed2; no sorry, standard axioms):** 2-tag' (`Tstep`, `Trun`,
  step `a :: w ↦ drop 1 (w ++ P a)`), Cook encoding (`onehot`, `encw`, `appsOf`), `runC`,
  `runC_read`, `appd_hot`, `half1`/`half2`, `Trun_sim`, **`CTS_of_tag`**: tag word empty after k
  steps => CTS data empty after some K ≥ k (needs n ≥ 1 and valid symbols).

### Progress 2026-12-01 (layer 3 bridge)
- BBB/V2TMrun.lean: halt_empty, qOf, act_qOf, Rel (tape bits ↔ testBit of L/R), tm_step,
  tm_run, **tm_tag** (M halts ⇒ TrunF (prod M) W0 N = some [] with N ≥ M.rt).
- BBB/V2TMcode.lean: injective numbering encS : Sym k → ℕ below nS k = 32k+33, trun_map
  (renaming), Pn (numeric productions, noncomputable via choose), Pn_getD, Pn_valid, Pn_len (≤ 4).
- NEXT: tm_code: compose trun_map + CTS_of_tag (hn, Pn_valid, ValidW of W0.map encS) +
  guest_of_CTS (appsOf_length = 2n ≥ 1) ⇒ code m = codeOf (βsOf (appsOf n Pn) (encw n (W0.map encS)))
  halts with ht m ≥ M.rt. Size: each β has length ≤ 8n (|W0| = 4, |Pn a| ≤ 4), |βs| = 4n,
  so |toks| ≤ 4n(16n+1) =: Lb k; m < 2^Lb k (ofBits_lt). Then Γ x ≥ BB k when Lb k ≤ 2^x.

### N0 = 242 PROVED (2026-12-01, branch small-v2)
**`BBB_gt_iterBB_242 : ∀ N ≥ 242, BB^[BB N] N < BBB N`** and `BBBlit_gt_iterBB_242` (BBB/V2Final.lean),
standard axioms only, leanchecker BBB.V2Final exit 0. Files (none imported by BBB.lean yet):
- V2TMrun (tm_step, tm_run, tm_tag), V2TMcode (encS, Pn, tm_code: halting k-state TM ⇒ halting
  guest code m < 2^Lb k with ht m ≥ rt, Lb k = 4n(16n+1), n = 32k+33; BB_le_Γ).
- V2Dom: BB monotone (padding via GTM), Lb y ≤ 2^y for y ≥ 64, X1 ≥ BB 399, **dom**:
  BB^[BB N] N ≤ Ffin for N ≤ 399.
- Rounds0: topM0 (writer enters body state s0 = program root; later rounds start at CONT 1),
  le_BBB_of_body0 (t0 + (kw+1) ≤ BBB N, so strict).
- V2Mach (kernel: DAG 152, TreeOK Fmin 62, Z 3, 215 body states), V2Gap (chk2 prefix checker
  that may leave INIT, Reach_chk2 by determinism, sim_chk2), V2Round (abs_init/abs_round,
  80-step prefix from gap 17 to ≥ 62 with 23 nonzero dnz, tm_round0/tm_round), V2Write (25-state
  writer: straight 17 cells, 14 loop rounds, finish), V2Final (assembly).
Spec.lean / Coq.main still state N ≥ 400 (change only with the user's OK).
