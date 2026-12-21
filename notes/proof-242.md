# The 242-state proof: complete record and handoff (2026-12-02)

Design, proofs and documentation by Claude (Anthropic), under Alon Yuval's direction.
Branch `small-v2`. Everything below builds with `lake build`,
has no `sorry` / `admit` / `native_decide`, and depends only on `propext`, `Classical.choice`,
`Quot.sound`.

## 1. The result

- `BBB.BBB_gt_iterBB_242 : ∀ N ≥ 242, BB^[BB N] N < BBB N` (BBB/V2Final.lean).
- `BBB.BBBlit_gt_iterBB_242`: the same in the literature convention (one-based last beep).
- `BBB.Coq.main : MainStatement` (BBB/Coq.lean). `MainStatement` in BBB/Spec.lean, the ~60-line
  trusted file stated with the Coq-style definitions, now reads `∀ N, 242 ≤ N → …`. Only the
  number changed (400 → 242, user-approved). `BB_is`, `BBB_is` and the machine model are unchanged.
  The value B is given by the relation `BBB_is N B`, not as a function `B N`. `BBB_is_unique` shows
  that B is unique.
- How it splits: for N ≥ 400 the old theorem `BBB_gt_iterBB_400` (BBB/IPSmall.lean) applies. For
  242 ≤ N ≤ 399 a fixed 242-state machine, padded to N states, has its last beep after
  `Ffin ≥ BB^[BB N] N`.
- README.md and SUMMARY.md (the public documents) still say 400 and were deliberately not touched.

## 2. Checks run (2026-12-01/02)

| check | result |
|---|---|
| `lake build` (whole project, BBB.lean imports Coq which imports V2Final) | OK |
| `#print axioms BBB.Coq.main`, `BBB_gt_iterBB_242` | only the 3 standard axioms |
| `lake env <tc>/bin/leanchecker BBB.Coq` (and `BBB.V2Final`) | exit 0 |
| `leanexport BBB.Coq -- BBB.Coq.main` + `nanoda_bin` (config as in CHECKS.md) | 12,809 declarations, no errors, statement printed with 242 |

`<tc>` = `~/.elan/toolchains/leanprover--lean4---v4.36.0`. The nanoda run takes about 3 min; the
export is about 90 MB, so write it to the scratchpad and not into the repository.
Not done for 242 (it was done for 400): exporting the Lean machine table and comparing it with the
C-simulated table (BFS isomorphism, as for machine/bbb400.txt).

## 3. The machine (what is proved is the Lean definition, not the C table)

- Program `V2.ROUND` (BBB/V2Prog.lean, variant "Xa"). Round t (t = j + 1 in round j):
  x := 3; two passes (c := x; repeat c times x := GH(x)); x := 0; t := t + 1.
  GH(x) runs every code m < 2^(2^x) for t microsteps. The flag (register 3) is set iff some guest
  halts at exactly microstep t, tested after the fuel loop as cnt = 0.
- Tree: `mainT = cons (compile 26 (inc 1)) (cons (compile 26 ROUND) IPS.endT)`. The desugar temp is
  26, which is unused because the round has no `add`: `addh` writes its loops explicitly through
  h = 16. `endT` = dnz 3, then exit true / exit false.
- Layout `[1, 15, 12, 3, 8, 9, 5, 10, 6, 0, 16, 20, 17]`, Z = 3, Fmin (static gap) = 62.
- Kernel checks (BBB/V2Mach.lean, about 1.5 min): DAG 152 nodes (`den_main`), all leaves OK for
  Fmin 62 (`leaves_main`), state set `Sx` closed (`closedB_true`), `card_S : S.card = 215`.
- Body = 152 DAG nodes + 26 chain states (D false/true 1..13) + 33 framework + W0..W3 = 215.
- Writer (BBB/V2Write.lean) has 25 states: Wr 0..16 write marker, 0, 0 and the counter 1^14; the
  8-state loop is D false 0..7 = A B C D E1 E2 T F. Output: marker, 17 zeros, 14 empty blocks `10`,
  head on cell 1. It enters the **program root directly**; it does not go through CONT 1.
- Top machine `topM0` (BBB/Rounds0.lean): writer → s0 = root for round 0, and CONT 1 for every
  later round, plus a beep state and a back state. 25 + 215 + 2 = **242**.

## 4. File map (all new files; no pre-existing file was changed except Spec.lean/Coq.lean in §1)

| file | lines | content / key theorems |
|---|---|---|
| IPTG | 321 | `OkG` (a loop body may modify its counter if it restores it), **`compile_correctG`** |
| V2Prog | 204 | the program; `Pres` calculus; `okG_ROUND : OkG 26 ROUND` |
| V2Sem | 437 | numeric guest `GS`/`mu`, `sem_micro`, `sem_RUN`, `sem_GH`, **`sem_ROUND`** |
| V2Guest | 189 | `HaltsBy`, `HaltAt`, `run_spec` |
| V2Query | 97 | `ht`, **`ghRes_eq`** (query = max halting time below 2^2^x, flag = exact hit) |
| V2Chain | 181 | Γ, X1 = Γ^[3] 3, Ffin = Γ^[X1] X1, **`round_late`** (from round Ffin on: beep iff t = Ffin) |
| V2Family | 129 | code 4^j halts at (j+1)², `Γ_ge : 4^(y-1) ≤ Γ y`, `growth` |
| V2Embed1 / 1b | 212 / 167 | CTS → guest code (parity trick), **`guest_of_CTS`** |
| V2Embed2 | 254 | 2-tag' → CTS (Cook), **`CTS_of_tag`** |
| V2Embed3 | 95 | generic 2-tag' `TrunF`, `TrunF_pairs/shift/single_units` |
| V2TM | 331 | TM → 2-tag' construction (`Sym`, `prod`, `Wc`), **`step_R` / `step_L`** |
| V2TMrun | 149 | `Rel` (tape ↔ testBit of L/R), `tm_step`, `tm_run`, **`tm_tag`** |
| V2TMcode | 225 | numbering `encS` (< 32k+33), `Pn`, **`tm_code`** (code < 2^Lb k, Lb k = 4n(16n+1)), **`BB_le_Γ`** |
| V2Dom | 125 | `BB_mono` (padding), `Lb_le` (y ≥ 64), `X1_ge_BB399`, **`dom`**: BB^[BB N] N ≤ Ffin for N ≤ 399 |
| Rounds0 | 205 | `topM0`, `beep_iff0`, **`le_BBB_of_body0`** (t0 + kw + 1 ≤ BBB N, hence strict) |
| V2Mach | 120 | tree, DAG table, Prog, kernel checks (slow file; keep it separate) |
| V2Gap | 102 | `chk2` (prefix checker that may leave INIT), `Reach_chk2` (determinism), `sim_chk2` |
| V2Round | 228 | `R j`, `bit j`, `abs_init`, `abs_round`, `pre_map` (80-step prefix), `tm_round0`, `tm_round` |
| V2Write | 264 | writer: `straight`, `iter`, `loop_all`, `finishW`, **`writer_runs`**, `card_SV = 25` |
| V2Final | 110 | assembly: `seqV`, `body_runs`, `bit_late`, `bit_F`, `Ffin_lt_BBB`, the theorems |

## 5. Proof outline

1. **Semantics.** `sem_ROUND`: from clean registers, flag := (roundRes t 0).2 and t := t + 1;
   `flag_le`: the flag is 0 or 1, so endT's `dnz 3` resets it.
2. **Query.** `ghRes_eq`: GH returns Γ-like maxima `S t (2^2^x)` and the exact-hit flag.
3. **Late rounds.** `round_late` (needs `growth`): for t ≥ Ffin the chain is the ideal one, and
   the round beeps iff t = Ffin. So only finitely many rounds beep, and round Ffin beeps.
4. **Embedding.** TM → 2-tag' (layer 3: three tag rounds per TM step, families (q, h), units
   [H H][a a]^L[M M][b b]^R) → CTS (Cook, one-hot) → guest code (parity trick). A halting k-state
   TM gives a halting code m < 2^Lb(k) with ht m ≥ rt. Hence `BB_le_Γ : Lb k ≤ 2^x → BB k ≤ Γ x`.
5. **Dominance.** Γ 3 ≥ 16, Γ(Γ 3) ≥ 4^15, X1 ≥ Γ(4^15) ≥ BB 399 (Lb 399 ≤ 2^399 ≤ 2^(4^15)).
   By induction BB^[j] N ≤ Γ^[j] X1, using BB monotone and Γ y ≥ BB y for y ≥ 64. Then
   Ffin = Γ^[X1] X1 ≥ Γ^[BB N] X1.
6. **Machine.** The writer leaves gap 17. The first 80 abstract steps are checked by
   `decide +kernel` with a growing gap requirement (+2 per nonzero dnz, 23 of them), so the gap
   reaches 63 ≥ Fmin = 62. From there the static `sim_reach` applies. Every round ends at an exit
   leaf: `finish` gives a `Runs` plus the next boundary, and CONT 1 restarts from the boundary.
7. **Final.** `le_BBB_of_body0` with b = `bit` and t0 = Ffin − 1 gives Ffin ≤ (Ffin−1) + kw <
   BBB N, because the writer takes kw ≥ 1 steps. Padding covers any N ≥ 242.

## 6. Lessons and pitfalls (useful when re-proving a smaller machine)

- Never let the elaborator see a closed `bit 0` / `roundRes …` / `compile …` term in a unification
  problem: it tries to evaluate them (recursion depth / whnf timeouts). Use `generalize bit 0 = b`,
  and give explicit subtrees for `IPT.Valid` (`⟨.cons roundT IPS.endT, by simp only [mainT, IPT.sub, ite_true]⟩`).
- `2^399` and `2^(4^15)` must never be compared in closed form. Prove `∀ x ≥ 399, BB 399 ≤ Γ x` and
  instantiate it.
- Long prefix checks: `rfl` hits maxRecDepth; `decide +kernel` (with `maxRecDepth 100000`) works
  for 80 steps in seconds (`chk2`/`d2`/`stepD` are structural copies of `descend`/`step`).
- `Nat.find` with mismatched `Decidable` instances (from `open Classical` vs. instance search): use
  `convert … using 2 <;> congr`.
- Put the slow kernel checks (`V2Mach`) in their own file. Every edit of that file re-runs them (~6 min).
- `Reach` (BL.lean) is a `def` (an `And`), so dot notation `r.cast_end` fails; write
  `IPTM.Reach.cast_end r …`.
- `TM.rt`, `Γ` and `BB` are monotonicity-friendly only via explicit lemmas (`Γ_mono`, `BB_mono`).

## 7. What a smaller machine would have to redo

Measure first: `tools/V2Meas.lean` (exe `v2meas`, `lake build v2meas`) prints DAG size, static Fmin,
Z, body state count and the prefix length until the gap ≥ Fmin. `tools/Nodes.lean` has
`evalRound` (layout search, whole-run gap scan, export) and the variants.

| change | proof impact |
|---|---|
| program (ROUND) | V2Prog (okG), V2Sem (sem lemmas), maybe V2Query/V2Chain; V2Mach constants (lay, Fmin, Z, Sx ranges, card); V2Round `pre_map` (path, step count, cnt) |
| layout / gap | V2Mach `lay`, `Fmin`; V2Round `F0`, prefix; V2Write gap and counter K |
| writer | V2Write (`CW`, loop indices, `Li`, card); V2Final `tape0` |
| chain (x0, passes) | V2Chain (`X1`, `round_late`), V2Dom (`X1_ge_BB399`, `dom`) |
| guest (other than cyclic tag) | V2Sem/V2Guest/V2Query and the embedding layers 1-3 |
| direct beep (no flag) | a new top-level framework instead of Rounds0's flag-per-round (beeps inside a round) |

The levers with estimates are in notes/plan-small-v2.md, section "Future levers 242 -> 200".
Earlier designs and rejected ideas: notes/dead-ends.md, notes/native-design.md. The paper proof is
notes/paper-proof-v2.md.
