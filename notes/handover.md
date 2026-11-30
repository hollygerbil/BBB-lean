# Handover and task list (2026-11-30)

## State

* Proved: BBB(N) > BB^[BB N](N) for every N ≥ 425 (`BBB/IPSmall.lean`, `BBB_gt_iterBB_425`,
  `BBBlit_gt_iterBB_425`; trusted statement `BBB.Coq.main : MainStatement` in
  `BBB/Spec.lean` / `BBB/Coq.lean`). Last result commit: `654fede`.
* Standard axioms only, no `sorry`, no `native_decide`.
* Rule: do not change the definitions in `BBB/Spec.lean`. Only the threshold number in
  `MainStatement` may be updated when a new threshold is proved.
* Overhead 461 = writer (a + b + e + 72) + 366 machine states + 2 beep states of `topM`;
  K = 13 * 6^2 = 468. UPDATE: now 427 = writer (a+b+e+42, looping, `IPWrite`) + 366 + 2, K = 3*12^2 = 432. UPDATE 2: round program BProg8 (355 machine states), K = 17*5^2 = 425, overhead 423.

## Tasks

### 1. Verification (do first)

- [ ] `lake build` passes; `grep -rn sorry BBB/` is empty; `#print axioms BBB.Coq.main` shows
      only `propext`, `Classical.choice`, `Quot.sound`.
- [x] Independent checks for N0 = 468 done (leanchecker exit 0; nanoda: 11006 declarations,
      no errors), recorded in `CHECKS.md`. Commands there; on Windows give `export_file_path`
      relative to the directory where `nanoda_bin` runs.

### 2. Lowering N0 further

- [ ] **K granularity** (up to 7 states): overhead 461 but K = 468. Look for another form of K
      (or a different INIT) whose K is closer to the overhead, without adding DAG nodes that
      cost more than they save.
- [ ] **Program-level savings** (`BBB/BProg5.lean`): each register removed saves 4 states
      (2 chain states + 2 writer cells), each DAG node removed saves 1. Candidates: merge
      LEFT/RIGHT (orientation flag), `divmod` without `skip`, reuse scratch registers.
      Measure first with the prototype (`tools/IPSim.lean`, `lake build ipsim`) or by
      recomputing `nodes.length` / the reachable state count in `IPSmall`.
- [ ] **Writer** (up to ~50 states): 52 cells for the dummy and the empty register blocks.
      Try a bootstrap loop in the style of A. J. Wade's 6-state boot.
- [ ] **Beep states** (1 state): `topM` uses a beep and a back state; a top level of our own
      with a single beep state would save one.

### 3. After every new N0

- [ ] Update the threshold in `Spec.lean` / `Coq.lean` (number only), `README.md` (title,
      history table, file map), `AUDIT.md`, `notes/ip-backend.md`, `CLAUDE.md`,
      `VIDEO_BRIEF.md` (update note at the top).
- [ ] Rerun the independent checks and update `CHECKS.md`.

## Where things are

| file | content |
|---|---|
| `BBB/IPT.lean` | abstract tree machine, `compile = comp ∘ desugar ∘ rassoc`, `compile_correct'`, valid paths |
| `BBB/IPTC.lean` | counted, localised runs `CR`, `compile_correctC` |
| `BBB/IPTM.lean` | the Turing machine `mach P`, tape lemmas, `sim_reach`, `sim_reachC`, writer `writeR`, `restrict` |
| `BBB/IPSmall.lean` | concrete tree `mainT`, DAG table, kernel checks, state set (366), rounds (`abs_sim`, `tm_round`), final theorem |
| `BBB/IPProto.lean`, `BBB/IPProto2.lean`, `tools/IPSim.lean` | executable prototypes and test driver (not part of the proof) |

## Pitfalls

* `IPT.descend` is defined by well-founded recursion, so `decide` gets stuck on it; use
  `simp [IPT.descend]`.
* Never run `St.sem` on function registers in compiled code (exponential recomputation of
  closures); the test driver uses the array interpreter `semA`.
* `set x := e` also rewrites earlier hypotheses, which can make later `rw` fail; prefer
  explicit expressions or state equalities before the `set`.
* State the kernel checks on `P.tbl` / `P.root` directly (`den_main`); unifying them with
  `tbl` / `root` makes the elaborator evaluate the table.
* The kernel checks in `IPSmall` take about two minutes.
