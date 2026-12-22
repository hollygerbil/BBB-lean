# Independent checks

All run with the toolchain `leanprover/lean4:v4.36.0` (the checkers ship with it).
The [latest checks](#the-45-state-machine-2026-12-22) were run at N₀ = 45. Sections 1-3 below were first written on 2026-12-08 at N₀ = 84; the commands still apply. Previous: 2026-11-30 at N₀ = 400 (BProg10). (Earlier runs: 2026-11-29 at N₀ = 4608, 2026-11-30 at N₀ = 539, 468, 432, 425 and 405.)

## 1. Lean build

```
lake build
```
Builds every module and checks every proof in the Lean kernel. Result: success.
`#print axioms` of `BBB.Sub.BBB_gt_iterBB_84` and `BBB.Sub.BBBlit_gt_iterBB_84` gives the same three axioms.
No `sorry` anywhere (`grep -rn sorry BBB/` is empty), no `native_decide`.

```lean
import BBB
#print axioms BBB.Coq.main
-- 'BBB.Coq.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2. leanchecker (replay from .olean files)

```
lake env <toolchain>/bin/leanchecker BBB.Coq
```
Replays the declarations of the final module through the kernel from the compiled `.olean`
files, independently of the elaborator. Result: exit code 0, no errors (16 s).

## 3. nanoda (independent kernel, written in Rust)

Export the main theorem and everything it depends on, then check it with a different kernel:

```
lake env <toolchain>/bin/leanexport BBB.Coq -- BBB.Coq.main > main.export   # nanoda takes a few minutes
<toolchain>/bin/nanoda_bin config.json
```
with `config.json`:
```json
{
  "export_file_path": "main.export",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": false,
  "nat_extension": true,
  "string_extension": true,
  "pp_declars": ["BBB.Coq.MainStatement", "BBB.Coq.main"],
  "pp_to_stdout": true,
  "print_success_message": true
}
```
Only the three standard axioms are permitted; any declaration using another axiom would fail.
(On Windows, give `export_file_path` relative to the directory where `nanoda_bin` runs.)
Result:
```
def BBB.Coq.MainStatement : Prop :=
  forall (N : Nat) (hN : LE.le (OfNat.ofNat 84) N) (bb : Nat → Nat),
  (forall (k : Nat) (hk : LT.lt (OfNat.ofNat 0) k), BBB.Coq.BB_is _ (bb k)) → (forall (B : Nat),
  BBB.Coq.BBB_is _ B → LT.lt (Nat.iterate bb (bb N) N) B)

theorem BBB.Coq.main : BBB.Coq.MainStatement := _

Checked 12909 declarations with no errors
```

## What these checks do not cover

* Whether the definitions in `BBB/Spec.lean` mean what they should: that has to be read by a
  human (≈ 100 lines). They transliterate the Coq-BBB4 definitions; see `AUDIT.md`.
* Style: after the lint cleanup (see below) about 50 linter warnings remain on purpose, and a
  few proofs raise `maxHeartbeats`. None of this affects soundness.

## Lint cleanup (2026-11-29)

Of 579 linter warnings about 530 were removed, in four commits, with a full `lake build`
after each step (and `#print axioms BBB.Coq.main` unchanged at the end):

1. ~180 deprecated lemma names replaced by their successors (`if_pos` → `ite_eq_left`,
   `if_true` → `ite_true`, `dif_pos` → `dite_eq_left`, …). Each successor was checked to have
   exactly the same statement, so no proof changes meaning.
2. 183 unused `simp` arguments removed, each at the exact position reported by Lean.
3. 56 unused variables marked with `_`.
4. 11 `<;>` replaced by `;` where only one goal exists, ~10 no-op tactics removed
   (`try ring`, `try regs`, `dsimp only`, `push_cast` that changed nothing).

Left on purpose: 38 `simp` calls whose only argument is unused (removing it leaves an empty
list, less clear), the "class definition is semireducible" note on three internal `Fintype`
helpers (changing their reducibility could affect instance search elsewhere), and a few
single style notes.

## The 84-state machine (2026-12-07): `BBB.Sub.BBB_gt_iterBB_84`

- `lake build BBB.SubTop`: success. `#print axioms BBB.Sub.BBB_gt_iterBB_84` (and `BBBlit_...`):
  propext, Classical.choice, Quot.sound.
- leanchecker: exit 0 on each of BBB.SubGuest, SubRound, SubChain, SubTstar, SubMach, SubZip,
  SubLay, SubPh1, SubPh2, SubPh3, SubPh4, SubExh, SubRun, SubCode, SubTop.
- nanoda: `leanexport BBB.SubTop -- BBB.Sub.BBB_gt_iterBB_84 BBB.Sub.BBBlit_gt_iterBB_84`
  (112 MB), same config as above with `pp_declars = ["BBB.Sub.BBB_gt_iterBB_84"]`:
  "Checked 12909 declarations with no errors" (3 min 10 s). Printed statement:
  `theorem BBB.Sub.BBB_gt_iterBB_84 (N : Nat) (_ : GE.ge N 84) : LT.lt (Nat.iterate BBB.BB (BBB.BB N) N) (BBB.BBB N)`.
- Machine file: `python tools/sub100/isocheck.py bbb84.txt lean84.dump AN` (in tools/sub100):
  bbb84.txt is isomorphic to the Lean machine `Mm` (84 states, 168 transitions, beep state AN).
- After connecting to the trusted statement (Spec.lean / Coq.lean, N ≥ 84, 2026-12-07):
  `#print axioms BBB.Coq.main`: the three standard axioms; `leanchecker BBB.Coq`: exit 0;
  nanoda on `leanexport BBB.Coq -- BBB.Coq.main`: "Checked 12909 declarations with no errors",
  printed MainStatement with `84 ≤ N`.
- Final chain (2026-12-07): `BBB_gt_iterBB_84` = 84-state machine for N ≤ 2^14,
  `BBB_gt_iterBB_400` (IPSmall) above. leanchecker BeepBound / SubTop / Coq: exit 0.
- Rerun 2026-12-08: `lake build` OK, axioms as above, leanchecker BBB.Coq exit 0, nanoda on
  `BBB.Coq.main`: "Checked 12909 declarations with no errors".

## The 82-state machine (2026-12-13): `BBB.Sub.BBB_gt_iterBB_82`

- Machine: merged m14 (`MACH=m14 python tools/sub100/genlean.py` writes BBB/SubMach.lean).
- `lake build BBB.SubTop`: success. `#print axioms BBB.Sub.BBB_gt_iterBB_82` (and `BBBlit_...`):
  propext, Classical.choice, Quot.sound.
- leanchecker: exit 0 on each of BBB.SubMach, SubZip, SubLay, SubPh1, SubPh2, SubPh3, SubPh4,
  SubExh, SubRun, SubCode, SubTop.
- nanoda: `leanexport BBB.SubTop -- BBB.Sub.BBB_gt_iterBB_82 BBB.Sub.BBBlit_gt_iterBB_82`
  (94 MB), `pp_declars = ["BBB.Sub.BBB_gt_iterBB_82"]`: "Checked 12793 declarations with no
  errors" (2 min). Printed statement:
  `theorem BBB.Sub.BBB_gt_iterBB_82 (N : Nat) (_ : GE.ge N 82) : LT.lt (Nat.iterate BBB.BB (BBB.BB N) N) (BBB.BBB N)`.
- Machine file: `python isocheck.py bbb82.txt lean82.dump AM` (in tools/sub100; dump by
  `lake env lean tools/sub100/Dump82.lean`): ISOMORPHIC, 82 states, 164 transitions, beep AM.
- Spec.lean / Coq.main still state N >= 84 (via the corollary `BBB_gt_iterBB_84`); moving them
  to 82 waits for the user's approval.


## The 81-state machine (2026-12-13): `BBB.Sub.BBB_gt_iterBB_81`

- Machine: merged m17 (`MACH=m17 python tools/sub100/genlean.py` writes BBB/SubMach.lean).
- `lake build BBB.SubTop`: success. `#print axioms BBB.Sub.BBB_gt_iterBB_81` (and `BBBlit_...`):
  propext, Classical.choice, Quot.sound (tools/sub100/Ax81.lean).
- leanchecker: exit 0 on each of BBB.SubMach, SubZip, SubLay, SubPh1, SubPh2, SubPh3, SubPh4,
  SubExh, SubRun, SubCode, SubChain, SubTop.
- nanoda: `leanexport BBB.SubTop -- BBB.Sub.BBB_gt_iterBB_81 BBB.Sub.BBBlit_gt_iterBB_81`
  (95 MB), `pp_declars = ["BBB.Sub.BBB_gt_iterBB_81"]`: "Checked 12813 declarations with no errors".
- Machine file: `python isocheck.py bbb81.txt lean81.dump AM` (in tools/sub100; dump by
  `lake env lean tools/sub100/Dump81.lean`): ISOMORPHIC, 81 states, 162 transitions, beep AM.
- Spec.lean / Coq.main still state N >= 84 (via the corollary `BBB_gt_iterBB_84`); moving them
  waits for the user's approval.

## The 79-state machine (2026-12-13): `BBB.Sub.BBB_gt_iterBB_79`

- Machine: merged m18 (`MACH=m18 python tools/sub100/genlean.py` writes BBB/SubMach.lean).
- `lake build BBB.SubTop`: success. `#print axioms BBB.Sub.BBB_gt_iterBB_79` (and `BBBlit_...`):
  propext, Classical.choice, Quot.sound (tools/sub100/Ax79.lean).
- leanchecker: exit 0 on each of BBB.SubMach, SubZip, SubLay, SubPh1, SubPh2, SubPh3, SubPh4,
  SubExh, SubRun, SubCode, SubChain, SubTop (tools/sub100/ls/checks79.log).
- nanoda: `leanexport BBB.SubTop -- BBB.Sub.BBB_gt_iterBB_79 BBB.Sub.BBBlit_gt_iterBB_79`
  (95 MB), `pp_declars = ["BBB.Sub.BBB_gt_iterBB_79"]`: "Checked 12819 declarations with no errors".
- Machine file: `python isocheck.py bbb79.txt lean79.dump AK` (in tools/sub100; dump by
  `lake env lean tools/sub100/Dump79.lean`): ISOMORPHIC, 79 states, 158 transitions, beep AK.
- Spec.lean / Coq.main still state N >= 84 (via the corollary `BBB_gt_iterBB_84`); moving them
  waits for the user's approval.

## The 78-state machine (2026-12-13): `BBB.Sub.BBB_gt_iterBB_78`

- Machine: merged m19 (`MACH=m19 python tools/sub100/genlean.py` writes BBB/SubMach.lean).
- `lake build` (whole project): success. `#print axioms BBB.Sub.BBB_gt_iterBB_78` (and `BBBlit_...`):
  propext, Classical.choice, Quot.sound (tools/sub100/Ax78.lean). No `sorry` in the Sub files.
- leanchecker: exit 0 on each of BBB.SubMach, SubZip, SubLay, SubPh1, SubPh2, SubPh3, SubPh4,
  SubExh, SubRun, SubCode, SubChain, SubTop (tools/sub100/ls/checks78.log).
- nanoda: `leanexport BBB.SubTop -- BBB.Sub.BBB_gt_iterBB_78 BBB.Sub.BBBlit_gt_iterBB_78`
  (95 MB), `pp_declars = ["BBB.Sub.BBB_gt_iterBB_78"]`: "Checked 12827 declarations with no errors".
- Machine file: `python isocheck.py bbb78.txt lean78.dump AK` (in tools/sub100; dump by
  `lake env lean tools/sub100/Dump78.lean`): ISOMORPHIC, 78 states, 156 transitions, beep AK.
- Spec.lean `MainStatement` / `Coq.main` moved to N >= 78 (user approved 2026-12-13; via
  `Sub.BBBlit_gt_iterBB_78`): `lake build` OK; `#print axioms BBB.Coq.main` (and `main_coq`): propext,
  Classical.choice, Quot.sound; `leanchecker BBB.Coq`: exit 0; nanoda on
  `leanexport BBB.Coq -- BBB.Coq.main`: "Checked 12938 declarations with no errors".

## The 77-state machine (2026-12-13): `BBB.Sub.BBB_gt_iterBB_77`

- Machine: merged m20 (raw 89, found by the raw-level search tools/sub100/ls/rawls.cpp, merged by
  the exact SAT partition: `PART=ls/part20.txt MACH=m20 python mergetool.py`, then
  `MACH=m20 python tools/sub100/genlean.py`). harness7 (30 rounds + 11 custom) and lockstep
  (77 vs raw 89) ALL OK.
- `lake build` (whole project): success. `#print axioms BBB.Sub.BBB_gt_iterBB_77` (and `BBBlit_...`):
  propext, Classical.choice, Quot.sound (tools/sub100/Ax77.lean). No `sorry` in the Sub files.
- leanchecker: exit 0 on each of BBB.SubMach, SubZip, SubLay, SubPh1, SubPh2, SubPh3, SubPh4,
  SubExh, SubRun, SubCode, SubChain, SubTop (tools/sub100/ls/checks77.log).
- Machine file: `python isocheck.py bbb77.txt lean77.dump AI` (in tools/sub100; dump by
  `lake env lean tools/sub100/Dump77.lean`): ISOMORPHIC, 77 states, 154 transitions, beep AI.
- nanoda: `leanexport BBB.SubTop -- BBB.Sub.BBB_gt_iterBB_77 BBB.Sub.BBBlit_gt_iterBB_77`,
  `pp_declars = ["BBB.Sub.BBB_gt_iterBB_77"]`: "Checked 12832 declarations with no errors".
- Spec.lean `MainStatement` / `Coq.main` moved to N >= 77 (user approved 2026-12-13; via
  `Sub.BBBlit_gt_iterBB_77`): `lake build` OK; `#print axioms BBB.Coq.main` (and `main_coq`): propext,
  Classical.choice, Quot.sound (tools/sub100/AxCoq77.lean); `leanchecker BBB.Coq`: exit 0; nanoda on
  `leanexport BBB.Coq -- BBB.Coq.main`: "Checked 12943 declarations with no errors".

## The 76-state machine (2026-12-13): `BBB.Sub.BBB_gt_iterBB_76`

- Machine: merged m21 (raw 89, rawls from raw20; exact SAT partition `PART=ls/part21.txt`). harness7
  (30 rounds + 11 custom; the failure-walk detour's PlRv-on-0 is not counted as a fail event) and
  lockstep (76 vs raw 89) ALL OK.
- `lake build` (whole project): success. `#print axioms BBB.Sub.BBB_gt_iterBB_76` (and `BBBlit_...`):
  propext, Classical.choice, Quot.sound (tools/sub100/Ax76.lean). No `sorry` in the Sub files.
- leanchecker: exit 0 on each of the 12 Sub modules (tools/sub100/ls/checks76.log).
- nanoda: `leanexport BBB.SubTop -- BBB.Sub.BBB_gt_iterBB_76 BBB.Sub.BBBlit_gt_iterBB_76`:
  "Checked 12836 declarations with no errors".
- Machine file: `python isocheck.py bbb76.txt lean76.dump AH`: ISOMORPHIC, 76 states, 152
  transitions, beep AH.
- Spec.lean `MainStatement` / `Coq.main` moved to N >= 76 (user approved 2026-12-13; via
  `Sub.BBBlit_gt_iterBB_76`): `lake build` OK; axioms of `Coq.main` / `main_coq` standard
  (tools/sub100/AxCoq76.lean); `leanchecker BBB.Coq`: exit 0; nanoda on `leanexport BBB.Coq --
  BBB.Coq.main`: "Checked 12947 declarations with no errors".

## The 74-state machine (2026-12-14): `BBB.Sub.BBB_gt_iterBB_74`

- Machine: merged m23 (raw 91 = m21 + the GUI raw-search 75 edits (Cf1, K2f, Wc2f, new Kq) + the
  74 edits (Dn, Ef, Ff4, Ga0, Ga1, Ga1v, new Gx), minimised by rawmin against raw21; exact SAT
  partition `PART=ls/part23.txt`, clique 74 = k, so 74 is optimal for this raw design). harness7
  (30 rounds + 11 custom; the quiet-end bounce Cf1 -> K2f -> Wc2f and the append-0 rollback at
  Ga1v are mapped to the reference events) and lockstep (74 vs raw 91) ALL OK.
- `lake build BBB.SubTop`: success. `#print axioms BBB.Sub.BBB_gt_iterBB_74` (and `BBBlit_...`):
  propext, Classical.choice, Quot.sound (tools/sub100/Ax74.lean). No `sorry` in the Sub files.
- leanchecker: exit 0 on each of SubMach, SubZip, SubLay, SubPh1, SubPh2, SubPh3, SubPh4, SubExh,
  SubRun, SubCode, SubTop (tools/sub100/ls/checks74.log).
- nanoda: `leanexport BBB.SubTop -- BBB.Sub.BBB_gt_iterBB_74 BBB.Sub.BBBlit_gt_iterBB_74` (95 MB),
  `pp_declars = ["BBB.Sub.BBB_gt_iterBB_74"]`: "Checked 12844 declarations with no errors".
- Machine file: `MACH=m23 python exportm.py` -> bbb74.txt (beep AI = Ff1);
  `python isocheck.py bbb74.txt lean74.dump AI` (dump by `lake env lean tools/sub100/Dump74.lean`):
  ISOMORPHIC.
- Spec.lean `MainStatement` / `Coq.main` moved to N >= 74 (user approved 2026-12-14; via
  `Sub.BBBlit_gt_iterBB_74`): `lake build BBB.Coq` OK; axioms of `Coq.main` / `main_coq` standard
  (tools/sub100/AxCoq74.lean); `leanchecker BBB.Coq`: exit 0 (51 s); nanoda on `leanexport BBB.Coq --
  BBB.Coq.main` (96 MB): "Checked 12955 declarations with no errors", MainStatement printed with
  `74 ≤ N`.

## Pre-publication rerun at N₀ = 74 (2026-12-17)

- Clean build: the project's own build outputs (`.lake/build/lib/lean/BBB*`, `.lake/build/ir/BBB`)
  deleted, then `lake build`: "Build completed successfully (18430 jobs)", 17 min.
- `grep -rn "sorry\|native_decide" BBB/`: empty.
- `#print axioms` of `BBB.Coq.main`, `BBB.Sub.BBB_gt_iterBB_74`, `BBB.Sub.BBBlit_gt_iterBB_74`:
  propext, Classical.choice, Quot.sound.
- `leanchecker BBB.Coq`: exit 0 (17 s).
- nanoda on `leanexport BBB.Coq -- BBB.Coq.main`: MainStatement printed with `74 ≤ N`,
  "Checked 12955 declarations with no errors".
- Machine file: fresh dump `lake env lean tools/sub100/Dump74.lean` is byte-identical to
  tools/sub100/lean74.dump; `python tools/sub100/isocheck.py machine/bbb74.txt <dump> AI`:
  ISOMORPHIC (74 of 74 states reachable, 148 transitions, beep Lean 34 -> AI).

## Rerun before announcement (2026-12-21)

- Clean build (project outputs deleted): "Build completed successfully (18430 jobs)", 22 min.
- No `sorry` / `native_decide` in BBB/. Axioms of `BBB.Coq.main`, `main_coq`, `BBB.Sub.BBB_gt_iterBB_74`,
  `BBBlit_gt_iterBB_74`: propext, Classical.choice, Quot.sound; MainStatement printed with `74 ≤ N`.
- `leanchecker BBB.Coq`: exit 0 (34 s). nanoda on `leanexport BBB.Coq -- BBB.Coq.main`:
  "Checked 12955 declarations with no errors".

## The 71-state machine (2026-12-22)

- `lake build` completed successfully (18,430 jobs). The only edits to `BBB/Spec.lean` replace
  74 with 71. The Lean sources under `BBB/` contain no `sorry` or `native_decide`.
- `lake env lean tools/sub100/Ax71.lean` prints the current `MainStatement` with
  `71 ≤ N`. The theorems `BBB.Coq.main`, `BBB.Coq.main_coq`, `BBB.Sub.BBB_gt_iterBB_71`
  and `BBB.Sub.BBBlit_gt_iterBB_71` depend only on `propext`,
  `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` exited successfully. Running nanoda as in section 3
  on the new export of `BBB.Coq.main` reported “Checked 12959 declarations with no errors”.
- The [reproduction commands](notes/proof-71.md#reproduction) compare the exported text
  with a fresh Lean dump. All 71 states and all 142 transitions matched. State 28 maps to
  `AC`. The blank-tape simulation reached budget 52 after 582,050 steps. The 235 separate
  round tests included 219 beeping rounds and 16 quiet rounds. These are finite tests.

## The 68-state machine (2026-12-22)

- `lake build` succeeded. Compared with the original 74-state result,
  `BBB/Spec.lean` differs only by the substitution of 68 for 74.
  The Lean sources contain no `sorry` or `native_decide`.
- `lake env lean tools/sub100/Ax68.lean` prints `68 ≤ N` in `MainStatement`.
  The only axioms of `BBB.Coq.main`, `BBB.Coq.main_coq`,
  `BBB.Sub.BBB_gt_iterBB_68` and `BBB.Sub.BBBlit_gt_iterBB_68`
  are `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` exited successfully. Using the export
  and configuration in section 3, nanoda checked 13,140 declarations
  with no errors and printed the statement with threshold 68.
- The [reproduction commands](notes/proof-68.md#reproduction) compare
  the text export with a fresh Lean dump. All 68 states and 136
  transitions matched. State 28 maps to the beep state `AC`.
  The simulation suite also passed all 1,058 prepared rounds.

## The 67-state machine (2026-12-22)

- `lake build` succeeded. Replacing every occurrence of 74 with 67 in
  `BBB/Spec.lean` from commit `1e4d935` reproduces the new file byte for
  byte. The Lean sources contain no `sorry` or `native_decide`.
- `lake env lean tools/sub100/Ax67.lean` prints `67 ≤ N` in `MainStatement`.
  The only axioms of `BBB.Coq.main`, `BBB.Coq.main_coq`,
  `BBB.Sub.BBB_gt_iterBB_67` and `BBB.Sub.BBBlit_gt_iterBB_67`
  are `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` exited successfully. With the export and
  configuration in section 3, nanoda checked 13,109 declarations with
  no errors and printed the statement with threshold 67.
- The [reproduction commands](notes/proof-67.md#reproduction) compare
  the published machine with a fresh Lean dump. All 67 states and
  134 transitions matched. The beep state at index 28 maps to `AC`.
  The simulator passed all 1,058 prepared rounds.

## The 65-state machine (2026-12-22)

At `5ddc275` the stronger theorem was `BBB.Coq.main_65` with `MainStatement`
still at 67. The build, axiom check and replay succeeded. Nanoda checked
13,071 declarations. All 130 transitions matched the exported table.

## The 64-state machine (2026-12-22)

- The [reproduction commands](notes/proof-64.md#reproduction) passed. The
  specification matches commit `1e4d935` with only 74 replaced by 64.
- `lake build` and `lake env leanchecker BBB.Coq` succeeded. The only
  axioms of `BBB.Coq.main` and `BBB.Coq.main_64` were `propext`,
  `Classical.choice` and `Quot.sound`. Nanoda checked 13,239 declarations
  with no errors and printed `MainStatement` at 64.
- All 64 states and 128 transitions matched the Lean table, with beep
  index 27 mapped to `AB`. The simulator checked 1,058 prepared rounds
  (9,887,704 steps, 887 beeping) and 1,066,581 steps from blank tape.

## The 63-state machine (2026-12-22)

- The [reproduction commands](notes/proof-63.md#reproduction) passed.
  The only change to `BBB/Spec.lean` from `1e4d935` is replacing 74 with 63.
- `lake build` succeeded. The types and axiom report from
  `lake env lean tools/sub100/Ax63.lean` give `63 ≤ N` and only
  `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` exited successfully. Nanoda checked
  13,202 declarations with no errors, including `BBB.Coq.main_63` and
  `BBB.Coq.main : MainStatement`. It printed the bound 63.
- All 63 states and 126 transitions in the exported machine matched
  the Lean dump, including the beep state at index 26 (`AA`).
  The simulator checked 1,058 prepared rounds (10,739,240 steps,
  885 beeping) and 3,844,581 steps on blank tape through budget 100.

## The 62-state machine (2026-12-22)

- The [reproduction commands](notes/proof-62.md#reproduction) passed.
  The only change to `BBB/Spec.lean` from `1e4d935` is replacing 74 with 62.
- `lake build` completed all 18,430 jobs. The statement printed by
  `lake env lean tools/sub100/Ax62.lean` has `62 ≤ N`. The reported
  axioms are `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,021 declarations
  with no errors, including `BBB.Coq.main_62` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 62.
- All 62 states and 124 transitions matched the Lean table, including
  beep index 25 (`Z`). The simulator checked 1,058 prepared rounds
  (7,373,416 steps, 919 beeping) and 476,156 steps from blank tape
  through budget 100, reaching the start of budget 103.

## The 61-state machine (2026-12-22)

- The [reproduction commands](notes/proof-61.md#reproduction) passed.
  Comparing `BBB/Spec.lean` against `1e4d935` after replacing 74 with 61
  gave byte-identical files.
- `lake build` completed all 18,430 jobs. `lake env lean tools/sub100/Ax61.lean`
  printed the bound `61 ≤ N` and only `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,023 declarations
  with no errors, including `BBB.Coq.main_61` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 61.
- All 61 states and 122 transitions matched the Lean table, including
  beep index 24 (`Y`). The simulator checked 1,058 prepared rounds
  (7,366,208 steps, 919 beeping) and 343,665 steps from blank tape
  through budget 100, reaching the start of budget 102.

## The 60-state machine (2026-12-22)

- The [reproduction commands](notes/proof-60.md#reproduction) passed.
  Comparing `BBB/Spec.lean` against `1e4d935` after replacing 74 with 60
  gave byte-identical files.
- `lake build` completed all 18,430 jobs. `lake env lean tools/sub100/Ax60.lean`
  printed the bound `60 ≤ N` and only `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,026 declarations
  with no errors, including `BBB.Coq.main_60` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 60.
- All 60 states and 120 transitions matched the Lean table, including
  beep index 22 (`W`). The simulator checked 1,058 prepared rounds
  (7,410,438 steps, 919 beeping) and 1,590,167 steps from blank tape
  through budget 100, reaching the start of budget 103.

## The 58-state machine (2026-12-22)

- The [reproduction commands](notes/proof-58.md#reproduction) passed.
  Comparing `BBB/Spec.lean` against `1e4d935` after replacing 74 with 58
  gave byte-identical files.
- `lake build` completed all 18,430 jobs. `lake env lean tools/sub100/Ax58.lean`
  printed the bound `58 ≤ N` and only `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,029 declarations
  with no errors, including `BBB.Coq.main_58` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 58.
- All 58 states and 116 transitions matched the Lean table, including
  beep index 22 (`W`). The simulator checked 1,058 prepared rounds
  (5,281,778 steps, 918 beeping) and 468,787 steps from blank tape
  through budget 100, reaching the start of budget 103.

## The 57-state machine (2026-12-22)

- The [reproduction commands](notes/proof-57.md#reproduction) passed.
  Comparing `BBB/Spec.lean` against `1e4d935` after replacing 74 with 57
  gave byte-identical files.
- `lake build` completed all 18,430 jobs. `lake env lean tools/sub100/Ax57.lean`
  printed the bound `57 ≤ N` and only `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,027 declarations
  with no errors, including `BBB.Coq.main_57` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 57.
- All 57 states and 114 transitions matched the Lean table, including
  beep index 21 (`V`). The simulator checked 1,058 prepared rounds
  (5,280,990 steps, 918 beeping) and 468,761 steps from blank tape
  through budget 100, reaching the start of budget 103.

## The 56-state machine (2026-12-22)

- The [reproduction commands](notes/proof-56.md#reproduction) passed.
  Comparing `BBB/Spec.lean` against `1e4d935` after replacing 74 with 56
  gave byte-identical files.
- `lake build` completed all 18,432 jobs. `lake env lean tools/sub100/Ax56.lean`
  printed the bound `56 ≤ N` and only `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,003 declarations
  with no errors, including `BBB.Coq.main_56` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 56.
- All 56 states and 112 transitions matched the Lean table, including
  beep index 21 (`V`). The simulator checked 1,058 prepared rounds
  (6,884,806 steps, 919 beeping) and 8,614,643 steps from blank tape
  through budget 100, reaching the start of budget 101.

## The 55-state machine (2026-12-22)

- The [reproduction commands](notes/proof-55.md#reproduction) passed.
  Comparing `BBB/Spec.lean` against `1e4d935` after replacing 74 with 55
  gave byte-identical files.
- `lake build` completed all 18,436 jobs. `lake env lean tools/sub100/Ax55.lean`
  printed the bound `55 ≤ N` and only `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,100 declarations
  with no errors, including `BBB.Coq.main_55` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 55.
- All 55 states and 110 transitions matched the Lean table, including
  beep index 21 (`V`). The simulator checked 1,058 prepared rounds
  (16,790,672 steps, 912 beeping) and 31,540 steps from blank tape
  through budget 46, reaching the start of budget 52.
  The longer prefix test reached 1,521,130 steps from blank and checked
  333 consecutive rollbacks. Separate guest checks covered 3,510 runs
  and 11,698 commands, including 399 full cycles and 567 rollbacks.

## The 54-state machine (2026-12-22)

- The [reproduction commands](notes/proof-54.md#reproduction) passed.
  Comparing `BBB/Spec.lean` against `1e4d935` after replacing 74 with 54
  gave byte-identical files.
- `lake build` completed all 18,436 jobs. `lake env lean tools/sub100/Ax54.lean`
  printed the bound `54 ≤ N` and only `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,107 declarations
  with no errors, including `BBB.Coq.main_54` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 54.
- All 54 states and 108 transitions matched the Lean table, including
  beep index 20 (`U`). The simulator checked 1,058 prepared rounds
  (16,779,534 steps, 912 beeping) and 1,077,022,263 steps from blank tape
  through budget 3, reaching the start of budget 16,391.
  The trace checked all 16,383 consecutive rollbacks. Separate guest
  checks covered 3,510 runs and 11,698 command boundaries.

## The 53-state machine (2026-12-22)

- The [reproduction commands](notes/proof-53.md#reproduction) passed.
  Comparing `BBB/Spec.lean` against `1e4d935` after replacing 74 with 53
  gave byte-identical files.
- `lake build` completed all 18,436 jobs. `lake env lean tools/sub100/Ax53.lean`
  printed the bound `53 ≤ N` and only `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,106 declarations
  with no errors, including `BBB.Coq.main_53` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 53.
- All 53 states and 106 transitions matched the Lean table, including
  beep index 20 (`U`). The simulator checked 1,058 prepared rounds
  (16,767,616 steps, 912 beeping) and 1,077,022,205 steps from blank tape
  through budget 3, reaching the start of budget 16,391.
  The trace checked all 16,383 consecutive rollbacks. The guest test
  checked 11,698 commands in 3,510 runs, including 399 full cycles.

## The 52-state machine (2026-12-22)

- The [reproduction commands](notes/proof-52.md#reproduction) passed.
  Comparing `BBB/Spec.lean` against `1e4d935` after replacing 74 with 52
  gave byte-identical files.
- `lake build` completed all 18,436 jobs. `lake env lean tools/sub100/Ax52.lean`
  printed the bound `52 ≤ N` and only `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,129 declarations
  with no errors, including `BBB.Coq.main_52` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 52.
- All 52 states and 104 transitions matched the Lean table, including
  beep index 20 (`U`). The simulator checked 1,058 prepared rounds
  (17,145,212 steps, 912 beeping) and 243,199 steps from blank tape
  through budget 76, reaching the start of budget 86.
  The additional prefix test checked the tape after each of 512 rollbacks
  through step 4,898,765. The guest test covered 3,510 runs with 11,698
  command checks, 399 full cycles and 567 rollbacks.

## The 50-state machine (2026-12-22)

- The [reproduction commands](notes/proof-50.md#reproduction) passed.
  Comparing `BBB/Spec.lean` against `1e4d935` after replacing 74 with 50
  gave byte-identical files.
- `lake build` completed all 18,444 jobs. `lake env lean tools/sub100/Ax50.lean`
  printed the bound `50 ≤ N` and only `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,174 declarations
  with no errors, including `BBB.Coq.main_50` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 50.
- All 50 states and 100 transitions matched the Lean table, including
  beep index 46 (`AU`). The simulator checked 11,956 separate placements,
  1,060 prepared rounds
  (14,862,620 steps, 410 beeping) and 183,904 steps from blank tape
  through budget 68, reaching the start of budget 81.

## The 49-state machine (2026-12-22)

- The [reproduction commands](notes/proof-49.md#reproduction) passed.
  Comparing `BBB/Spec.lean` against `1e4d935` after replacing 74 with 49
  gave byte-identical files.
- `lake build` completed all 18,444 jobs. `lake env lean tools/sub100/Ax49.lean`
  printed the bound `49 ≤ N` and only `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,175 declarations
  with no errors, including `BBB.Coq.main_49` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 49.
- All 49 states and 98 transitions matched the Lean table, including
  beep index 46 (`AU`). The simulator checked 11,956 separate placements,
  1,060 prepared rounds
  (14,868,160 steps, 410 beeping) and 49,082 steps from blank tape
  through budget 47, reaching the start of budget 56.

## The 48-state machine (2026-12-22)

- The [reproduction commands](notes/proof-48.md#reproduction) passed.
  Comparing `BBB/Spec.lean` against `1e4d935` after replacing 74 with 48
  gave byte-identical files.
- `lake build` completed all 18,444 jobs. `lake env lean tools/sub100/Ax48.lean`
  printed the bound `48 ≤ N` and only `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,159 declarations
  with no errors, including `BBB.Coq.main_48` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 48.
- All 48 states and 96 transitions matched the Lean table, including
  beep index 46 (`AU`). The simulator checked 11,956 separate placements,
  512 complete final queries and 128 restarts. It also checked 35,603,902 steps
  from blank tape through the start of the 2,059-bit query.

## The 47-state machine (2026-12-22)

- The [reproduction commands](notes/proof-47.md#reproduction) passed.
  Comparing `BBB/Spec.lean` against `1e4d935` after replacing 74 with 47
  gave byte-identical files.
- `lake build` completed all 18,448 jobs. `lake env lean tools/sub100/Ax47.lean`
  printed the bound `47 ≤ N` and only `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,300 declarations
  with no errors, including `BBB.Coq.main_47` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 47.
- All 47 states and 94 transitions matched the Lean table, including
  beep index 43 (`AR`). The simulator checked 17,504 separate placements,
  640 complete final queries and 128 restarts. It also checked 18,872,058 steps
  from blank tape through the start of the 1,032-bit query.

## The 46-state machine (2026-12-22)

- The [reproduction commands](notes/proof-46.md#reproduction) passed.
  Comparing `BBB/Spec.lean` against `1e4d935` after replacing 74 with 46
  gave byte-identical files.
- `lake build` completed all 18,446 jobs. `lake env lean tools/sub100/Ax46.lean`
  printed the bound `46 ≤ N` and only `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,205 declarations
  with no errors, including `BBB.Coq.main_46` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 46.
- All 46 states and 92 transitions matched the Lean table, including
  beep index 41 (`AP`). The simulator checked 32,096 separate placements,
  640 complete final queries through restart. It also checked 18,875,870 steps
  from blank tape through the start of the second pass.

## The 45-state machine (2026-12-22)

- The [reproduction commands](notes/proof-45.md#reproduction) passed.
  Comparing `BBB/Spec.lean` against `1e4d935` after replacing 74 with 45
  gave byte-identical files.
- `lake build` completed all 18,446 jobs. `lake env lean tools/sub100/Ax45.lean`
  printed the bound `45 ≤ N` and only `propext`, `Classical.choice` and `Quot.sound`.
- `lake env leanchecker BBB.Coq` succeeded. Nanoda checked 13,212 declarations
  with no errors, including `BBB.Coq.main_45` and `BBB.Coq.main : MainStatement`.
  Its printed statement also has bound 45.
- All 45 states and 90 transitions matched the Lean table, including
  beep index 40 (`AO`). The simulator checked 28,272 separate moves and
  640 complete final queries through restart. It also checked 3,989,274 steps
  from blank tape through 1,000 moves after startup.

### Independent verification of the 45 (Alon Yuval with Claude, 2026-12-22)

Rerun by Alon Yuval with Claude (Anthropic) on a separate checkout of PR #1 (tip `048c29f`),
with scripts written independently of the PR's tools:
- `git diff 1e4d935 048c29f -- BBB/Spec.lean`: only the number 74 -> 45 changes.
- Clean `lake build`: success. No `sorry`, `native_decide`, `axiom` or `implemented_by` in `BBB/`.
- `#print axioms` of `BBB.Coq.main`, `main_coq`, `BBBlit_is`, `BB_is_BB`, `BBB.Sub.BBB_gt_iterBB_45`:
  only `propext`, `Classical.choice`, `Quot.sound`.
- Coverage: `BBB_gt_iterBB_45` = the 45-state machine for `45 ≤ N ≤ 400` and `BBB_gt_iterBB_400` above.
- leanchecker: exit 0 on `BBB.Coq`, `BBB.SubTop` and every other `BBB.Sub*` module (24 in total).
- nanoda on `leanexport BBB.Coq -- BBB.Coq.main` (extra axioms a hard error):
  "Checked 13212 declarations with no errors"; printed `MainStatement` has bound 45.
- Own table dump of `BBB.Sub.Mm` and own BFS isomorphism check against `machine/bbb45.txt`:
  45 states, 0 mismatches, beep state `AO` matches. Own simulator: the machine keeps beeping
  (2,230 beeps in the first 2·10^7 steps).
