# Independent checks

All run with the toolchain `leanprover/lean4:v4.36.0` (the checkers ship with it).
Date: 2026-12-08, at N₀ = 84 (`BBB.Sub.BBB_gt_iterBB_84`, BBB/SubTop.lean). Previous: 2026-11-30 at N₀ = 400 (BProg10). (Earlier runs: 2026-11-29 at N₀ = 4608, 2026-11-30 at N₀ = 539, 468, 432, 425 and 405.)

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
