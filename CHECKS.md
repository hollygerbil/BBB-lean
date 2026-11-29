# Independent checks

All run with the toolchain `leanprover/lean4:v4.36.0` (the checkers ship with it).
Date: 2026-11-29, commit after `e69665b`.

## 1. Lean build

```
lake build
```
Builds every module and checks every proof in the Lean kernel. Result: success.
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
lake env <toolchain>/bin/leanexport BBB.Coq -- BBB.Coq.main > main.export   # 62 MB, 84 s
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
Result:
```
def BBB.Coq.MainStatement : Prop :=
  forall (N : Nat) (hN : LE.le (OfNat.ofNat 4608) N) (bb : Nat → Nat),
  (forall (k : Nat) (hk : LT.lt (OfNat.ofNat 0) k), BBB.Coq.BB_is _ (bb k)) → (forall (B : Nat),
  BBB.Coq.BBB_is _ B → LT.lt (Nat.iterate bb (bb N) N) B)

theorem BBB.Coq.main : BBB.Coq.MainStatement := _

Checked 10177 declarations with no errors
```

## What these checks do not cover

* Whether the definitions in `BBB/Spec.lean` mean what they should: that has to be read by a
  human (≈ 100 lines). They transliterate the Coq-BBB4 definitions; see `AUDIT.md`.
* Style: the code has many linter warnings (deprecated lemma names, unused simp arguments,
  long lines) and raises `maxHeartbeats` in a few proofs. None of this affects soundness.
