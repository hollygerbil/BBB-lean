# BBB(N) beats "BB iterated BB(N) times", for all N ≥ 400

A short, non-technical overview of this repository. For the file map and history see
[README.md](README.md); for how to re-check the proof see [CHECKS.md](CHECKS.md).

- Paper: [paper/BBB400.pdf](paper/BBB400.pdf)
- Video explainer: https://youtu.be/FVnedGr7n7U

## Who did what

The core idea of the construction is mine (Alon Yuval). All of the Lean code and proofs
were written by Claude (Anthropic), working under my direction. Every result is checked by
Lean, so nothing relies on trusting the model.

## The statement

Define

**F(N) = BB(BB(BB(⋯BB(N)⋯)))**, where BB is applied **BB(N) times**.

In the usual notation this is BB<sup>BB(N)</sup>(N), with the superscript meaning
composition, not a power. For example, the number of nested BB's in F(5) is
BB(5) = 47,176,870.

**Theorem (Lean):** for every N ≥ 400, **F(N) < BBB(N)**.

## How it works

The idea is a beeping Turing machine that simulates a "super Turing machine", meaning a
TM with an oracle for BB. The beeper's quasihalting point is reached only after the super
machine's simulated computation finishes.

- Whenever the super machine asks for BB(k), the beeper runs all k-state machines in
  parallel. As its answer it uses the longest runtime seen so far.
- Each time a longer-running machine halts, the answer improves. The beeper then restarts
  the simulation with the better answer and beeps when that simulation halts.
- Only finitely many machines exist, so the answers eventually reach the true BB values
  and stop changing. That makes the number of beeps finite, and the last beep comes after
  the true run of the super machine.
- As a result, BBB dominates every function computable with a BB oracle. F is one such
  function: the super machine just queries BB repeatedly.

## The explicit constant

After the general proof, I directed Claude to optimize the construction. The work included
a specialized beeper, a verified compiler down to a single-tape, 2-symbol TM, and a
400-state machine whose state count is checked by the kernel. The Lean proof stayed valid
at every step. The bound went down over successive optimizations:
1.4·10¹¹ → 4,312 → 539 → 400.

To be honest: I understand the optimization part much less well than the core
construction. I steered it at a high level, but many of the details are Claude's. I'm
confident it's correct only because Lean checks it, not because I've followed every step
myself.

## Credit

The optimization relies heavily on existing community work:

- the NQL / ZF-machine architecture (Stefan O'Rear's NQL, Andrew J. Wade's small ZF
  machines), which is the basis of the compiler backend;
- Gregory Morse's verified beeping compiler, which served as a reference point;
- carrino's Coq-BBB4 definitions, which the statement uses.

## Definitions and checking

The statement uses only `BB_is` / `BBB_is`, transliterated from carrino's Coq-BBB4
(`BBB4_Statement.v` / `BBB4_Spec.v`) and generalized to n states. The trusted part is about
100 lines: [BBB/Spec.lean](BBB/Spec.lean). There is no `sorry` and no `native_decide`, and
only the standard axioms (propext, Classical.choice, Quot.sound) are used. It was
independently rechecked with `leanchecker` and with `nanoda`; the commands are in
[CHECKS.md](CHECKS.md).

Lean v4.36.0, Mathlib `fc4f59e`.

I'd be glad if anyone who is able and willing would verify the proof themselves.
