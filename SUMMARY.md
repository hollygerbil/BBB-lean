# BBB(N) beats "BB iterated BB(N) times", for all N ≥ 45

A short, non-technical overview of this repository. For the file map and history see
[README.md](README.md); for how to re-check the proof see [CHECKS.md](CHECKS.md).

- The 45-state machine is available as [machine/bbb45.pdf](machine/bbb45.pdf) (annotated transition table),
  [machine/bbb45.txt](machine/bbb45.txt) (bbchallenge text format, beep state `AO`)
- Paper (400 version): [paper/BBB400.pdf](paper/BBB400.pdf)
- Video explainer (400 version): https://youtu.be/o45EZpjTKSs

## Who did what

The core idea of the construction is mine (Alon Yuval). Claude (Anthropic) wrote the Lean
development through 74 states under my direction. The reductions from 74 to 45 and the corresponding
proofs were developed with Codex (OpenAI). Lean checks the result.

## The statement

Define

**F(N) = BB(BB(BB(⋯BB(N)⋯)))**, where BB is applied **BB(N) times**.

In the usual notation this is BB<sup>BB(N)</sup>(N), with the superscript meaning
composition, not a power. For example, the number of nested BB's in F(5) is
BB(5) = 47,176,870.

**Theorem (Lean):** for every N ≥ 45, **F(N) < BBB(N)**.

[`BBB.Coq.main`](BBB/Coq.lean) proves `MainStatement` in [`BBB/Spec.lean`](BBB/Spec.lean).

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
1.4·10¹¹ → 4,312 → 539 → 400 → 84 → 74 → 71 → 70 → 69 → 68 → 67 → 65 → 64 → 63 → 62 → 61 → 60 → 58 → 57 → 56 → 55 → 54 → 53 → 52 → 50 → 49 → 48 → 47 → 46 → 45.

### From 400 to 84

Since N ≥ 400 was already proved, the remaining range needs just one fixed machine whose last
beep comes after F(N) for the small N. At this stage the proof used an 84-state machine for
84 ≤ N ≤ 2^14 and the 400-state proof for larger N. The design of the 84-state machine was
Claude's idea:

- It is a Turing machine written directly, without the compiler and interpreter of the
  earlier machines.
- Instead of simulating all k-state Turing machines, it runs tiny "guest" programs: bitwise
  cyclic tag (delete the front bit, or append a bit if the front bit is 1). Guests can still
  simulate Turing machines, so the longest guest runs dominate BB.
- Each round has a fixed amount of tape space instead of a number of steps. A guest that
  halts within the space is kept, one that runs out is undone.
- The machine beeps when a round runs out of space. From some round on the space is enough
  for everything, so the beeps stop, and the last one comes after more than F(N) steps for
  every N ≤ 2^14.
- A 100-state version was reduced to **84 states** by merging states with compatible rows.

### From 84 to 74

The step from 84 to 74 came from automated search over small changes to the machine, each
tested by simulation before any proof, and each new machine was then proved in Lean by
regenerating the same proof for the new table.

### From 74 to 71

The machine can reuse a separator already on the tape when it starts the second pass.
It can also take a blank pair of cells as its first flag. The new writer starts the counter
at 6 and increases the space budget by two pairs each round. The proof shows that being
either one or two pairs short of the ideal budget forces a beep. That covers both possible
parities. See the [design and simulation notes](notes/proof-71.md).

### From 71 to 68

Two states were saved by sharing routines. The same part of the machine now restores
space after a failed computation, prepares the next round and helps write its initial
counter. This makes the increase in space depend on how the round ended. Lean proves
that the machine still visits a budget close enough to force a late beep.

The other saving came from changing the language of the programs being simulated.
A program can specify what to append using the number of delete commands still ahead
of it. Each instruction now takes one bit. The [new design note](notes/proof-68.md)
explains why this language is powerful enough.

### From 68 to 67

The [67-state machine](notes/proof-67.md) uses one pair of tape cells per unit
of its query counter. Decrementing the counter now moves a boundary one pair
to the left. The extra pair becomes part of the next program counter. This saves
a state and lets the programs grow faster. The proof shows why the five pairs
written at the start suffice.

### From 67 to 64

The queue leaves a trace of every deletion on the tape. Using that trace
to select which bit to append saves two states. Sharing the routine that
starts a decrement with the one that handles an empty counter saves another.
The [design note](notes/proof-64.md) describes the new encoding and verification.

### From 64 to 63

The [63-state machine](notes/proof-63.md) erases the program counter
when it reaches zero. On the second pass it can then write the new counter
by filling consecutive zeros until it reaches the existing delimiter.
That delimiter now separates the counter from the new program.

### From 63 to 62

A guest can finish only by deleting its last bit. The [62-state machine](notes/proof-62.md)
assigns zero to deletion. That leaves a zero in a predictable place whenever
the machine runs out of room to start a guest. After a beep, the machine
uses that zero to find its way back through the same states that handle
appends and undo failed guest runs.

### From 62 to 61

The [61-state machine](notes/proof-61.md) writes its initial counter by
running parts of the guest and cleanup routines. This saves a state and
uses one less pair of the round's fuel. A round can now add as many as
five pairs to the next budget. The proof shows that the five budgets
immediately below the ideal space cost all force a beep.

### From 61 to 60

The [60-state machine](notes/proof-60.md) uses the same return walk
after a guest runs out of room, after a beep and at the end of a quiet
round. Its writer starts with four counter pairs and the number two.
The two programs tested in the first countdown both halt immediately.
Their records give the next program nine bits, enough to save a step
in the growth argument.

### From 60 to 58

The [58-state machine](notes/proof-58.md) computes the bit to append by
scanning the queue from the front to the free space. On the way it flips
every bit after the front. The compiler always asks for an even number
of appends in a group, so the old tail is restored and the new bits
all agree. This removes two states that tracked earlier deletions.

### From 58 to 57

The [57-state machine](notes/proof-57.md) sets the flag of the queue's
initial one while reserving its space. On a short tape the same action
creates an extra pair of ones that the cleanup routine can already handle.

### From 57 to 56

The [56-state machine](notes/proof-56.md) reads each new program from
its most significant bit. It also erases the boundaries between completed
runs. Only their total length matters for the next round of enumeration.
These changes let more tape scans use the same states.

### From 56 to 55

The [55-state machine](notes/proof-55.md) can start a guest with just
one free pair. It also extends the tape on every rollback, so one round
can increase the budget by a large amount. The proof bounds that increase
by counting which programs can possibly run out of space. This keeps
the machine from skipping over all the late beeps.

### From 55 to 54

The [54-state machine](notes/proof-54.md) inverts every second
queue bit on the tape. This lets it append a one each time, with no
need to track whether the queue has even or odd length. When the
front is deleted, flipping the remaining bits restores the encoding.

### From 54 to 53

The [53-state machine](notes/proof-53.md) starts a delete as soon as
it reads a zero. Only a one needs a check for the end of the program.
This lets the machine drop a separate command selection state.

### From 53 to 52

The [52-state machine](notes/proof-52.md) shares one more step
between two tape scans. This lets it start up with fewer states.
The writer leaves a temporary zero in the counter. When the first
countdown finishes, that zero makes the machine turn eight pairs
into a new counter.

### From 52 to 50

The [50-state machine](notes/proof-50.md) lets the queue and the program
use the same part of the tape at different times. A completed guest leaves
its record as extra high zeros of the program counter. Those digits add
space without changing the number. This lets the next guest use the
record immediately.

### From 50 to 49

The [49-state writer](notes/proof-49.md) leaves two extra pairs
at the left end of the tape. This lets it borrow more of the code
that normally starts the second pass. Its first round begins at
step 144 with a budget of three.

### From 49 to 48

The [48-state machine](notes/proof-48.md) keeps going after it beeps.
The next queue starts with a zero. Every subsequent guest in the round
therefore deletes that bit without appending anything, and beeps again.
This removes one cleanup state. The proof relates the time of the last
beep in the round to the amount of tape left for the next round.

### From 48 to 47

The [47-state machine](notes/proof-47.md) no longer needs a permanent
delete command. If a program contains only ones, the machine detects this
at the left edge and performs a delete. The new writer leaves a few old
markers behind at each restart. Three particular programs never halt,
even as the program field grows. Their timeouts guarantee enough space
to increase the starting budget from one round to the next.

### From 47 to 46

The [46-state machine](notes/proof-46.md) stores the countdown in ordinary
binary and complements it while decrementing. A timed-out computation can
now recover either high bit. At the end of a round the machine writes the
next phase marker one cell to the left and reuses the old tape. This
increases its budget by at least two and simplifies the growth proof.

### From 46 to 45

The [45-state machine](notes/proof-45.md) uses the last spent pair as
the new separator. Its return sweep also detects unary underflow. The
first pass needs no marker and writes one for the second pass. After an
exact fit the seed is live again, so later guests can time out. The
proof uses the last decrement of the last countdown to guarantee a beep
late enough to bound the next budget.

## Credit

The problem and the tools come from:

- Scott Aaronson, who defined the Beeping Busy Beaver (*The Busy Beaver Frontier*, 2020);
- the bbchallenge community and wiki, for the conventions (step counting, beep state, last-beep
  score) and the standard text format of the machine file;
- Mathlib, on which the whole Lean proof is built.

The optimization relies heavily on existing community work:

- the NQL / ZF-machine architecture (Stefan O'Rear's NQL, Andrew J. Wade's small ZF
  machines), which is the basis of the compiler backend;
- Gregory Morse's verified beeping compiler, which served as a reference point;
- carrino's Coq-BBB4 definitions, which the statement uses.

The step from 400 to 84 builds on:

- Matthew Cook's simulation of tag systems by cyclic tag systems, and Minsky's
  simulation of Turing machines by tag systems: the guests reach BB through this chain
  (our own variant of the TM → tag step, formalised in Lean);
- the work of Turlough Neary and Damien Woods on efficient small universal systems, and the
  explicit TM → cyclic tag sketch in Cotler et al. (arXiv:2510.08342), which Claude used
  when designing these layers;
- state merging of unused transitions as done by Gregory Morse (SAT-based merging) and by
  Shunia (arXiv:2609.30306, reachability-restricted merging), the model for merging states
  with compatible rows;
- bitwise cyclic tag, the guest language of the 84-, 74- and 71-state machines.

Everything from 400 to 45 is also checked by Lean, with the same trusted definitions.

## Definitions and checking

The statement uses only `BB_is` / `BBB_is`, transliterated from carrino's Coq-BBB4
(`BBB4_Statement.v` / `BBB4_Spec.v`) and generalized to n states. The trusted part is about
100 lines: [BBB/Spec.lean](BBB/Spec.lean). There is no `sorry` and no `native_decide`, and
only the standard axioms (propext, Classical.choice, Quot.sound) are used. It was
independently rechecked with `leanchecker` and with `nanoda`; the commands are in
[CHECKS.md](CHECKS.md).

Lean v4.36.0, Mathlib `fc4f59e`.

I'd be glad if anyone who is able and willing would verify the proof themselves.
