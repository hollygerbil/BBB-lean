# BBB dominates every BB-oracle-computable function — a direct proof

## 0. Conventions

- A *machine* is a Turing machine (2 symbols, single tape, blank start). For a
  machine M, `rt(M) ∈ ℕ ∪ {∞}` is its number of steps until halting.
- `BB(k) = max { rt(M) : M has k states, rt(M) < ∞ }`. For each k the set of
  k-state machines is finite and contains a halting one, so BB(k) is defined.
- A *beeping machine* has a designated beep state; it *beeps at step t* if it is
  in the beep state at step t. It is *quasihalting* if it beeps finitely often
  (and at least once). Its *last beep* is `lb(B)`.
  `BBB(N) = max { lb(B) : B has N states, B quasihalting }`.
- A *super machine* S is an oracle machine (query tape convention of CLAUDE.md):
  a step either acts ordinarily, or is a *query step* on k, after which the
  query tape holds `O(k)`. For any function `g : ℕ → ℕ` we write `S^g` for S run
  with oracle answers given by g. Note `S^g` is an ordinary deterministic process
  for any g; `S^BB` is the intended one.
- S *computes f with a BB oracle* if, on input n, `S^BB` halts and leaves f(n) in
  unary on the work tape.

**Theorem.** If f is computable with a BB oracle, there is a constant c such that
`BBB(n + c) ≥ f(n)` for all n.

## 1. Approximations to BB

For `k, t ∈ ℕ` let

    H_k(t) = { rt(M) : M has k states, rt(M) ≤ t }
    g_t(k) = max H_k(t)            (undefined if H_k(t) = ∅)

i.e. g_t(k) is the largest runtime observed after running every k-state machine
for t steps.

**Lemma 1 (monotone, stabilises).** For each k:
(a) if g_t(k) is defined then g_{t+1}(k) is defined and g_t(k) ≤ g_{t+1}(k);
(b) g_t(k) = BB(k) for all t ≥ BB(k);
(c) g_t(k) ≤ BB(k) whenever defined.

*Proof.* H_k(t) ⊆ H_k(t+1) ⊆ {runtimes of halting k-state machines}, whose max is
BB(k); and BB(k) ∈ H_k(t) iff t ≥ BB(k). ∎

## 2. Branches and pruning (the user's tree, collapsed)

A *branch* is a finite list of answers σ = (a_1, …, a_j). Running S on input n,
answering its i-th query with a_i, determines the queried indices k_1, …, k_j
(each k_i depends only on a_1..a_{i-1}).

In the tree construction, branch σ is *active at round t* iff each a_i is the
runtime of some k_i-state machine that has halted by round t, and it has not been
pruned, i.e. no k_i-state machine with a larger runtime has halted by round t.
That is exactly:

**Lemma 2 (collapse).** σ is active at round t ⟺ a_i = g_t(k_i) for all i ≤ j.

Consequently, among branches of each length, *at most one answer sequence is
active at a time* (several machines with equal runtime give identical branches —
this is why no tie-break is needed), and it is the run of `S^{g_t}`. Also, by
Lemma 1(a), once a branch is pruned it is never active again.

So the whole live part of the tree at round t is the single computation `S^{g_t}`
(restricted to queries for which g_t is defined).

## 3. The beeping machine B_n

Define `P(t)` = "`S^{g_t}` on input n halts within t steps, and g_t(k) is
defined for every k it queries"; when P(t) holds let `σ_t` be the list of answers
it used. B_n does, for t = 1, 2, 3, …:

1. advance every k-state machine (for every k queried so far) to t steps,
   updating g_t;
2. run `S^{g_t}` on n for up to t steps;
3. **beep** iff P(t) holds and (t = 1 or ¬P(t−1) or σ_t ≠ σ_{t−1}).

Step 3 says: beep exactly when *a new active branch* completes the simulation of
S — matching "B beeps only when a simulated S on an active branch halts".
(Each round takes ≥ 1 step of B.)

B_n = (n states writing n in unary) + (a fixed machine U doing the loop above).
Let c = |U|. So B_n has n + c states.

## 4. Correctness

Let `T = rt(S^BB on n)` and let k_1, …, k_j be the queries of that true run, with
true answers σ* = (BB(k_1), …, BB(k_j)). Put `T* = max(T, BB(k_1), …, BB(k_j))`.

**Lemma 3 (eventually exact).** For all t ≥ T*: P(t) holds and σ_t = σ*.

*Proof.* By Lemma 1(b), g_t(k_i) = BB(k_i) for all i. By induction on i the run of
`S^{g_t}` coincides with the run of `S^BB` up to and including the i-th query
(the same index k_i is queried and receives the same answer). Hence `S^{g_t}`
coincides with `S^BB` entirely, halts after T ≤ t steps, using answers σ*. ∎

**Lemma 4 (finitely many beeps).** B_n beeps at no round t > T*.

*Proof.* For t > T* both t and t−1 are ≥ T*, so P(t), P(t−1), σ_t = σ_{t−1} = σ*,
and the beep condition fails. ∎

**Lemma 5 (a late beep exists).** Let t_0 = min { t : ∀ t' ≥ t, P(t') ∧ σ_{t'} = σ* }
(exists by Lemma 3; t_0 ≤ T*). Then B_n beeps at round t_0, and t_0 ≥ T.

*Proof.* If t_0 = 1 it beeps. Otherwise by minimality ¬(P(t_0−1) ∧ σ_{t_0−1} = σ*),
so the beep condition holds at t_0. For t_0 ≥ T: P(t_0) with σ_{t_0} = σ* means
`S^{g_{t_0}}` answered every query with the true value, so its run is the true
run (same induction as Lemma 3), which takes T steps; P demands T ≤ t_0. ∎

**Lemma 6.** T ≥ f(n). (S^BB writes f(n) ones, at most one per step.)

**Proof of the Theorem.** By Lemmas 4–5, B_n is quasihalting, its last beep happens
at round t_0 or later, hence at step ≥ t_0 ≥ T ≥ f(n) of B_n. B_n has n + c
states, so `BBB(n + c) ≥ lb(B_n) ≥ f(n)`. ∎

## 5. Remarks

- **Only finiteness of pruning matters.** The argument never needs to know *when*
  branches are pruned — only that g_t stabilises on the finitely many k actually
  queried by the true run. Wrong branches deeper in the tree (queries with wrong
  k) are harmless: they are inactive from the moment their ancestor is pruned.
- **The true branch's siblings are already dead when it activates** (BB(k)
  champion halts last): this is Lemma 1(b)+(c) — at t = BB(k), g_t(k) jumps to
  BB(k) and no larger value can ever appear.
- **Corollaries.** Taking S to compute BB(BB(m)) on a short encoding of m gives
  `BBB(N) > BB(BB(N))` for N ≥ N_0, where N_0 depends on c and on how compactly
  n can be written (≈ c + O(log n) states). Explicit N_0 needs an explicit U,
  i.e. counting the states of the loop in §3 compiled to a real TM.
- **What remains to be formalised.** §1–§4 are elementary and suited to Lean
  (abstract model: S^g as a step function, g_t, P, beep predicate). The only
  non-abstract claim is "the loop of §3 is a c-state machine" — a compilation
  fact, to be axiomatised at first.
