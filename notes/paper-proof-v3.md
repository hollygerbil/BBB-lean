# Paper proof sketch for the ≈198 design (NR4-3), branch small-v2

Written by Claude (Anthropic) under Alon Yuval's direction, 2026-12-02. Nothing here is proved
in Lean yet. Prototype: `tools/Nodes.lean`, namespace `NR4` (program), `refRun3` (guest reference).
Measurements and history: `notes/plan-small-v2.md` (sections from "Measurement of the 242 round").

## 1. The program (registers: x 0, t 1, Mc 5, A 6, D 8, P 9, b 10, s 15, h 16, c 20)
```
main  = cons ROUND (cont 1)                    -- no INIT; the round loop never exits
ROUND = inc x; inc x; inc x; PASS; PASS; clr x; inc t  -- x0 = 3; round j has t = j (round 0: t = 0)
PASS  = ifz c (rep x (inc c; inc s); rep c GH) SK
GH    = POW; rep Mc RUN                         -- POW: Mc := 2^(2^s), s := 0 (x arrives in s or x)
POW   = inc Mc; mv s x; rep s (dbl Mc h); mv s Mc; inc Mc; rep s (dbl Mc h)
RUN   = inc b; inc P; WRAP; rep t (inc s; AP); mv t s; clr A; clr D; clr P
WRAP  = ifz A (addh A Mc) SK                    -- A := code if A = 0 (Mc restored by addh)
H     = ifz h (half A h b; mv A h) SK           -- b := low bit of A, A := A / 2 (b = 0 before)
AP    = ifzD b SKIPM APPM
SKIPM = H; ifzD b (H; clr b) STs
APPM  = H; ifzD b (H; (ifz b (inc b) (addh D P)); dbl P h) STs
STs   = ifz h START SK
START = half P h b; mv P h; ifz P HALT (half D h b; mv D h; WRAP)
HALT  = ifz t BEEP SK; addh x s                 -- BEEP = the beep leaf (IPTM state BEEP)
```
`dbl`, `half`, `mv` as in SLMacro2; `addh y z` = copy through h. Every `rep` body leaves its counter
unchanged except `rep Mc RUN` (restores Mc: WRAP's addh) and `rep t (…)` (HALT's `ifz t` restores t):
both are in the `OkG` class (IPTG.lean).

## 2. Guest semantics (one microstep = one iteration of `rep t`)
State: stream A (bits of the code m, low first), queue D with P = 2^|D| (P = 0 after a halt),
mode b ∈ {0, 1} (1 = append), event-time counter s (microsteps so far).
- Read f (low bit of A). If f = 1 (END): START: pop: if the queue is empty -> EVENT (halt);
  else b := front bit, D := rest, wrap A := m if A = 0.
- If f = 0: read c; if b = 1 append c (D += c·P; P := 2P).
- After the first halt P = 0 forever: appends are no-ops, every further END is another EVENT; no wrap
  any more, so a code has finitely many events (A is finite). Reference: `refRun3` (events list).
- At an EVENT at microstep i: x += i; if i = t (the fuel counter is 0) BEEP.
Equivalence to the guest of the 242 proof (V2Guest): the first event of code m is its halting time
ht m (same parse; the mode bit is the old b; the initial state D = [], P = 1, b = 1, A = m equals the
old "dummy START"). Tested: GH vs refRun3, x ≤ 3, t ≤ 11, 0 mismatches.

## 3. One query, one round
GH(x, t) = (Σ over codes m < 2^2^x of Σ over events e ≤ t of e, number of events at exactly t).
Round j (t = j): x := 3; two passes (c := x; repeat c: x := GH(x, t)); beeps = events at t during
the round. Round 0 (t = 0) has no microsteps: quiet.

## 4. Limits and growth
- ev(m) = finite set of event times of code m (fixed, independent of t). For t ≥ max ev(m) the
  contribution of m is final. Γ(x) := Σ_{m < 2^2^x} Σ ev(m) (finite), and GH(x, t) = Γ(x) once
  t ≥ T(x) := max over m < 2^2^x of max ev(m).
- Γ(x) ≥ Γmax(x) := max_m ht(m) (first event), so V2Family's `Γ_ge` (4^(y-1)) and V2TMcode's
  `BB_le_Γ` carry over. Γ monotone in x (more codes, nonnegative terms).
- x0 = 3 (x0 = 2 was WRONG: a code < 2^2^x has at most 2^x bits, so Γ(x) ≥ BB(399) needs x ≥ 34;
  the first pass must give X1 = Γ^[3](3) ≥ BB(399), as in V2Dom). Old (wrong) line: x0 = 2: Γ(2) ≥ 7; X1 := Γ(Γ(2)) ≥ Γ(6) ≥ BB(399) because
  Lb(399) ≈ 1.05e10 ≤ 2^(2^6) (V2Dom's argument with 6 instead of 4^15).

## 5. Late rounds and the last beep
Let the ideal chain be X1 = Γ(Γ(2)), F = Γ^[X1](X1), and H := max of all event times of all codes
of all query sizes of the ideal chain (finite). For t ≥ H every query of round t equals its ideal
value (induction along the chain: the first query has size 2; if the sizes so far are ideal, all
their codes' events are ≤ H ≤ t, so the next value is ideal). Hence:
- Rounds t > H: no beep (no event at time t > H among the queried codes).
- Round H: the code attaining H is queried and has an event at exactly H: beep.
So the beeps are finite and the last one is in round H ≥ F_max := Γmax^[X1'](...) ≥ BB^[BB N](N)
for N ≤ 399 (as in V2Dom, using Γ ≥ Γmax and monotonicity; H ≥ any single event time of the last
query ≥ Γmax(last size)).
Careful point (proof): before round H the chain may differ from the ideal one; only finiteness
and the round-H beep are needed, both shown above.

## 6. Machine
- IP backend as in the 242 proof (IPT/IPTC/IPTG/IPTM), Z = 3, 10 registers, layout
  [10, 6, 8, 1, 9, 16, 20, 15, 0, 5], gap demand 14 (scan over the whole run).
- New top level: no exit; the beep leaf goes through IPTM state BEEP (designated beep state),
  `BEEP → BRK 0`. Needs a sim lemma for the beep leaf (IPT.step already emits `true`).
- Writer: V2Write's loop with K = 11 (marker, 0, 0, 1^11, 8 loop states): 22 states.
- Half-state merging (saves 5): the 0-rows of SELc, C1, C3, CONT 1 (states that only ever read 1)
  host 4 straight writer states; the 1-row of SELm (only reads 0) hosts the writer's D false 5
  (only reads 1). Implement by redefining δ on those unused rows; the IPTM reach lemmas evaluate δ
  only on the used rows.
- Count: body 181 (DAG 123 + 20 chain + 38 framework incl. BEEP, W0..W3) + writer 22 - 5 = 198.

## 7. As proved (2026-12-03): N0 = 199
The proved version differs from the sketch above in: x0 = 3; APPM = `H; ifzD b (H; ifzD b SK (addh D P);
inc b; dbl P) STs`; RUN init `inc b; inc P; mv A h; WRAP` (so `rep Mc RUN` restores Mc for every
state); beep leaf = body exit `true` + one top beep state (IPTB.topB); 5 half-state merges via
`Prog.trap` + `never_halts` + simulation (V3Merge). Lean: V3Prog … V3Merge, IPTB; Coq.main / Spec
MainStatement now ∀ N ≥ 199. Checks: leanchecker BBB.Coq OK, nanoda 13,322 declarations OK.
