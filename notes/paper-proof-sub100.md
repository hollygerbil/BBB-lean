# Paper proof for the sub100 machine (84 states), plan for Lean

Design by Claude under Alon Yuval's direction. Branch `sub100`, local. Written 2026-12-07.
Machine: tools/sub100/m11.py (100 raw states, partial rows), merged: bbb84.txt (84 states).
Reference semantics: tools/sub100/ref6.py (`round_`, `run`).

**Status (2026-12-07): fully proved in Lean** — `BBB.Sub.BBB_gt_iterBB_84` (BBB/SubTop.lean),
standard axioms only. The Lean proof follows sections A-F below; see notes/proof-84.md
for the file map and CHECKS.md for the checks.

Goal: `BB^[BB N] N < BBB 84` for every N ≤ 2^14. With `BBB` monotone (padding) and the
proved `∀ N ≥ 400, BB^[BB N] N < BBB N`, this gives `∀ N ≥ 84, BB^[BB N] N < BBB N`.

## A. Guest: BCT (bitwise cyclic tag)
Program `p : List Bool` (nonempty), data `D : List Bool`, start `D = [1]`.
Commands, read cyclically: `0` = delete the front of D (if D becomes empty: halt);
`1x` = if front(D) = 1, append x. (`1` as the last bit takes the first bit of the next cycle:
irrelevant for us, the programs we need parse cleanly; ref6 reads past the end as the 0 of Z.)
`run p f` (fuel f): the number of appends r if the run halts with r <= f appends; `none` if an
(f+1)-th append is attempted.

- A1 (halting): if p halts with r appends, `run p f = some r` iff `r <= f`, else `none`.
- A2 (non-halting): if p does not halt, `run p f = none` for every f. (Each cycle of p ending
  with a `0` deletes; |D| = 1 + appends - deletes > 0; so appends are unbounded; with fuel f there
  are at most f + 1 cycles before an exhaustion.) Our programs are `w ++ [0]`, last command 0 only
  if the parse ends there; in general use: a run that never halts and never exhausts would delete
  only finitely often, so after some point no deletes and the front stays fixed: if it is 1 every
  `1x` appends (exhausts), if the program has no `1x`... it has deletes. Lean: prove A2 for all p
  via "deletes <= appends + 1" and "every |p|+1 steps contain a delete or an append".

## B. Round semantics R(g) (ref6.round_)
State at a query start: (flag, C, P), fuel. Round g starts with (0, [1,1,1], [], g).
Per code: placement `need` (2 at a query start and after a halt, 0 after a rollback);
fuel < need -> BEEP (round ends). Dec P (LSB left): first 1 at j -> P[:j] := 1s, P[j] := 0,
program `P[j+1:] ++ [0]`; `run` with the remaining fuel: halt with r -> fuel -= r,
committed += [0] ++ 1^(1+r); none -> rollback (need 0). No 1 in P -> query end:
merged = 1^|P| ++ [1,1] ++ committed; C -= 1 (binary, LSB right); no underflow -> P := merged;
first underflow (flag 0) -> flag 1, C := 1^(|C|+1) ++ merged[:-1], P := []; second -> END (quiet).

## C. Threshold theorem
Ideal run I = R(∞) (no beep, every halting program committed, every non-halting one rolled back).
- C1: I is finite: finitely many queries (C counts down twice), finitely many codes per query
  (countdown of P), each halting program finite usage.
- T* := consumption of I = Σ over placements of need + Σ over halts of r.
- C2 (follow lemma): if at some point R(g) and I are in the same state and fuel_R >= remaining
  consumption of I, then R(g) follows I to the end (induction on I's events, using A1 with
  r <= fuel since fuel >= need + r + rest, and A2).  So R(g) is quiet for g >= T*.
- C3: for g = T* - 1, R(g) follows I up to the last placement of I (before the final query end):
  at every earlier point fuel_R = remaining(I) - 1 >= need + r (the last placement still needs
  2 > 0 later). At the last placement fuel_R = 1 < 2: BEEP. So round T* - 1 beeps.
- Consequence: beeps happen in finitely many rounds; round T* - 1 has one.

## D. Size of T*
x_i := |P| after the i-th query end of a pass (x_0 = 0). Consumption of query i is
x_{i+1} - x_i = 2 + Σ_{halting w} (2 + r_w), so T* >= x_i for every i of either pass.
- D1 (enumeration): if |P| = x and the top bit of P (last element) is 1, the countdown of P
  runs program `w ++ [0]` for every w with 1 <= |w| <= x - 1 and last w = 0.
  (The decrement from v'+1 = 2^j (2 val(w) + 1) with j = x - 1 - |w| gives P[j+1:] = w;
  last w = 0 gives v'+1 < 2^(x-1) <= val(P).) After a merge the top bit is 1 (merged ends with
  a dead 1 or with S's 1).
- D2 (growth): w with first bit 0 halts at once with r = 0 (usage 2). There are 2^(x-2) such w
  with last bit 0, 1 <= |w| <= x-1 (x >= 2). So x_{i+1} >= x_i + 2 + 2^(x_i - 1) (x_i >= 2).
  x_1 = 2, x_2 >= 6, x_3 >= 40, x_4 >= 2^39.
- D3 (dominance): for a halting k-state TM M there is w, 1 <= |w| <= Lb k - 1, last w = 0, such
  that `w ++ [0]` halts with r >= M.rt appends. Lb k = 4 nS (16 nS + 1), nS = 1 + 32(k+1)
  (V2TMcode). So Lb k <= x_i implies x_{i+1} >= 2 + BB k.
  Proof: V2 chain TM -> tag -> CTS (tm_tag, trun_map, CTS_of_tag) gives a CTS (apps, w0) that
  empties after K >= M.rt steps; βsOf apps w0 (V2Embed1b) is the G-machine started from [1]
  (Grun_aligned), which halts after >= K + 1 G-steps. The G-machine on βs IS the BCT program
  tokS βs := βs.flatMap (β ↦ β.flatMap (c ↦ [1, c]) ++ [0]) at production boundaries
  (Gstep: append β_i if the popped front bb = 1, pop next). New lemma (Lean, layer 1-BCT):
  BCT tokS βs from [1] halts after exactly as many deletes as G-steps, appends = deletes - 1.
  w := tokS βs without its last 0; |w| = |toks βs| - 1 <= Lb k - 1; last w = 0 because the last
  production of βsOf is `encd a` (ends with c = 0) or empty (then the previous delimiter 0).
- D4 (chain): pass 1 (C = 111): 8 query ends, x_4 >= 2^39 >= Lb 194, so x_5 >= BB 194.
  Rename: |C| >= x_8 >= BB 194, top C bit 1, so pass 2 has >= 2^(BB 194 - 1) query ends.
  Pass 2 restarts from x_0 = 0: z_0 = 194, z_{j+1} = BB z_j. If x_i >= z_j (>= 194) then
  x_{i+1} >= 2^(z_j - 1) >= Lb z_j, so x_{i+2} >= BB z_j = z_{j+1}. Hence x_{5 + 2(j-1)} >= z_j
  and with j = BB 194 (5 + 2 BB 194 <= 2^(BB 194 - 1) queries) T* >= BB^[BB 194] 194.
  (No lower bound on BB is needed, only Lb y <= 2^(y-1) for y >= 194.)

## E. Machine level (the big part)
Abstraction α: tape -> (flag, C, P, fuel) at query starts (harness7.decode). Phase lemmas
(each = exact run of the raw partial machine between two marked points):
writer, placement (ok / fail), normalise, dec (found / underflow), microstep (delete / append
0/1 / skip / front 0 / exhausted), cycle-end wrap, halt (data empty), rollback, query end
(C dec / rename / quiet end), F-walk (from a failure: phases 1-4; from a quiet end: phases 3-4),
round reset. Result:
- E1: round r >= 1 of the machine performs R(r - 1); the beep state (Ff1) is visited iff the round
  fails (and at least once then); a round with fuel g takes >= g steps.
- E2: round 0 (start at Wlf, cell 7) writes LB1, Z, S, fails, F-walk puts W at pair 3.
Raw machine with PARTIAL rows (none = never read). Merged machine = image under the merge map φ:
if every defined raw row maps to the merged row, every raw run is a merged run (generic lemma);
no "reads only s" invariant needs a separate proof.

## F. Final
Last beep time >= steps of rounds 0..T*-2 >= T* - 2 > BB^[BB 194] 194 (T* is far larger, D4).
Beep set finite (rounds >= T* quiet). `le_BBB_of_beep` with card 84: BBB 84 > BB^[BB 194] 194.

## Lean plan (stages)
1. SubGuest.lean: BCT semantics (step-level and `run` with fuel), A1, A2, tokS simulation of the
   G-machine, D3 (`bct_dom`), D1, D2.
2. SubRound.lean: R(g) as a function on an explicit state, ideal run, T*, C2, C3, D4 (`Tstar_ge`).
3. SubMach.lean + phase files: raw partial machine, α, E1, E2.
4. SubMerge.lean: φ, generic partial-run lemma, 84 states, final theorem.
