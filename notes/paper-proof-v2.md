# Paper proof for the small-v2 machine (TM15, 242 states) — draft 2

Written by Claude (Anthropic) under Alon Yuval's direction. Numeric claims are checked by
tools/native/checks.py and the embedding by tools/native/embed.py; nothing here is in Lean yet.
Remaining gaps are marked **TODO**.

## 0. Goal and overall structure
Main statement (BBB/Spec.lean, unchanged definitions): for every N ≥ N0,
BB^[BB N](N) < BBB(N).
- For N ≥ 400 this is the existing theorem `Coq.main`.
- For 242 ≤ N < 400 we use one fixed machine M with 242 states (padded with unused states to N
  states; BBB is monotone under padding, `GTM.pad`/`Bits.lean`). So M only has to beat
  F(N) = BB^[BB N](N) for N ≤ 399; no input (n) has to be injected.
So N0 = 242.

## 1. Guests (cyclic tag variant)
Code m ∈ ℕ; stream A(m) = bits of m (least significant first), then zeros. Tokens: `1` = end of
appendant, `0 c` = symbol c. State (A, D, b, cnt), D a finite bit queue; initially A = A(m),
D = [], b = 1, cnt = 0. Microstep: cnt += 1; read f.
- f = 1: if D = [] then HALT at cnt; else b := pop D, and if the rest of A is all zeros then A := A(m).
- f = 0: read c; if b = 1 then append c to D.
run(m) = halting microstep (or ∞). run_t(m) = run(m) if run(m) ≤ t, else none.

## 2. The functions G, Γ and the flag
Γ(x) = max { run(m) : m < 2^(2^x), run(m) < ∞ } (finite set; 0 if empty).
G(x, t) = max { run(m) : m < 2^(2^x), run(m) ≤ t } (0 if none).
flag(x, t) ⇔ ∃ m < 2^(2^x) with run(m) = t.
**Lemma 2.1.** G(x,t) ≤ t; G is nondecreasing in t and in x; G(x,t) = Γ(x) ⇔ t ≥ Γ(x).
Proof: definitions (the code attaining Γ(x) halts at Γ(x)).

## 3. Lower bounds for Γ
**Lemma 3.1 (quadratic family).** For j ≥ 0 the code m_j = 2^(2j) (stream 0^(2j) 1: j symbols
`0 0`, then an end mark) halts at microstep (j+1)².
Proof: microsteps 1..j append j zeros (b = 1). Microstep j+1 is the end mark: pop b = 0, the
stream is exhausted, wrap. From then on every cycle reads j symbols (b = 0, nothing appended)
and one end mark (one pop): j+1 microsteps per pop. After the first pop D has j-1 zeros, so j-1
more pops and one more end mark (D empty -> HALT): (j+1) + (j-1)(j+1) + (j+1) = (j+1)².
Checked for j < 40.
**Corollary 3.2.** Γ(x) ≥ 4^(x-1) for x ≥ 1 (take j = 2^(x-1) - 1: m_j has 2^x - 1 bits, so
m_j < 2^(2^x)). In particular Γ(x) > x for x ≥ 2.

**Theorem 3.3 (embedding).** For every k-state 2-symbol TM M (total transition table with an
explicit halt target, write+move on the halting transition) there is a code m(M) with exactly
L_M ≤ L(k) := 8960 k² + 3160 k + 180 bits such that the guest m(M) halts iff M halts from the
blank tape, and then run(m(M)) ≥ (halting time of M).
Proof: three layers (notes/proof-plan-v2.md §5). Size: alphabet n = 32k + 9; total production
length ΣP ≤ 70k (per (q,h): config ≤ 10, round-1 symbols 4·2 = 8, round-2 symbols 8 + 9 = 17);
Cook: CTS data 4n bits, appendants of total length n·ΣP, 2n appendants; layer 1: tokens =
(4·4n + 1) + Σ(4|a_i| + 1) + (2n - 1) = 20n + 4n·ΣP ≤ 20(32k+9) + 4(32k+9)·70k = L(k).
The bound is attained (all transitions write 1); checked for k ≤ 12. The halting/runtime claims
per layer: **TODO** write out the three simulation proofs (designs are exact; tests pass).
Convention: Spec's BB counts the step that reads an undefined transition (BB(2) = 6). A Spec
machine with an undefined transition (q, a) corresponds to our model with δ(q, a) = (w, d, halt)
for any (w, d): same configurations before halting, same halting time. (Existing Lean bridge:
`tmOfCode`/`BB_is_BB`; **TODO** reuse it for the embedding's input type.)

**Corollary 3.4.** If L(k) ≤ 2^x then Γ(x) ≥ BB(k). L(y) ≤ 2^y for all y ≥ 23: base
L(23) = 4,812,600 ≤ 8,388,608; step L(y+1) ≤ 2 L(y) ⇔ 8960(2y+1) + 3160 ≤ 8960 y² + 3160 y + 180,
true for y ≥ 3. Hence Γ(y) ≥ BB(y) for y ≥ 23.

## 4. The round program
Round t (t = 1, 2, ...): x := 3; twice: (c := x; repeat c times: x := G(x, t), raising the flag if
flag(x, t)); x := 0; t := t + 1. Beep iff the flag was raised.
**Lemma 4.1.** The register program `V.ROUNDe3` (tools/Nodes.lean) implements this (tested against
references; **TODO** St-level proof as for BProg10).
Ideal chain: x_0 = 3, x_{i+1} = Γ(x_i), with pass lengths c_1 = 3 and c_2 = x_3; s = 3 + x_3
queries in total; F = x_s.
**Lemma 4.2.** The ideal chain is strictly increasing (Cor. 3.2: Γ(y) ≥ 4^(y-1) > y for y ≥ 2).

## 5. Beeps: finitely many, the last one at round F
**Lemma 5.1.** For every t ≥ F the round-t chain equals the ideal chain.
Proof: by induction over the queries: if the current value is x_i, then G(x_i, t) = Γ(x_i) =
x_{i+1} because x_{i+1} ≤ F ≤ t (Lemma 2.1, 4.2); the pass counts are then the ideal ones too.
**Lemma 5.2 (finitely many beeps).** A beep in a round t ≥ F needs a code m < 2^(2^x_i) with
run(m) = t; but run(m) ≤ Γ(x_i) = x_{i+1} ≤ F, so t = F. Hence no beep after round F.
**Lemma 5.3 (beep at round F).** In round F the last query is x_{s-1} and Γ(x_{s-1}) = F, so the
code attaining Γ(x_{s-1}) halts exactly at F: the flag is raised, round F beeps.
So the last beep happens in round F; since round t takes ≥ t machine steps (its first GH call
runs at least one guest with fuel t, i.e. ≥ t microsteps, each ≥ 1 machine step), the
quasihalting time is ≥ F.

## 6. Dominance (N ≤ 399)
**Lemma 6.1 (first pass).** x_1 = Γ(3) ≥ 16, x_2 = Γ(x_1) ≥ 4^15, x_3 = Γ(x_2) ≥ BB(399) because
L(399) = 1,427,701,980 ≤ 2^(4^15). Hence x_3 ≥ BB(N) ≥ N for every N ≤ 399.
**Lemma 6.2 (second pass).** From y_0 = x_3 ≥ N the chain applies Γ c_2 = x_3 ≥ BB(N) times; with
Γ(y) ≥ BB(y) for y ≥ 23 and BB monotone with BB(y) ≥ y: F ≥ BB^[c_2](y_0) ≥ BB^[BB N](N).
**Theorem.** For 242 ≤ N ≤ 399: BBB(N) ≥ BBB(242-state M padded) > F ≥ BB^[BB N](N).
Together with the existing theorem for N ≥ 400: ∀ N ≥ 242, BB^[BB N](N) < BBB(N).

## 7. The machine
IP backend (IPT.compile, IPTM), program mainT = cons (inc t) (cons ROUNDe3 endT), desugar temp
S = 16, layout [1, 15, 12, 3, 8, 9, 5, 10, 6, 0, 16, 20, 17], initial gap 17, looping writer K = 14
(25 states: marker, 2 zeros, 14-cell counter, 8-state loop), beep + back. 25 + 215 + 2 = 242.
**TODO (Lean):** generalised compile_correct for a desugar temp that is a program register equal
to 0 at every add site; writer proof; dynamic-gap proof for the first steps; kernel state count.

## 8. The three embedding layers (proof sketches, to be expanded for Lean)
### 8.1 Layer 1: standard CTS -> guest code (parity trick)
CTS C = (a_0..a_{p-1}), data w. Code appendants (cycle length 2p):
β_0 = enc w, β_{2i+1} = enc a_i, β_{2i+2} = () for i < p-1, where enc doubles every bit as `x 0`.
Invariant (by induction over guest pops): after the guest has popped 2s bits, its data is
enc(w_s) followed by the encoded appendants still pending, where w_s is the CTS data after s
steps, and the next code appendant is β_{(2s+1) mod 2p} = enc a_{s mod p} (odd index). The pop
of a real bit x (odd pop number) decides β_odd = enc a_i (appended iff x = 1, exactly as the CTS);
the pop of the pad 0 (even pop number) decides β_even ∈ {(), enc w} and appends nothing. Index 0
(enc w) has even index, so only pads ever decide it after the start. The guest halts at an end mark
with empty data iff the CTS data is empty: halting iff, and guest pops = 2·(CTS steps).
### 8.2 Layer 2: 2-tag' -> CTS (Cook)
2-tag' over {0..n-1}: a := pop; append P[a]; pop (halting when empty at either pop). Encode a as
e(a) = one-hot of length n; CTS appendants (e(P[0]), ..., e(P[n-1]), () × n), data e(w).
Invariant: at CTS steps 2n·s the CTS data is e(w_s) and the pointer is 0. Reading e(a) (n steps)
appends e(P[a]) exactly at pointer position a (the only 1 bit), then n steps read the next
symbol's block against empty appendants (the deletion). Data empty in the CTS ⇔ 2-tag' empty.
### 8.3 Layer 3: TM -> 2-tag' (own design)
Word for config (q, h, L, R): units of family (q, h): [H H] [a a]^L [M M] [b b]^R.
Reads of a round are all at positions of one parity; units of two equal symbols are read once
whatever the offset. One TM step δ(q, h) = (w, d, q2):
- Round 1 (offset 0). d = R: H -> r1H r1H [r1a r1a if w], a -> r1a×4, M -> r1M, b -> r1b, giving
  [..][r1a]^(4L+2w)[r1M][r1b]^R; d = L: symmetric (H, a single; M, b doubled + w).
- Round 2 (offset 0). The single symbol before the halved block (r1M for d = R, r1H for d = L) is
  read and deletes the block's first symbol, so the block (length N = R or L) is read floor(N/2)
  times; every r1X -> (r2X, r2X'). The round-2 word has length ≡ 1 + N (mod 2), so round 3 starts
  at offset o = 1 - N mod 2 = 1 - h' where h' = N mod 2 is the new head bit.
- Round 3 (offset o). All reads hit r2X (o = 0) or r2X' (o = 1): r2X -> units of (q2, 1),
  r2X' -> units of (q2, 0), with a dummy z before the primed header (the following round starts
  at offset o and skips z, then runs aligned).
Values: d = R: L' = 2L + w, R' = floor(R/2), h' = R mod 2 (the cell to the right becomes the head)
— exactly the TM step on (L, R) with the head bit leaving into L; d = L symmetric.
Halting family (q2 = 0): empty productions; the next round empties the word. Each TM step takes
≥ 1 tag step, so the tag halting time ≥ the TM halting time; non-halting TMs give non-halting
tag systems (each TM step is simulated). Initial word for the blank tape: [H H M M] of (1, 0).
**TODO**: write the offset bookkeeping as a formal invariant (positions mod 2) for Lean.
