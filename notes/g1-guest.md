# The 1-bit guest G1 (2026-12-14): can the machine drop to ~70?

Study by Claude under Alon Yuval's direction (user: "check whether we can get down to 70").

## The guest and the machine bound
G1 program = bit string, read cyclically; data starts [1]; halts when the data is empty.
- `0`: pop the front bit b; if b = 1 append 0.
- `1`: if the front bit is 1, append 1 (no pop).
Machine: two cursor -> front walks instead of three, no x read; the pop reuses Dv -> append-0 walk,
the peek reuses the append-1 walk. Exact merge of the edited raw 74 (raw23, files
tools/sub100/syn/work/comb): **70** (clique = SAT = 70; reads of edited rows estimated).

## Equivalent views (used below)
- Cyclic-tag view: group the program into segments `1^m 0`. Segment j acts on the front bit c:
  c = 1 -> append `1^{m_j} 0`, pop; c = 0 -> pop. So G1 = cyclic tag whose productions all have
  the form `1^m 0`, one rule per program 0.
- Block view: data = blocks `1^a 0`. Reading a block a at rule h appends the blocks
  m_h, ..., m_{h+a-1} and moves to rule h + a + 1.
- Tree view: BFS order of a tree; a node of degree a has a children whose degrees are m at
  consecutive rules.

## Evidence for (tools/sub100/syn/g1/bf.cpp, all programs of length n, cap 3e6 steps)
Max appends of a halting program, G1 vs BCT (same bit length):
| n | 10 | 12 | 14 | 16 | 17 |
|---|---|---|---|---|---|
| G1 | 4,635 | 39,481 | 37,551 | 495,249 | 1,001 |
| BCT | 7 | 10 | 20 | 55 | 421 |
(BCT n = 18: 2,723; odd n are weak for G1.) The n = 16 champion `1111001100100010` (rules
m = 4,0,2,0,1,0,0,1) shows a random-walk data length (max 1,075) for 990,502 steps, like cyclic
tag champions. So G1 is a dense, rich model. This is not a proof of universality.

## Obstacles (why the standard routes fail)
1. Block counting. Every popped 1 appends exactly one 0 (one block), every popped 0 appends
   nothing. With a fixed-width encoding E(0), E(1) of a cyclic tag system C (width L), reading
   E(0) must append nothing, so E(0) = 0^L (L blocks). Reading E(1) appends exactly #ones(E(1))
   = L - z1 blocks, but E(u) has L·#0(u) + z1·#1(u) blocks. So every production would be 1^r.
   Cook's construction (tag -> CT) is therefore impossible as it stands; so is BCT.
   Allowing junk does not help: junk must vanish (only 0-bits vanish) and every vanishing bit
   shifts the rule pointer; junk on every step means the data never empties.
2. Drift + window sharing. With variable widths (E(0) = "0", E(1) wider), the rule pointer moves
   by 1 per 0-bit and W1 per 1-bit. Tracking C's rule needs W1 ≡ 1 (mod program period); then
   the windows of different rules overlap, which forces the productions to be samples of one
   periodic sequence (rotations / windows of one word), and the weight condition (every
   productive rule appends the same number of blocks) leaves at most 1-2 active rules.
3. Long passes force periodic programs. Copying a long run of data visits rules in an arithmetic
   progression; all of them must output the same thing, so on the residues used in long passes
   the program is periodic. Any universality must then come from a fixed small universal G1
   (control in the data) plus a loader that writes the TM into the data from [1], using only
   rules never visited by the universal phase. Neither part is known; both are research.
4. Rest of the cheap family. Any 2-command guest of the same machine cost is a cyclic tag with
   productions (x^m y for c = 1, x'^m y' for c = 0). Only G1 is non-trivial: the mirror (0^m 1)
   conserves the number of 1s (= 1 from [1]), the others never create 1s, never shrink, or need
   m = 0 wherever an encoded 0 can be read.

## Verdict
70 would need a proof that G1 (cyclic tag with productions 1^m 0) simulates Turing machines, with
a computable program-length bound (the chain has huge slack: Lb' 194 <= x_5 >= 2^(2^39) is
enough). No construction is known to me, and the obstacles above rule out the standard ones.
Estimate if a construction were found: the Lean side is a new guest layer (CT -> G1 or TM -> G1,
like V2Embed/SubGuest) plus a new 70-state machine proof (microstep phases change): several days.
Open research question; parked. Literature: nothing on this restricted form (bbchallenge wiki
"Cyclic Tag" covers unrestricted CT only).

## Construction search, round 2 (2026-12-14, user: "keep searching for a universality construction")
Notation: blocks b_0, b_1, ... in queue order (every block is written once and read once, in order),
S_n = b_0 + ... + b_{n-1}, c = number of initial blocks.

### Two exact identities
- (I1) Block counting: #zeros(output) = #ones(input). For data that is reproduced pass after pass
  (a tape being rotated), zeros = ones, so the ones density is exactly 1/2 on average.
- (I2) Clock: block n is read at rule n + S_n (mod q), and the t-th block ever written is
  b_{c+t} = m[(t + R(t)) mod q], R(t) = #{n >= 1 : S_n <= t}. So G1 is a self-generating sequence
  in the style of Kolakoski / Golomb sequences: the program m is sampled at t + R(t), where R
  inverts the prefix sums of the sequence itself.

### Routes tried and why each fails
1. Cook-style fixed width (tag -> CT -> G1): impossible by I1 (section "Obstacles" 1).
2. 2-tag with one block per symbol: the rule parity knows the queue parity (rule = read + written,
   length = written - read), so the writer can choose a null form (block 0) for symbols that will
   be deleted. But the window read for a productive symbol depends only on the rule, so all
   productions are prefixes of one sequence; and the rule at read time takes every value.
3. One-hot with delays (sigma_j = 0^{jD} v 0^{...}): windows of different symbols are disjoint only
   if D >= v, but v must cover the encoded production, which contains the delays: v > D.
4. Widths that are multiples of the program period (uniform clock): every productive symbol then
   writes a multiple of q blocks; with two clock halves (period 2q) the writer even knows the
   parity of the queue length. But all productive forms become windows of one program, and for
   the deletable forms (0^q) to exist the windows overlap so that every productive symbol has the
   same number of ones (fixed production length: queue length is data-independent).
5. Reader identity carrying the rule (k variants of each encoded bit): the writer then knows its
   output index mod k (clock = z (read + written)), but for a fixed reader the clock still slides
   by z per bit written elsewhere; the accessed positions h + O_r collide unless |O_r| <= z, i.e.
   productions of at most one bit. Mod a larger period the slide covers all multiples of z.
6. Tape rotation with the clock phase as finite control (TM sweep, deviations d in a small set,
   balanced +1/-1 cells): within a pass the ranges tile; across configurations a program
   position serves every (deviation, content) pair whose offsets agree mod the cell stride. By I1
   each cell's ones fill about half its stride, so at most 2 (deviation, content) pairs fit:
   not enough for a head, a state and two symbols.
7. Preamble (loader) living in rules that the main phase never reads: by I1 and I2 the main phase
   reads ones at about half of all clock values, sliding over all residues, unless ones stay in one
   residue class; that forces every block to have value <= 1, so the data never grows.

### Verdict of round 2
Every standard simulation route is blocked by I1 + I2: the reader's view of the program slides
with the amount written, and the ones density 1/2 leaves no room to separate cases. A proof of
universality would need a non-standard mechanism (Kolakoski-type self-generation); a proof of
non-universality looks equally hard. Not continued. The 74 stays the current machine.

### Round 3: a footprint lemma and the one route left open
- Self-generating form: the data bit string D satisfies D = 1 · s(D), where s replaces the 1-bit at
  index i by the block 1^{m[i mod q]} 0 and erases 0-bits. G1 halts iff D is finite.
- Footprint lemma. A word of length kq (phase-neutral) with c ones reads at least c/k = q·c/(c+b)
  distinct program positions (b = its blocks), because each residue mod q occurs k times in [0, kq).
  A count-preserving run (c = b) therefore reads at least q/2 positions at every phase. Over a cycle of
  L generations with ratios x_i = c_i/b_i, product 1, the footprints add up to at least
  q·sum x_i/(1+x_i) >= q (f(ab) <= f(a)+f(b) for f(x) = x/(1+x)). So the long runs that carry a counter
  use, in total, at least the whole program. All control has to reuse the program values that those runs
  dictate.
- Simplest program shape that respects this: q = 2Q, value 1 on all even positions (a run of `10` units
  read at an even phase copies itself, and the phase keeps the run length mod Q), with a free table on
  the odd positions. A single 0-block flips the parity.
- Open route (generalised Collatz / FRACTRAN, Conway): one counter N as a run; the phase at the end of
  the run gives N mod P; the marker after the run passes that residue as a phase into the next
  generations. In the abstraction that only counts blocks, this gives N = PM + r -> a_r M + b_r over
  three generations. The concrete encoding is NOT found. Multiplying or dividing the count needs the run
  read in a transforming mode. By the lemma, that run then covers half the program, which must also hold
  the residue table. No contradiction is known, and no construction either.

## Round 4 (2026-12-14 evening): champion trace and encodings tested by computer
Tools in tools/sub100/syn/g1: blk.py (block-level simulator), gens.py (generations), encsearch.py,
encsweep.py, encsearch2.py (search for uniform encodings).
1. Champion trace. The 16-bit champion (m = 4,0,2,0,1,0,0,1) has generations of length 4..41 whose
   content looks random (gens.py). There are no counters or Collatz steps that could serve as a gadget.
2. Uniform encodings, theory. Encode CT-0 -> [0]^z (forced: an encoding of 0 must have no ones) and
   CT-1 -> a word Y with o ones and beta blocks, |Y| = z (mod zp), rule j <-> phase zj. Exact simulation
   with neutral junk (multiples of zp zero blocks) needs o(1 + n1) = z(n0 + n1) (mod zp) for every
   production P_j.
   - One empty production forces o = 0 (mod zp), hence |P_j| = 0 (mod p) for all j. Then the queue length
     mod p is t-determined, every production bit is read at a fixed rule, and the CT collapses to a
     morphism (1-tag) system: decidable.
   - Without empty productions the target must lie in C_w: n0 = w + (w-1) n1 (mod p) for all productions.
3. Uniform encodings, search. For the C_w systems (1,110,011), (11,10), (11,1), (1,10), no encoding
   exists with |Y| <= 26..30 and z <= 6..8, even with junk groups inserted at any bit boundary. The
   cause is coupling: rules j and j+1 read the program at offsets z apart, so ones of Y at e and e+z give
   W_{j+1}[k] = W_j[k']. Y must be dense (o >= 2 beta for a production with two 1s), so most ones have
   partners and productions are forced to be shifts of each other.
4. Rotational CT (rule j appends a window of one periodic word, |P| = 0 mod p): every appended bit i is
   read at rule L0 + i (independent of when it was written), so each 1 has a fixed number of children:
   a branching process that never halts unless it is trivial.
5. Two-valued programs (values 0 and V): blocks A = [V], B = [0], A at phase t outputs the window
   chi_N[t, t+V). A 2-tag simulation (symbols of length = Q mod 2Q, skip phase Q reads only zeros) is not
   excluded by counting when V >= 5 and the informative density x lies in [1/(V-1), 1/(sqrt V + 1)],
   but every concrete layout tried shrinks (sparse N: output bits < input bits per pair; N in one half:
   the forbidden half costs a full half lap per lap).
6. Tape rotation with tape length = 0 (mod q) makes every cell's phase stationary. Cell words that copy at
   several phases must then be rotations of one cyclic word; rotations keep the length, so no state can
   flow from cell to cell.
Verdict: still no construction. Every concrete encoding family fails for the same reason: the program
is sampled through the same mask at shifted phases, and block counting forces dense masks.
