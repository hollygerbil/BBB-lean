# Encoding cost tool (2026-12-14)

Built by Claude under Alon Yuval's direction, at the user's request ("build the tool" after the redesign
study in notes/redesign-2026-12-14.md). Files: tools/sub100/syn/.

## Pieces
| file | what |
|---|---|
| fsynth.cpp / fsynth.exe | exact minimal-state synthesis of a TM fragment from test cases: depth-first over partial tables (new states in order of first use), iterative deepening on the state count, CEGIS (search on the shortest case per exit label, check all cases, add failing ones). Spec: `entries E`, `exits X`, `moves R/L/LR`, `case entry head tape exit a:b final maxsteps` (final may use `?`). In one-way mode (`moves R` or `L`) every cell is visited once, so each write is forced to the cell's final value and a wrong write fails at once: walks of 8 states take < 1 s. Two-way search is only usable up to ~4 states (5 states: > 10^9 nodes). Build: `g++ -O2 -std=c++17 -static` (without -static the exe loads Git's libstdc++ DLL and crashes). |
| resyn.cpp / resyn.exe | replace a state subset of a machine (rawls format) by a smallest fragment with the same entry/exit interface on all recorded episodes (episodes collected from the drift tests). Same model as sat/synth.py (2026-12-13), DFS engine: practical only for subsets of <= 4-5 states. |
| satsyn.py | SAT version (time-unrolled encoding adapted from sat/synth.py, solver sat/cdcl3.exe, BFS-style symmetry breaking, CEGIS). Two-way fragments: fine up to k = 3-4 on short windows; k >= 4 with 20-40-cell windows gives UNKNOWN in 60 s. |
| encmodel.py | the encoding cost model (below) and a local search over encodings. |

## The model (encmodel.py)
The round of the 74 is written as 22 WALKS over ITEM TYPES (W1 W0 C0 C1 LB R0 R1 U0 U1 Zr Zu S RS DE
D0 D1 F E): PLACE, NORM, DEC, MARK, BACKU, CUR, FW (x3 cases), DEL, APP0, APP1, BACK, WRAP1, WRAP2,
QEND, CDEC, BK, RENAME, KQUIET, FWALK, WRITER, ROLLBACK, REPLACE. Each walk: direction, a language of
item sequences (segments with repeat ranges), per-item conversions (type -> type, e.g. U -> R when
normalising; free in the pair encoding when the codes coincide), the exit label by the stop item, one
context item on each side. An encoding maps every type to a code of one width (END = blank = 0..0).
For an encoding, each walk becomes fsynth cases (all sequences up to the repeat caps x contexts) and
its cost is the one-way minimum; if no one-way walk exists, the last 1-3 items (walk order) may be left
wrong and a fixup pass costing `width` states per item repairs them (this is what the 74 does with
its turn-back states). Cost = sum over walks (FW x3). Not modelled: sharing/merging between walks,
bounce tricks, glue states, head offsets at the interfaces. A relative measure.

Calibration, pair encoding of the 74: model 105 (raw design 91, merged 74). Per walk: PLACE 4, NORM 6,
DEC 2, MARK 2, BACKU 2, CUR 4, FW 4 (x3), DEL 3, APP0 7, APP1 7, BACK 6, WRAP1 2, WRAP2 2, QEND 2,
CDEC 5, BK 3, RENAME 10, KQUIET 3, FWALK 8, WRITER 7, ROLLBACK 5, REPLACE 3 (FW 12, FWALK 8, NORM 6
match the 74's walks).
Lesson while building: the first language versions allowed sequences the machine never produces
(S directly followed by data; Zu directly followed by LB; data at fail time). Each made a walk
impossible (INF). Every invariant the 74 exploits must be in the language, e.g. "the run always
starts with RS", or a different encoding is judged on the wrong problem.

## Search
`python encmodel.py search W iters seed start` (start = random / pairs / lift0 / lift1): local search,
one or two types change code per move, accept if the proxy does not grow (2 % random acceptance).
Logs in syn/work/search_*.log.

## Results (2026-12-14, first runs)
- 1-opt around the pair encoding (all 51 single code changes): only LB = 10 (NORM 6->5, FWALK 8->6,
  KQUIET 3->4) and S = 10 (NORM 6->5, FWALK 8->6, DEC 2->3) help, each -2 in the model; every other
  single change costs >= +6.
- Width 2 from a RANDOM start (3000 its): 103 = the 74's encoding up to symmetries (flag values, C bit
  values and data values swapped) plus S = 10. So the model reproduces the hand design's choice.
- Width 3 (triples, 8 codes, aliasing allowed), four runs (lifted pairs and random starts): best 116
  (vs 103-105 for pairs). Per walk vs pairs: FW 4 -> 3 per case (-3 total), PLACE / QEND / WRAP2 /
  ROLLBACK / APP1 sometimes cheaper, but the converting walks cost more: RENAME 10 -> 14,
  BK 3 -> 4..10, CDEC 5 -> 6..7, WRITER 7 -> 8..9, FWALK 8 -> 9 (a triple conversion writes 3 cells
  and a fix-up pass is 3 states per item). Three more runs from the best triples
  (random acceptance 5-15 %, ~40 min each) found nothing below 116.
- Why LB = 10 helps (minimal NORM table): with LB different from S, the walk over the read P bits to
  LB reuses the states of the first phase (over RS/DE to S), because neither region contains the
  pair 10. With LB = 11 = S the two phases need separate states. Caveat for the real 74: the
  alignment-free walks K1f / Bk1f / RnSf skip LB1 as "11" cells, and the writer gets LB1.v = 1 for
  free from the fuel pair; both would need changes the model does not see. Net in the real machine:
  unknown, possibly 0.
- Algorithm variant "no Z" (tools/sub100/syn/variants.py; program = P[j+1:], a trailing 1 reads x = 0,
  cycle end seen at the item left of S): with the pair encoding CUR is impossible (a trailing unread
  1-bit followed by S = 11 looks like two unread 1-bits; this is why Z exists); with S = 10 the
  variant scores 104 vs 105. No gain (agrees with the hand estimate of 2026-12-13).

## Verdict (2026-12-14)
Within the 74's algorithm the pair encoding is the model's optimum up to symmetry; triples are worse
(116 vs 103-105); the only model gains (LB = 10 or S = 10, -2) touch tricks the model does not see
(alignment-free 1-cell walks over LB1 / the WL bounce that needs S.v = 1), so they are probably 0 in
the real machine. A machine below 74 needs a different ALGORITHM (fewer or shorter walks), not a
different base. The tool can score algorithm variants: write the variant's walks (variants.py) and
compare with the 74's 105.

## Algorithm variants (2026-12-14, tools/sub100/syn/variants.py)
Scored with the model (pairs, pairs + LB = 10, pairs + S = 10), then encoding searches on each variant.
| variant | pairs | LB = 10 | S = 10 | note |
|---|---|---|---|---|
| the 74 | 105 | 103 | 103 | reference |
| no Z | INF (CUR) | INF | 104 | trailing 1 then S = 11 looks like two unread 1-bits |
| unary C | 107 (writer +2) | 102 (BK, KQUIET -1 each) | 105 | -1 vs the 74 with LB = 10: noise |
| RTL reading (no Z, dec point = last command, BACK finds the cursor or LB) | INF (BACK, NORM, FWALK) | INF | INF | LB = 11 = unread 1-bit; needs other codes |
| two-case guest (optimistic: FW x2, one APP) | 94 | 92 | 92 | the x carry costs ~11 in the model (one FW copy 4 + one APP 7); no universal guest without x is known |
Encoding searches on the variants (1500 iterations planned, stopped after 45-60 min when flat):
- RTL, width 2: best 195 (BACK stays impossible). The cycle-end walk must tell LB from an unread
  1-bit; a peek at the next pair does not help either, because C bits (1c) and unread bits (1b)
  share codes. All four pair codes are used by the program bits, so LB cannot get its own code.
  Without BACK the pair RTL walks sum to 96, so even a BACK of ~8 states would only tie the 74.
- RTL, width 3: best 115 (vs 116 for the 74's algorithm in triples, 103-105 in pairs).
- unary C, width 2 from pairs: 102 (= LB = 10 version); from random: 217 after 456 its (not converged).
Verdict: none of the variants beats the 74 in the model by more than the noise (+-2). The only large
item is the x carry of the a0/a1 cases (~11 in the model, ~8 in a real machine), and every way found
to read x after the front check still carries x to the data end (checked today: second visit to the
cursor with a placeholder at the end; reversed queue (no free space next to the committed region);
program following the data (dead end 2026-12-13)).
