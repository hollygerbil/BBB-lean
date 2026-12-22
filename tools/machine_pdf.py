"""Render tools/sub100/bbbN.txt (+ .names) as an HTML page for printing to PDF (local tool).

Written by Claude (Anthropic) under Alon Yuval's direction.
Usage: python tools/machine_pdf.py N OUT.html      (N = 84, 74, 71, 68 or 67)
"""
import html, re, sys

MACHINES = {
    84: ('AN', 100, 'm11'),
    74: ('AI', 91, 'm23'),
    71: ('AC', 77, 'm26'),
    68: ('AC', 70, 'm29'),
    67: ('AC', 69, 'm30'),
}
N = int(sys.argv[1])
BEEP, RAWN, RAWF = MACHINES[N]
TXT, NAMES = f'tools/sub100/bbb{N}.txt', f'tools/sub100/bbb{N}.names'

rows_txt = open(TXT).read().strip().split('_')
T = [re.findall(r'[01][LR][A-Z]+|---', r) for r in rows_txt]
names = {}
for l in open(NAMES):
    if l.strip():
        a, b = l.split(None, 1)
        names[a] = b.strip()
n = len(T)
assert n == N and all(len(t) == 2 for t in T)


def letters(i):
    s, i = '', i + 1
    while i:
        i, r = divmod(i - 1, 26)
        s = chr(65 + r) + s
    return s


GROUPS = [
    ('writer', 'Writer', ('Wv', 'Wc', 'Wl', 'Wz', 'Ws', 'Xs')),
    ('place', 'Placement / normalise / decrement', ('Pl', 'N1', 'N2', 'N3', 'D1', 'Df', 'Dv2')),
    ('micro', 'Guest microstep (cyclic tag)', ('Cur', 'Mv', 'Xf', 'Xv', 'F1', 'F2', 'Dv', 'Dn', 'Pa', 'Ga', 'Gx', 'Ea', 'Ef')),
    ('back', 'Back to cursor / wrap', ('B1', 'B2', 'B3', 'B4', 'Zv', 'Zf', 'Sk', 'WL', 'WM')),
    ('rb', 'Rollback', ('Rb',)),
    ('qend', 'Query end (merge / rename / quiet end)', ('Q1', 'Cv', 'Cf', 'Y', 'Z1', 'Bk', 'Rn', 'K1', 'K2', 'Kq')),
    ('fwalk', 'F-walk (beep walk)', ('Fv', 'Ff')),
]


def group(raw):
    first = raw.split('|')[0]
    for key, label, pre in GROUPS:
        if any(first == p or first.startswith(p) for p in pre):
            return key, label
    return 'other', 'Other'


def cell(t):
    c = ' tobeep' if t[2:] == BEEP else ''
    return f"<td class='tr{c}'>{t}</td>"


rows, counts = [], {}
for i in range(n):
    nm = letters(i)
    raw = names[nm]
    key, label = group(raw)
    if n == 68 and raw in ('RbF1', 'RbF0', 'RbV', 'Xf', 'Ff4'):
        label += ' / writer'
    if n == 67 and raw in ('Ff4', 'Q1v', 'RnWf', 'D1', 'Kq', 'Cur'):
        label += ' / writer'
    if nm == BEEP:
        key, label = 'beep', 'BEEP STATE (F-walk phase 1, f cell)'
    counts[key] = counts.get(key, 0) + 1
    rawd = raw.replace('|', ' | ')
    merged = ' (merged)' if '|' in raw else ''
    rows.append(f"<tr class='{key}'><td class='num'>{i}</td><td class='nm'>{nm}</td>"
                f"<td class='raw'>{html.escape(rawd)}</td>{cell(T[i][0])}{cell(T[i][1])}"
                f"<td class='note'>{html.escape(label + merged)}</td></tr>")

std = rows_txt
std_wrapped = '_<wbr>'.join(std)
guest = "Binary cyclic tag uses 0 to delete and 1x to append x if the front bit is 1."
if n in (67, 68):
    credit = f"Alon Yuval’s construction, originally formalized with Claude and reduced to {n} states with Codex."
    if n == 67:
        rounds = "Start with five unary pairs for C and P = 1. Budgets start at 2 and grow by 4 or 5 pairs."
    else:
        rounds = "Rollback also helps write C = 110. Budgets start at 1 and grow by 3 to 5 pairs."
    rename = "the first committed separator becomes the boundary for the second pass."
    guest = ("A 1 deletes. A 0 appends if the front bit is 1. The appended bit is 1 exactly "
             "when the unread program suffix has an even number of ones.")
    late = "a round starting one to five pairs short beeps"
    score = "exceeds"
elif n == 71:
    credit = "Alon Yuval’s construction, originally formalized with Claude and reduced to 71 states with Codex."
    rounds = "The writer uses a blank pair on the left for W and sets C = 110. The free fuel budgets are 0, 2, 4, …"
    rename = "the first committed separator becomes the boundary for the second pass."
    late = "the largest even budget below T* beeps"
    score = "is at least"
else:
    credit = "Machine design and Lean proof by Claude (Anthropic) under Alon Yuval's direction."
    rounds = "Round g starts with g free fuel pairs; the writer lays out W, C = 111, LB1, Z, S."
    rename = "a rename starts a second pass."
    late = "round T*−1 beeps"
    score = "exceeds"
page = f"""<!doctype html><html><head><meta charset='utf-8'><title>BBB {n}-state machine</title>
<style>
@page {{ size: A4; margin: 14mm 12mm; }}
body {{ font-family: 'Segoe UI', Arial, sans-serif; font-size: 9.5pt; color: #1b1b1f; }}
h1 {{ font-size: 18pt; margin: 0 0 4px; }}
h2 {{ font-size: 12pt; margin: 16px 0 6px; }}
.sub {{ color: #555; margin-bottom: 10px; }}
table {{ border-collapse: collapse; width: 100%; }}
th, td {{ border-bottom: 1px solid #ddd; padding: {1 if n <= 71 else 2}px 6px; text-align: left; }}
th {{ background: #24324a; color: #fff; font-weight: 600; }}
thead {{ display: table-header-group; }}
tr {{ page-break-inside: avoid; }}
td.num {{ color: #777; text-align: right; width: 24px; }}
td.nm {{ font-weight: 700; font-family: Consolas, monospace; width: 30px; }}
td.raw {{ font-family: Consolas, monospace; font-size: 8.5pt; }}
td.tr {{ font-family: Consolas, monospace; width: 50px; }}
td.note {{ color: #444; font-size: 8.5pt; }}
tr.writer td.nm {{ color: #1d7a3a; }} tr.place td.nm {{ color: #1f5fa8; }}
tr.micro td.nm {{ color: #6a3fa0; }} tr.back td.nm {{ color: #7a5a1d; }}
tr.rb td.nm {{ color: #a83232; }} tr.qend td.nm {{ color: #b35c00; }} tr.fwalk td.nm {{ color: #0f7c7c; }}
td.tobeep {{ background: #ffd54a; font-weight: 700; }}
tr.beep {{ background: #fff3c4; }}
.legend span {{ display: inline-block; margin-right: 12px; font-weight: 600; }}
.std {{ font-family: Consolas, monospace; font-size: 7.5pt; overflow-wrap: anywhere; line-height: 1.35;
        background: #f4f5f7; padding: 8px; border-radius: 4px; }}
ul {{ margin: 4px 0; padding-left: 18px; }}
code {{ font-size: 9pt; }}
</style></head><body>
<h1>The {n}-state beeping Turing machine</h1>
<div class='sub'>Machine of the theorem <b>BBB(N) &gt; BB<sup>BB(N)</sup>(N) for all N ≥ {n}</b>
(<code>BBB.Sub.BBB_gt_iterBB_{n}</code>, BBB/SubTop.lean; trusted statement <code>BBB.Coq.main</code>).
{credit}</div>
<ul>
<li>{n} states, 2 symbols, no halting transitions (the machine never halts). Start state <b>A</b>, blank tape.</li>
<li>Beep state: <b>{BEEP}</b> (index {[letters(i) for i in range(n)].index(BEEP)}). Each visit counts as a beep.
After startup, visits occur only in rounds that run out of space. The last beep comes after more than BB<sup>BB(2<sup>14</sup>)</sup>(2<sup>14</sup>) steps.</li>
<li>Transition <code>1RB</code> = write 1, move right, go to state B. States are named A … Z, AA, AB, … (bijective base 26).</li>
<li>Obtained from a {RAWN}-state raw machine (<code>tools/sub100/{RAWF}.py</code>) by merging states with compatible rows.
The table lists the raw states for each row.</li>
<li>Verified: this table is isomorphic to the machine <code>Mm</code> on which the Lean proof runs
(<code>tools/sub100/isocheck.py</code>, all {2 * n} transitions, beep state ↦ {BEEP}).
Lean, leanchecker and nanoda checked the proof with only propext, Classical.choice and Quot.sound.</li>
</ul>
<h2>How it works</h2>
<ul>
<li><b>Tape in pairs</b> (f, v): f marks the region or read/unread, v carries the data. Layout:
W (flag) | C (counter bits) | LB1 | P (program counter, read/unread marks) | Z | S | committed cells | current guest run | fuel pairs 01 … | blank.</li>
<li><b>Rounds.</b> {rounds}</li>
<li><b>Guest:</b> {guest} The program is read cyclically and halts when the data is empty. Programs are enumerated by counting P down.</li>
<li><b>Space budget:</b> Each append uses one pair. A halting run commits its space. An overflow triggers rollback.
Committed runs enlarge P. C counts the queries. At underflow {rename}</li>
<li><b>Beep:</b> a placement that finds fewer than 2 free pairs walks back to W through the beep state.
With T* the space used by the ideal computation, rounds g ≥ T* are quiet and {late}, so the beep set is finite
and its last element {score} T* > BB<sup>BB(N)</sup>(N) for every N ≤ 2<sup>14</sup>.</li>
</ul>
<h2>Transition table</h2>
<div class='legend'><span style='color:#1d7a3a'>■ writer</span><span style='color:#1f5fa8'>■ placement / normalise / decrement</span>
<span style='color:#6a3fa0'>■ guest microstep</span><span style='color:#7a5a1d'>■ back to cursor / wrap</span>
<span style='color:#a83232'>■ rollback</span><span style='color:#b35c00'>■ query end</span><span style='color:#0f7c7c'>■ F-walk</span>
<span style='background:#fff3c4'>■ beep state</span><span style='background:#ffd54a'>■ transition into the beep state</span></div>
<table><thead><tr><th>#</th><th>State</th><th>raw states</th><th>read 0</th><th>read 1</th><th>Phase</th></tr></thead>
<tbody>
{''.join(rows)}
</tbody></table>
<h2>Standard text format (bbchallenge)</h2>
<div class='std'>{std_wrapped}</div>
</body></html>"""
open(sys.argv[2], 'w', encoding='utf-8').write(page)
print('rows', len(rows), counts)
