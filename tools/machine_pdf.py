"""Render tools/sub100/bbbN.txt (+ .names) as an HTML page for printing to PDF (local tool).

Written by Claude (Anthropic) under Alon Yuval's direction.
48-, 49-, 50-, 52-, 53-, 54-, 55-, 56-, 57-, 58-, 60-, 61-, 62-, 63- and 64-state guides and tables by Codex (OpenAI).
Usage: python tools/machine_pdf.py N OUT.html      (N = 84, 74, 71, 68, 67, 64, 63, 62, 61, 60, 58, 57, 56, 55, 54, 53, 52, 50, 49 or 48)
"""
import html, re, sys

MACHINES = {
    84: ('AN', 100, 'm11'),
    74: ('AI', 91, 'm23'),
    71: ('AC', 77, 'm26'),
    68: ('AC', 70, 'm29'),
    67: ('AC', 69, 'm30'),
    64: ('AB', 66, 'm32'),
    63: ('AA', 65, 'm33'),
    62: ('Z', 64, 'm34'),
    61: ('Y', 63, 'm35'),
    60: ('W', 62, 'm36'),
    58: ('W', 60, 'm37'),
    57: ('V', 59, 'm38'),
    56: ('V', 58, 'm39'),
    55: ('V', 57, 'm40'),
    54: ('U', 56, 'm41'),
    53: ('U', 55, 'm42'),
    52: ('U', 54, 'm43'),
    50: ('AU', 50, 'm44'),
    49: ('AU', 49, 'm45'),
    45: ('AO', 45, 'm_45'),
    46: ('AP', 46, 'm_46'),
    47: ('AR', 47, 'm47'),
    48: ('AU', 48, 'm46'),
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


# Indexed by symbolic names, so a relabelling cannot silently
# attach a description to the wrong state.
NOTES64 = {
    'Ga1v': 'Start here. Check for fuel before appending 0.',
    'Wc2f': 'Return to the flag or enter cleanup.',
    'Kq': 'Switch from cleanup to rollback at the boundary.',
    'PlRv': 'Reserve a pair. A missing pair sends the head to AB.',
    'PlDf': 'Advance to the second pair of the reservation.',
    'PlDv': 'Check the second pair or inspect the queue front.',
    'PlDw': 'Mark the seed pair or begin the append-0 scan.',
    'N1v': 'Cross committed records to the left.',
    'N1f': 'Find the separator before the committed records.',
    'N2v': 'Preserve program values during normalization.',
    'N2f': 'Clear unread flags until a read pair appears.',
    'N3v': 'Move left over the read program values.',
    'N3f': 'Clear the boundary flag to start the decrement.',
    'Df': 'Check the next pair for the end of the counter.',
    'Dv2': 'Turn low zeros into ones and clear the first one.',
    'Q1v': 'Restore the boundary or walk left after underflow.',
    'Q1f': 'Find the boundary and expose the unary counter.',
    'Cv': 'Test the counter or enter the delete scan.',
    'Cf0': 'Choose the merge path or quiet cleanup.',
    'Bk1f': 'Cross read pairs or continue a delete.',
    'Bk2v': 'Skip the unread program on a delete.',
    'Bk2f': 'Find the end of the new program after a merge.',
    'RnWv': 'Find the first record separator on the second pass.',
    'RnWf': 'Mark each pair of the new unary counter.',
    'K2v': 'Set a value cell to 1 during cleanup.',
    'K2f': 'Sweep right to the final delimiter.',
    'Fv1': 'Turn spent pairs back into fuel on failure.',
    'Ff1': 'Beep. Walk left after a failed reservation.',
    'Fv2': 'Restore a fuel value on the return path.',
    'Ff2': 'Clear marks and switch cleanup phases.',
    'Ff4': 'Start the round writer or return to placement.',
    'Cur': 'Mark the next guest command as read.',
    'Mv': 'Dispatch 0 to conditional append and 1 to delete.',
    'F1d': 'Advance one pair during the delete scan.',
    'F2dv': 'Cross a committed or spent value on a delete.',
    'F1a0': 'Skip the unread program on an append.',
    'F2a0v': 'Return the output bit to 1.',
    'F2a1v': 'Reset on 0 and toggle the output to 0 on 1.',
    'F2d': 'Unmark the first live pair to delete it.',
    'Dv|Ef|Xs': 'Share the exits for delete, append and query end.',
    'Dn': 'Start placement or return to the program.',
    'F2a0': 'Seek the queue front with output bit 0.',
    'Ga0': 'Scan live data before appending 0.',
    'Ga0v': 'Preserve queue values on the append-0 path.',
    'F2a1': 'Seek the queue front with output bit 1.',
    'Pa1': 'Append 1 only if the front bit is 1.',
    'Ga1': 'Scan live data before appending 1.',
    'Gx': 'Preserve queue values on the append-1 path.',
    'Ea1': 'Check for fuel before appending 1.',
    'B2v': 'Return left over the live queue.',
    'B1v': 'Search left for the program delimiter.',
    'B1f': 'Recognize the two consecutive delimiter ones.',
    'B3v': 'Pass over values of commands already read.',
    'B3f': 'Detect the end of a command cycle.',
    'B4v': 'Return left over unread values.',
    'B4f': 'Find the boundary between read and unread pairs.',
    'Sk': 'Skip the last read value to reach the cursor.',
    'WL': 'Find the program start or skip an unread value.',
    'WLv': 'Test a counter bit during the wrap scan.',
    'WM': 'Mark the whole guest program unread.',
    'WMv': 'Preserve values while restoring unread flags.',
    'RbV': 'Restore fuel while rolling back a guest.',
    'RbF1': 'Clear the flag after reading a 1.',
    'RbF0': 'Stop at the first 00 or restore the pair.',
}


def render_guide():
    """Put the explanation and complete transition table on separate pages."""
    notes = NOTES64.copy()
    counter = 'four' if n in (52, 53, 54, 55, 56, 57, 58, 60) else 'five'
    delete, append = (0, 1) if n in (52, 53, 54, 55, 56, 57, 58, 60, 61, 62) else (1, 0)
    if n in (52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63):
        del notes['RnWv']
        notes.update({
            'Ff4': 'Start here. Write the layout or return to placement.',
            'RnWf': 'Route the writer to Kq or Cur.',
            'Ga1v': 'Check for fuel before appending 0.',
            'PlRv': f'Reserve a pair. A missing pair sends the head to {BEEP}.',
            'N3v': 'Skip zeros and find the next marked pair.',
            'Q1v': 'Clear the old program on underflow.',
            'Q1f': 'Clear the old left boundary of the program.',
            'Cv': 'Fill the new unary counter up to the old delimiter.',
            'Cf0': 'Start a merge or quiet cleanup.',
            'RbF0': 'Stop at the first 00 or return to the writer.',
        })
        start, shared, program = 'Ff4', 'AL', 'three (11)'
        if n in (52, 53, 54, 55, 56, 57, 58, 60, 61, 62):
            del notes['Fv1']
            notes.update({
                'Wc2f': 'Continue the writer or return to cleanup.',
                'RnWf': 'Route the writer to Kq or B4f.',
                'Ff1': 'Beep. Cross the ones left of a failed reservation.',
                'Fv2': 'Fill a zero or return to the reservation check.',
                'Ff2': 'Find the delimiter or enter the append scan.',
                'Mv': 'Dispatch 0 to delete and 1 to conditional append.',
                'Ga0': 'Scan live data or start cleanup after failure.',
                'RbV': 'Recover fuel on rollback or after failure.',
                'RbF0': 'Stop at the first 00 or restore the pair.',
            })
            shared, program = 'AK', 'zero (empty)'
        rename = ('On the first underflow of C, the machine fills the cleared region with ones '
                  'up to S. This forms the new C. All records become the new P.')
        budget = ('The first round starts with one fuel pair. A quiet round adds three pairs '
                  'to the next budget. A beeping round adds three or four.')
        shortfall = 'four'
        if n in (52, 53, 54, 55, 56, 57, 58, 60):
            del notes['Wc2f'], notes['RbF1']
            notes.update({
                'Kq': 'Start here. Restore a fuel pair on rollback.',
                'PlRv': 'Reserve a pair or start the failure sweep.',
                'PlDf': 'Check the next pair or start the return sweep.',
                'K2v': 'Set the value bit to one on a quiet round.',
                'K2f': 'Enter rollback at the final delimiter.',
                'Ff1': 'Beep. Sweep left over a run of ones.',
                'Fv2': 'Set a bit to one and continue the failure sweep.',
                'Ff2': 'Find the program boundary after a failed reservation.',
                'Ff4': 'Write the initial layout or return to placement.',
                'RnWf': 'Route the writer to Pa1 or Cur.',
                'Dv|Ef|Xs': 'Share the delete and append exits.',
                'Ea1': 'Check for fuel on an append or help write C.',
                'RbF0': 'Stop at a 00 pair or continue restoring fuel.',
            })
            start, shared, program = 'Kq', 'AI', 'two (bits 01, low bit first)'
        if n in (52, 53, 54, 55, 56, 57, 58):
            del notes['F2a0'], notes['F2a1v']
            shared = 'AH'
            notes.update({
                'F2a0v': 'Pass a record or spent value without changing it.',
                'F2a1': 'Seek the first live pair.',
                'Pa1': 'Test the front. On 1, start with output bit 0.',
                'Ga0': 'Check for the end of the tail with output bit 0.',
                'Ga0v': 'Flip the current bit and set the output to 1.',
                'Ga1': 'Check for the end of the tail with output bit 1.',
                'Gx': 'Flip the current bit and set the output to 0.',
            })
        if n in (52, 53, 54, 55, 56, 57):
            del notes['PlDw']
            shared = 'AG'
            notes.update({
                'PlDf': 'Set the seed flag or enter the append scan.',
                'PlDv': 'Check the seed value and turn back.',
                'N1v': 'Cross the new flag and committed records.',
            })
        if n in (52, 53, 54, 55, 56):
            del notes['Cur'], notes['F2dv']
            counter, program, shared = 'five', 'three (11)', 'AE'
            budget = budget.replace('one fuel pair', 'two fuel pairs')
            notes.update({
                'PlBack': 'Return over the new seed and separator.',
                'N1v': 'Set each older record value to one.',
                'RnWf': 'Route the writer to Cf0 or Bk2v.',
                'B3v': 'Step left to the preceding command flag.',
                'B3f': 'Dispatch a command or start clearing flags.',
                'B4v': 'Return left over marked values.',
                'B4f': 'Find and mark the first unmarked flag.',
                'WM': 'Find S after a decrement.',
                'WMv': 'Preserve values during a wrap.',
                'Sk': 'Clear flags through S and turn back.',
                'WL': 'Enter the cursor at S or cross a record.',
                'WLv': 'Skip a spent value or seek the delimiter.',
                'F1a0': 'Scan marked flags on an append.',
                'Bk2v': 'Cross a committed value or detect a separator.',
                'Dv|Ef|Xs': 'Share the delete, append and query exits.',
            })
        if n in (52, 53, 54, 55):
            del notes['PlDv']
            start, program = 'Ga0v', 'fifteen (1111)'
            notes.update({
                'Kq': 'Clear a flag or revisit the value on rollback.',
                'Ga0v': 'Start here. Flip a tail bit and set output to 1.',
                'PlDf': 'Set the seed flag or enter the append scan.',
                'PlBack': 'Cross the separator or continue the writer.',
                'RnWf': 'Write the first pairs of the counter.',
                'Ff4': 'Start the writer or retain one pair on rollback.',
                'Bk2f': 'Find the end of the program and repair S.',
                'RbF0': 'Restore fuel or write a marker at the first 00.',
                'Ea1': 'Check for fuel or return after a skipped append.',
            })
        if n in (52, 53, 54):
            del notes['Ga1v']
            start, counter, program, shared = 'Kq', 'seven', '65,535', 'AD'
            notes.update({
                'Kq': 'Start here. Clear a flag or revisit a value.',
                'Pa1': 'Test the front bit before appending.',
                'Ga0': 'Pass a live flag or write the new final flag.',
                'Ga0v': 'Flip a value during the append sweep.',
                'Dn': 'Finish a deletion or start flipping values.',
                'Ga1': 'Seek the end after a deletion.',
                'Gx': 'Flip the next value after a deletion.',
                'K2v': 'Set a value on the quiet sweep.',
                'K2f': 'Continue the sweep or enter rollback.',
                'N3v': 'Return from S or scan the unmarked bits.',
            })
        if n in (52, 53):
            del notes['Mv']
            shared = 'AC'
            notes.update({
                'B3v': 'Dispatch a zero or check for the left boundary.',
                'B3f': 'Dispatch a one or begin the wrap scan.',
                'F1d': 'Enter either command walk or skip a record.',
            })
        if n == 52:
            del notes['RnWf']
            counter, program = 'a temporary zero', '30'
            rename = ('The initial zero in C triggers an extra sweep, giving eight counter pairs. '
                      + rename)
            notes.update({
                'PlBack': 'Cross the new seed or the left delimiter.',
                'Q1v': 'Run the writer or scan left after underflow.',
                'N3f': 'Turn around at the left delimiter.',
                'K2v': 'Flip the value on the quiet sweep.',
                'K2f': 'Set a flag or enter rollback.',
            })
        if n == 61:
            del notes['RnWf']
            notes.update({
                'Cur': 'Start here. On 1, mark a guest command as read.',
                'Ff4': 'Write the initial layout or return to placement.',
                'Wc2f': 'Continue the writer or step left to Kq.',
                'PlDw': 'Mark the seed pair or branch to the append-0 path.',
                'Ff2': 'Find the delimiter or start the append-0 scan.',
                'Dv|Ef|Xs': 'Share the delete and append exits.',
                'Ea1': 'Check for fuel on an append or help write C.',
                'RbF1': 'Clear a flag directly or via Wc2f and Kq.',
            })
            start, shared = 'Cur', 'AJ'
            budget = ('The first round starts with two fuel pairs. A quiet round adds four pairs '
                      'to the next budget. A beeping round adds four or five.')
            shortfall = 'five'
    else:
        start, shared, program = 'Ga1v', 'AN', 'one'
        rename = ('On the first underflow of C, the program region becomes the new C. '
                  'The first record separator supplies the boundary for the new P.')
        budget = ('The first round starts with four fuel pairs. A quiet round adds four pairs '
                  'to the next budget. A beeping round adds four or five.')
        shortfall = 'five'
    assert set(names.values()) == set(notes)
    assert sum(len(raw.split('|')) for raw in names.values()) == RAWN
    assert names['A'] == start and names[BEEP] == 'Ff1' and names[shared] == 'Dv|Ef|Xs'
    assert all(t[2:] in names for row in T for t in row)
    rows = []
    for i, (zero, one) in enumerate(T):
        state = letters(i)
        raw = names[state]
        classes = 'beep' if state == BEEP else ''
        rows.append(
            f"<tr class='{classes}'><td>{i}</td><td>{state}</td>"
            f"<td>{html.escape(raw.replace('|', ' | '))}</td>{cell(zero)}{cell(one)}"
            f"<td>{html.escape(notes[raw])}</td></tr>"
        )
    # Break only between complete rows. The underscores are part of the format.
    wrapped = '_\n'.join('_'.join(rows_txt[i:i+10]) for i in range(0, n, 10))
    parity = """ The output bit starts at one and toggles on every deletion.</p>
<p><b>Parity on the tape.</b> Each deletion leaves a spent <code>01</code> pair. On the way to the queue,
the last <code>00</code> resets the output to one. Each spent pair then toggles it once, even across cycles.</p>"""
    if n in (52, 53, 54, 55, 56, 57, 58):
        parity = """ It flips the rest of the queue and appends 1 if the old tail length was odd, 0 otherwise.</p>
<p><b>Two appends.</b> The second flip restores the old tail. The two new bits are equal, both 1
if the original tail length was even. Compiled guests issue appends in even groups.</p>"""
    if n in (52, 53, 54):
        parity = """ It flips the tail and appends the old tail length modulo two.</p>
<p><b>On tape.</b> Every second queue bit is inverted. Appending therefore always writes a physical one.
Deleting flips the remaining bits because their positions change by one.</p>"""
    order = ('Each decrement selects the bits above the first one, followed by Z.'
             if n > 56 else 'Read the entire decremented word from the high end, followed by Z.')
    proof = f"""<p>A placement that cannot reserve two pairs triggers a beep. {budget}
Let T count pairs used by an ideal round with unlimited fuel that rolls back nonhalting guests.
Budgets of T or more are quiet. Shortfalls of one to {'five' if n == 61 else 'four'} pairs force a beep.</p>
<p>A long enough P selects a guest that makes at least twice BB(N) appends. The first pass
thus builds enough counter pairs for the second pass to iterate BB.
For N ≤ 16,384, T exceeds the target. Some round starts at most {shortfall} pairs short and
beeps late enough to prove the bound. For larger N, Lean uses <code>BBB_gt_iterBB_400</code>.</p>
"""
    if n in (52, 53, 54, 55):
        proof = """<p>With no fuel a placement beeps. With one pair the seed is a live zero.
The first delete then empties the queue. The first round has three free pairs. Each rollback
retains one pair, grows the tape by one pair and restores the free budget.</p>
<p>Let T be the ideal fuel cost and w the final program width. Every budget at least T is quiet.
Shortfalls from 2 to 2<sup>w</sup> force a beep. Only the upper half of a countdown can overflow,
so each budget increase is at most 2w + 2<sup>w−1</sup>. This ensures a beep later than w.
For N ≤ 16,384, w reaches the target. Larger N use <code>BBB_gt_iterBB_400</code>.</p>
"""
    if n == 52:
        proof = proof.replace('three free pairs', 'two free pairs').replace(
            '2w + 2<sup>w−1</sup>.', '2w + 2<sup>w−1</sup> + 4.')
    intro = f"""<p>Cells come in pairs. The first bit marks a region or a command’s read status.
The second carries a value. A free pair is <code>01</code>.</p>
<div class="tape"><span>W</span><span>C</span><span>LB1</span><span>P</span><span>Z</span><span>S</span>
<span class="wide">records</span><span class="wide active">queue</span><span class="active">fuel</span></div>
<p><b>Initialization.</b> The writer sets the pass flag W to zero, the unary counter C to {counter}
and the binary counter P to {program}. LB1 and S delimit the program region. Z supplies
a final zero command.</p>
<p><b>Programs.</b> P counts down with its low bit first. {order} These commands repeat cyclically on a queue
that starts with a single one.</p>
<p><b>Queue operations.</b> A <code>{delete}</code> deletes the front bit. An empty queue ends the run.
A <code>{append}</code> appends only if the front bit is one.{parity}
<p><b>Space.</b> Each append costs one pair. A halted guest leaves a record. An overflow rolls back its run.
When P runs out, one unit of C lets the machine fold the records into a larger P.
{rename}</p>
"""
    note = f"The generator <code>tools/sub100/{RAWF}.py</code> merges three of its {RAWN} symbolic states into {shared}."
    return document(intro, proof, note, rows, wrapped)


def render_shared():
    """The guest's record already lies on the program track."""
    roles = {
        'BQ': 'Recover pairs to the left, or start on blank tape',
        'D': 'Place a new seed or signal failure',
        'E': 'Inspect the seed value and finish placement',
        'H': 'Read the counter pair or the phase marker',
        'HD': 'Select a pass or continue restoration',
        'HG': 'Test the flag beside the permanent zero',
        'J': 'Restore a program value',
        'K': 'Restore a program flag',
        'L': 'Read a flag on the way back to the delimiter',
        'M': 'Read a value and detect the permanent zero',
        'Z1': 'Restore the left edge or enter the second pass',
        'Z2': 'Rebuild the delimiter or write the initial prefix',
        'Z3': 'Start the count or continue conversion',
        'O': 'Read the next program flag in a carry',
        'P': 'Increment a complemented digit',
        'BO': 'Seek the right end of the program',
        'BN': 'Cross a program value on the way right',
        'T': 'Skip a leading one or rotate past a zero',
        'U': 'Return to the first command after rotation',
        'BH': 'Dispatch the current command',
        'BI': 'Distinguish an append from a wrap',
        'AL': 'Find the first live pair for a deletion',
        'AN': 'Skip a value before the live queue',
        'AY': 'Find the first live pair for an append',
        'AV': 'Skip a value before an append',
        'AT': 'Mark the deleted pair as spent',
        'AU': 'Check whether the deletion emptied the queue',
        'BP': 'Cross a value during wraparound',
        'BL': 'Restore a command flag or turn at the separator',
        'AW': 'Advance through flags on an append',
        'AX': 'Complement a queue bit on an append',
        'AZ': 'Test the front bit for a conditional append',
        'BA': 'Advance through flags on a deletion',
        'BB': 'Complement a queue bit on a deletion',
        'BD': 'Append a one or begin recovery on overflow',
        'BE': 'Return through live values',
        'BF': 'Return through live flags',
        'BJ': 'Return through the inactive region',
        'BK': 'Mark a command read and select the next',
        'C': 'Clear a flag during recovery',
        'BS': 'Find the blank pair at the left end',
        'A': 'Scan back across a record or empty counter',
        'Q': 'Restore flags on the return sweep',
        'X': 'Find the right boundary during conversion',
        'AG': 'Enter the writer or finish a rollback',
        'flag': 'Select conversion or a quiet restart',
        'y': 'Beep while finding the last delete',
        'z': 'Cross a value in the failure sweep',
        'RNv': 'Read a value in the new counter',
        'NN': 'Write initial pairs and restore the boundary',
    }
    if n <= 49:
        del roles['NN']
    if n <= 48:
        del roles['z']
        roles['y'] = 'Beep and reuse the last spent pair'
    if n <= 47:
        for q in ('Z2', 'Z3', 'flag'):
            del roles[q]
        roles.update(
            BQ='Recover pairs to the left',
            AW='Start on blank tape or scan before an append',
            y='Beep and replace a missing pair',
            WW='Write a prefix or return from an overflow',
            NN='Restore the seed or read the phase marker',
            U='Skip a one or detect an all-ones word',
            HG='Restore the boundary or a record',
            M='Find the left program delimiter',
            Z1='Start a carry or enter the writer')
    if n <= 46:
        del roles['AG']
        roles.update(
            D='Start on blank tape, place a seed or signal failure',
            E='Restore the seed on overflow',
            P='Skip a zero or finish borrowing',
            L='Complement the remaining program values',
            AW='Scan flags during decrement or append',
            AX='Complement a program or queue bit',
            H='Test for a boundary on the way left',
            HD='Restore a record or enter the marker',
            Q='Cross the delimiter during conversion',
            A='Find a boundary or start a merge',
            BN='Enter placement or start a new round',
            WW='Write the initial prefix or convert a pass')
    if n == 45:
        del roles['Q']
        roles.update(
            E='Clear the value of the last spent pair',
            H='Inspect a value on the shared return sweep',
            HG='Set a high bit or cross the old separator',
            J='Complement a command value',
            A='Prepare a delete after a timeout',
            BN='Write or erase a run in the marker',
            BO='Enter recovery or clear the old boundary',
            X='Extend the marker or mark its end',
            RNv='Test for another unary counter pair',
            NN='Cross the program to the separator',
            WW='Write the initial prefix',
            Z1='Finish the delimiter or return to the marker',
            O='Borrow, test for zero or enter restoration')
    assert len(roles) == n and set(roles) == set(names.values())
    assert names['A'] == ('D' if n <= 46 else 'AW' if n == 47 else 'BQ') and names[BEEP] == 'y'
    assert all(t[2:] in names for row in T for t in row)
    rows = []
    for i, (zero, one) in enumerate(T):
        state = letters(i)
        raw = names[state]
        classes = 'beep' if state == BEEP else ''
        rows.append(
            f"<tr class='{classes}'><td>{i}</td><td>{state}</td>"
            f"<td>{raw}</td>{cell(zero)}{cell(one)}<td>{roles[raw]}</td></tr>"
        )
    wrapped = '_\n'.join('_'.join(rows_txt[i:i+10]) for i in range(0, n, 10))
    intro = """<p>The writer sets the phase bit to zero and the unary counter C to four.
The program P starts empty. Each tape pair holds a flag followed by a value.</p>
<div class="tape"><span>phase</span><span>11</span><span>C</span><span>01</span><span>10</span>
<span class="wide">P</span><span>00</span><span class="wide active">queue</span><span class="active">fuel</span></div>
<p><b>Countdown.</b> P stores complemented digits, low bit first. A physical increment
decreases P by one. Read the new physical digits from the high end, followed by a zero.
Rotate this cyclic word to start after its first zero.</p>
<p><b>Guests.</b> The commands act on a queue starting with one bit set to 1.
A zero deletes the front. A one acts only if the front is 1. It flips the tail and
appends the parity of the old tail length. An empty queue ends the run.</p>
<p><b>Records.</b> A run with r appends leaves r + 2 pairs as extra high zeros of P.
Overflow restores the budget and adds just one high zero. Neither changes P’s value.</p>
<p><b>Two passes.</b> When P reaches zero, a pair from C lets it start again one bit wider,
with all bits set. When C first runs out, P’s width gives the second pass its counter.
The second pass ends quietly if the budget suffices.</p>"""
    proof = """<p>Each restart increases the budget. Above the cost of the ideal search,
which rolls back nonhalting guests, every round is quiet. Earlier, a long sequence of
immediate deletions forces failure for a whole interval of budgets. Each timeout consumes
a distinct countdown value. This limits budget growth enough to hit that interval.</p>
<p>The final ideal width reaches BB<sup>[BB(N)]</sup>(N) for N ≤ 400. A beep occurs later
than this width. For N &gt; 400 the proof uses the earlier family of machines.</p>
"""
    if n <= 49:
        intro = intro.replace('<span>phase</span>', '<span>0111</span><span>phase</span>')
    if n <= 48:
        intro = intro.replace('starting with one bit set to 1', 'normally starting with a single 1')
        intro = intro.replace('A run with r appends leaves', 'A run with r appends normally leaves')
        proof = """<p>On exhaustion the machine beeps and reuses a spent pair as a separator.
The new seed is zero, as it is at startup. Every remaining decrement in that round beeps.
The tape at the last such beep is at least as wide as the next round’s budget.</p>
<p>Each restart increases the budget. A quiet round has a bounded increase.
These facts force a beep after BB<sup>[BB(N)]</sup>(N) steps for N ≤ 400.
Once the ideal search fits, all rounds are quiet. For N &gt; 400 the proof uses the earlier family.</p>
"""
    if n == 47:
        intro = """<p>A short initial countdown prepares the main search. Each pair on
the tape holds a flag followed by a value. The marker selects a phase.</p>
<div class="tape"><span>marker</span><span>C</span><span>01</span><span class="wide">P</span>
<span>00</span><span class="wide active">queue</span><span class="active">fuel</span></div>
<p><b>Countdown.</b> P stores complemented digits, low bit first. A physical increment
decreases P by one. Read the new physical digits from the high end and start after the
first zero. An all-ones program executes one delete.</p>
<p><b>Queue.</b> A zero deletes the front. On a front one, a one complements the tail
and appends its old length modulo two. Repeat the program until the queue empties
or the next append overflows.</p>
<p><b>Records.</b> Halting with r appends extends P by r + 2 high zeros.
Overflow usually adds one high zero. At P = 3 with two bits and two pairs left,
the machine beeps and continues with P = 24 and a zero seed.</p>
<p><b>Passes.</b> When P reaches zero, a pair from C starts a wider countdown.
The final width sets the counter for the next pass.</p>"""
        proof = """<p>After exhaustion the seed is zero and every remaining decrement beeps.
Three nonhalting programs in the final countdown guarantee enough extra space for the
next round’s budget to increase.</p>
<p>A finite interval of budgets forces a late beep. Once the ideal search fits, all
rounds are quiet. This machine covers N ≤ 400. Larger N use the earlier family.</p>"""
    if n == 46:
        intro = """<p>State D starts on blank tape. The first round begins after 92 steps.
Pairs hold a flag followed by a value. The marker selects one of three passes.</p>
<div class="tape"><span>marker</span><span>C</span><span>01</span><span class="wide">P</span>
<span>00</span><span class="wide active">queue</span><span class="active">fuel</span></div>
<p><b>Countdown.</b> P stores its low bit first. A decrement leaves the complement of
the new value. The guest reads from the high end, starting just after the first zero.
An all-ones word executes a delete.</p>
<p><b>Records.</b> Halting with r appends extends P by r + 2 high zeros.
A timeout adds one high zero and restores the fuel. On exhaustion a beep marks the
transition to a zero seed.</p>
<p><b>Passes.</b> When P reaches zero a pair from C starts a wider countdown.
At unary underflow the width sets C for the next pass.</p>"""
        proof = """<p>The final pass restarts one cell farther left. A round beginning
with g fuel pairs ends with width plus fuel at least g + 3. The restart loses one,
so the next round has at least g + 2.</p>
<p>A finite interval of budgets forces a late beep. Once the ideal search fits, all
rounds are quiet. This machine covers N ≤ 400. Larger N use the earlier family.</p>"""
    if n == 45:
        intro = """<p>State D starts on blank tape. At step 306 the first program has
value 13. Regular rounds start with C = 2 and P = 61.</p>
<div class="tape"><span>marker</span><span>C+1</span><span>01</span><span class="wide">P</span>
<span>00</span><span class="wide active">queue</span><span class="active">fuel</span></div>
<p><b>Countdown.</b> P stores its low bit first. A decrement leaves the complement of
the new value. The guest reads from the high end, starting just after the first zero.
An all-ones word executes a delete.</p>
<p><b>Records.</b> Halting with r appends extends P by r + 1 high zeros.
The last spent pair becomes the separator. A timeout adds one high zero and
restores the fuel.</p>
<p><b>Passes.</b> Each unary pair starts a wider countdown. The first underflow
writes a marker and converts the program to a counter. The second starts a new round.</p>"""
        proof = """<p>After a beep the machine continues with just the seed. The last
decrement of the last countdown deletes this seed, giving a beep late enough to
bound the next budget.</p>
<p>Regular rounds gain at least eight pairs each. Once the ideal search fits,
all rounds are quiet. This machine covers N ≤ 400. Larger N use the earlier family.</p>"""
    note = f"Each row in <code>tools/sub100/{RAWF}.py</code> has a distinct state here."
    return document(intro, proof, note, rows, wrapped)


def document(intro, proof, note, rows, wrapped):
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<title>Beeping Busy Beaver · The {n}-state machine</title>
<style>
@page {{
  size: A4; margin: 12mm 13mm 13mm;
  @bottom-left {{ content: 'BBB-lean    /    machine/bbb{n}.txt'; color: #456277;
    font: 8pt 'DejaVu Sans Mono', monospace; }}
  @bottom-right {{ content: counter(page) '   /   ' counter(pages);
    color: #456277; font: bold 8pt 'DejaVu Sans', sans-serif; }}
}}
body {{ margin: 0; color: #142f46; font: 10pt/1.29 'DejaVu Sans', sans-serif; }}
h1, h2, p, pre {{ margin: 0; }}
h1 {{ font-size: 23pt; line-height: 1.2; letter-spacing: -.6pt; }}
h2 {{ margin: 10pt 0 3pt; font-size: 12pt; }}
p + p {{ margin-top: 4pt; }}
code, pre {{ font-family: 'DejaVu Sans Mono', monospace; }}
code {{ font-size: .94em; }}
.kicker {{ padding-bottom: 5pt; border-bottom: 1pt solid #0c736c;
  margin-bottom: 8pt; color: #0c736c; font-size: 8pt; font-weight: bold;
  letter-spacing: 1.2pt; text-transform: uppercase; }}
.result {{ background: #ecf5f4; border-left: 3pt solid #0c736c;
  padding: 8pt 11pt; margin: 10pt 0; }}
.formula {{ font-size: 14pt; font-weight: bold; }}
sup {{ line-height: 0; font-size: .72em; }}
.tape {{ display: table; table-layout: fixed; width: 100%; margin: 6pt 0; }}
.tape span {{ display: table-cell; padding: 4pt 0; border-right: 2pt solid white;
  font: bold 9pt 'DejaVu Sans Mono', monospace; text-align: center; background: #e8eff5; }}
.tape .active {{ background: #d6efeb; }}
.tape .wide {{ width: 16%; }}
.std {{ padding: 6pt 9pt; background: #f0f4f7; font-size: 8pt; line-height: 1.32; }}
.credit {{ font-size: 8pt; margin-top: 8pt; color: #456277; }}
.tablepage {{ break-before: page; }}
.tablepage h1 {{ font-size: 17pt; margin-bottom: 4pt; }}
.tablepage p {{ font-size: 9pt; margin-bottom: 6pt; }}
table {{ table-layout: fixed; width: 100%; border-collapse: collapse;
  font: 8.3pt/1.15 'DejaVu Sans Mono', monospace; }}
th, td {{ padding: .35pt 3pt; text-align: left; white-space: nowrap; }}
th, td:last-child {{ font-family: 'DejaVu Sans', sans-serif; }}
th {{ background: #183950; color: white; padding-top: 3pt; padding-bottom: 3pt; }}
td:first-child {{ text-align: right; padding-right: 6pt; color: #496076; }}
td:nth-child(2) {{ font-weight: bold; color: #075f5b; }}
td:last-child {{ font-size: 8.2pt; }}
tr:nth-child(even) {{ background: #f0f4f7; }}
tr:nth-child(8n+1) {{ border-top: .45pt solid #bdced7; }}
tr.beep, .key {{ background: #fff1bf; }}
td.tobeep, .incoming {{ background: #ffcf56; font-weight: bold; }}
</style></head>
<body>
<div class="kicker">Beeping Busy Beaver &nbsp; / &nbsp; Lean 4</div>
<h1>The {n}-state beeping Turing machine</h1>
<div class="result">
<p class="formula">BBB(N) &gt; BB<sup>[BB(N)]</sup>(N) &nbsp; for every N ≥ {n}</p>
<p>Start with N and apply the ordinary Busy Beaver function BB exactly BB(N) times.
The Beeping Busy Beaver value exceeds the result.</p>
</div>
<p><code>BBB.Coq.main : MainStatement</code> proves this bound using the definitions in <code>BBB/Spec.lean</code>.</p>
<h2>What counts as a beep?</h2>
<p>The machine starts in <b>A</b> on a blank tape and runs forever. Each visit to <b>{BEEP}</b> is a beep.
If the last beep comes after <i>s</i> transitions, the machine scores <i>s</i>&nbsp;+&nbsp;1.</p>
<h2>One round on the tape</h2>
{intro}
<h2>Why a last beep exists</h2>
{proof}<p>The proof uses only <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>.
The separate check in <code>tools/sub100/isocheck.py</code> matches all {2 * n} transitions
and the beep state to the Lean machine.</p>
<h2>Standard machine string</h2>
<pre class="std">{wrapped}</pre>
<p class="credit">Alon Yuval’s construction, originally formalized with Claude and reduced to {n} states with Codex.</p>
<div class="tablepage">
<div class="kicker">Beeping Busy Beaver &nbsp; / &nbsp; {n} states · {2 * n} transitions</div>
<h1>Transition table</h1>
<p><code>1L{BEEP}</code> means write 1, move left and enter {BEEP}. <span class="key">{BEEP} beeps.</span>
<span class="incoming">Gold marks transitions into {BEEP}.</span><br>
{note}</p>
<table>
<colgroup><col style="width:5%"><col style="width:7%"><col style="width:17%">
<col style="width:9%"><col style="width:9%"><col style="width:53%"></colgroup>
<thead><tr><th>#</th><th>State</th><th>Raw names</th><th>Read 0</th><th>Read 1</th><th>Role in the machine</th></tr></thead>
<tbody>{''.join(rows)}</tbody>
</table>
</div>
</body></html>"""


if N in (45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64):
    with open(sys.argv[2], 'w', encoding='utf-8') as output:
        output.write(render_shared() if N <= 50 else render_guide())
    print('rows', n)
    sys.exit(0)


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
