"""Synthesize the rightward scans used by m28 and m29.

Run `python parity_search.py` in tools/sub100 with python-sat installed.
A state reads one cell, leaves it unchanged and moves right. Each sample
specifies an entry, the tape fragment to cross, and an exit. The SAT search
allows sharing between the append, delete, merge, rename and wrap scans.

The samples are finite. UNSAT constrains only this particular scan model.
The Lean phase proofs check the selected table for arbitrary lengths.
"""
from itertools import product

from pysat.formula import IDPool
from pysat.solvers import Cadical195

from m28 import M, R

# State names follow the order of first visits in the selected SAT model.
NAMES = ('F1a0', 'WL', 'WLv', 'F1a1w', 'F1d', 'Bk1f', 'Bk2v', 'F1a0v', 'Bk2f')
START = {'append': 'F1a0', 'delete': 'F1d', 'merge': 'Bk1f', 'rename': 'Bk2f', 'wrap': 'WL'}
EXITS = ('F2a1v', 'F2a0v', 'Xs', 'F2dv', 'WM')


def words(limit):
    for n in range(limit + 1):
        for word in product('01', repeat=n):
            yield ''.join(word)


def samples():
    # Skip the unread program, the 11 separator, then the first f = 0.
    # An even number of remaining deletes selects append-1.
    for word in words(4):
        suffix = word + '0'
        cells = ''.join('1' + bit for bit in suffix) + '110'
        yield 'append', cells, EXITS[suffix.count('1') % 2]
        yield 'delete', cells, 'F2dv'
    yield 'append', '110', 'F2a1v'

    # On wrap find the first zero of the binary program counter.
    for length in range(6):
        yield 'wrap', '01' * length + '00', 'WM'

    # Query end. The final 00 before the new separator aligns both walks.
    for count in range(1, 5):
        for committed in ('', '0001', '000101', '00010001'):
            for length in range(2, 5):
                cells = '11' * count + '01' * length + committed + '001'
                yield 'merge', cells, 'Xs'
    yield 'merge', '11001', 'Xs'  # Short path used during initialization.
    for word in words(3):
        yield 'rename', ''.join('0' + bit for bit in word) + '001', 'Xs'


def synthesize(size):
    states = tuple(range(size))
    targets = states + EXITS
    variable = IDPool().id
    clauses = []

    def exactly_one(choices):
        choices = list(choices)
        clauses.append(choices)
        for i, x in enumerate(choices):
            for y in choices[i + 1:]:
                clauses.append([-x, -y])

    def arc(i, bit, target):
        return variable(('arc', i, bit, target))

    def at(node, i):
        return variable(('at', node, i))

    for i, bit in product(states, '01'):
        exactly_one(arc(i, bit, target) for target in targets)

    # Every proper prefix of a sample has a unique control state.
    nodes = {}
    for entry, cells, exit_state in samples():
        for k, bit in enumerate(cells):
            node = (entry, cells[:k])
            if node not in nodes:
                nodes[node] = len(nodes)
                exactly_one(at(node, i) for i in states)
            next_node = (entry, cells[:k + 1])
            if k + 1 == len(cells):
                for i in states:
                    clauses.append([-at(node, i), arc(i, bit, exit_state)])
            elif next_node not in nodes:
                for i, j in product(states, repeat=2):
                    clauses.append([-at(node, i), -at(next_node, j), arc(i, bit, j)])

    # Break permutation symmetry by numbering states in order of first use.
    ordered = list(nodes)
    for k, node in enumerate(ordered):
        for j in range(1, size):
            clauses.append([-at(node, j)] + [at(prev, j - 1) for prev in ordered[:k]])

    with Cadical195(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        model = set(solver.get_model())
    entries = {entry: next(i for i in states if at((entry, ''), i) in model)
               for entry in START}
    rows = {(i, b): next(t for t in targets if arc(i, b, t) in model)
            for i, b in product(states, '01')}
    return entries, rows


def check(entries, rows):
    for entry, cells, exit_state in samples():
        q = entries[entry]
        for bit in cells:
            q = rows[q, bit]
        assert q == exit_state


if __name__ == '__main__':
    for size in (8, 9):
        result = synthesize(size)
        print(size, 'states', 'SAT' if result else 'UNSAT')
        if result:
            entries, rows = result
            check(entries, rows)
            print('Entry states', entries)
            for i in range(size):
                print(i, rows[i, '0'], rows[i, '1'])

    # Check the chosen implementation independently of solver tie-breaking.
    selected = {}
    for q in NAMES:
        for bit in (0, 1):
            written, move, target = M[q][bit]
            assert (written, move) == (bit, R)
            selected[q, str(bit)] = target
    check(START, selected)
    print('All samples passed for the m28 scans')
