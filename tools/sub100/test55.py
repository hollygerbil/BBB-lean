"""Simulate bbb55.txt in lockstep with m40 and compare with an abstract round."""
from collections import deque
from pathlib import Path
from random import Random

import m40
from exportm import parse

MACHINE = Path(__file__).resolve().parents[2] / 'machine'
table = parse((MACHINE / 'bbb55.txt').read_text())
labels = {q: name for line in (MACHINE / 'bbb55.names').read_text().splitlines()
          for name, group in [line.split()] for q in group.split('|')}
if not __debug__:
    raise RuntimeError("Run these checks without Python optimization")
assert len(table) == 55 and labels[m40.START] == 'A' and labels[m40.BEEP] == 'V'

# Include transitions missed by the finite traces, including the three
# symbolic names of the shared state AE in the unmerged machine.
assert set(m40.M) == set(labels) and set(table) == set(labels.values())
for state, row in m40.M.items():
    for bit in (0, 1):
        write, move, target = row[bit]
        assert table[labels[state]][bit] == (write, move, labels[target])


def simulate(tape, h, q, limit):
    for i in range(limit):
        s = tape.get(h, 0)
        yield i, q, s, h
        w, d, nxt = m40.M[q][s]
        assert table[labels[q]][s] == (w, d, labels[nxt])
        tape[h] = w
        h += d
        q = nxt
    raise AssertionError("simulation limit reached")


def ones(tape):
    return {k for k, v in tape.items() if v}


def layout(flag, counter, program, fuel):
    pairs = ([(0, flag)] + [(1, v) for v in counter] + [(1, 1)]
             + [(0, v) for v in program] + [(0, 0), (1, 1)])
    h = 2 * len(pairs) - 1
    pairs += [(0, 1)] * fuel
    return {2 * i + j: v for i, p in enumerate(pairs) for j, v in enumerate(p)}, h


def guest(program, fuel):
    """Count appends until the queue empties. None means the next append won't fit."""
    data = deque([1])
    used = 0
    while True:
        for command in program:
            if not command:
                data.popleft()
                if not data:
                    return used
            elif data[0]:
                if used == fuel:
                    return None
                # Keep the front and flip the rest, appending the old tail length mod 2.
                tail = list(data)[1:]
                data = deque([1] + [1 - x for x in tail] + [len(tail) % 2])
                used += 1


def reference(flag, counter, program, fuel):
    """Yield query boundaries, followed by the outcome, reset head and fuel pair count."""
    c, p = len(counter), list(program)
    total = c + len(p) + fuel
    committed, short = [], 0
    while fuel:
        if 1 in p:
            if fuel == 1:
                # A live zero skips every append and the first delete empties the queue.
                short = 1
                break
            j = p.index(1)
            p[:j + 1] = [1] * j + [0]
            used = guest(p[::-1] + [0], fuel - 2)
            if used is None:
                # A rollback extends the tape by one pair and commits exactly that much.
                total += 1
                committed.append(1)
            else:
                fuel -= used + 2
                committed += [1] * (used + 2)
            continue
        if c:
            c -= 1
            p = [0] * (len(p) + 2) + [1] + committed
        elif not flag:
            flag = 1
            c = len(p) + 2
            p = committed
        else:
            yield False, -3, total + 5
            return
        committed, short = [], int(fuel == 1)
        fuel = max(fuel - 2, 0)
        tape, h = layout(flag, [1] * c, p, fuel)
        yield h + 1, ones(tape)
    yield True, -1 - 2 * flag, total + flag + 6 + short


def check_reset(tape, h, pairs):
    assert pairs >= 5
    assert ones(tape) == {h + 1} | set(range(h + 2, h + 2 * pairs + 1, 2))


def check_query(flag, counter, program, fuel):
    expected = reference(flag, counter, program, fuel)
    tape, h = layout(flag, counter, program, fuel)
    beep = pending = False
    for i, q, s, x in simulate(tape, h + 2, 'PlRv', 115_000_000):
        if pending and q == 'Dn':
            assert next(expected) == (x, ones(tape))
            pending = False
        pending |= q == 'Bk2f' and s == 1
        beep |= q == m40.BEEP
        if q == 'Ff4' and s == 0:
            pairs = len(ones(tape)) - 1
            check_reset(tape, x, pairs)
            assert list(expected) == [(beep, x, pairs)]
            return i, beep


def check_blank():
    """Check startup and every complete round from blank tape through budget 46."""
    tape = {}
    round_step = 292
    budget = 3
    pending = False
    for i, q, s, x in simulate(tape, 0, m40.START, 40_000_000):
        if i < 292:
            continue
        if i == 292:
            assert q == 'Ff4' and not s and x == -14
        elif i > round_step + 188 and q == 'Ff4' and not s:
            new_budget = len(ones(tape)) - 11
            assert new_budget >= budget + 4
            assert list(expected) == [(beep, x - origin, new_budget + 10)]
            assert beep
            round_step, budget = i, new_budget
        if i == round_step:
            check_reset(tape, x, budget + 10)
            if budget > 46:
                return i, budget
            origin = x - 5
            expected = reference(0, [1] * 5, [1] * 4, budget)
            beep = False
        beep |= q == m40.BEEP
        if i == round_step + 188:
            initial, head = layout(0, [1] * 5, [1] * 4, budget)
            assert q == 'PlRv' and not beep
            assert (head + 2, ones(initial)) == (x - origin, {k - origin for k in ones(tape)})
        elif i > round_step + 188:
            if pending and q == 'Dn':
                assert next(expected) == (x - origin, {k - origin for k in ones(tape)})
                pending = False
            pending |= q == 'Bk2f' and s == 1


def check_long_prefix(rollbacks=333):
    """Check a prefix of the 50-bit countdown reached from blank at budget 52."""
    tape = {}
    index = 0
    for i, q, s, x in simulate(tape, 0, m40.START, 2_000_000):
        if i == 31_540:
            assert q == 'Ff4' and not s
            origin = x - 5
        if i < 31_540 + 188 or q != 'PlRv':
            continue
        # Fifteen guests and one underflow lead to the second query.
        index += 1
        if index < 17:
            continue
        r = index - 17
        v = 2 ** 50 - 64 - r
        # Seven free pairs allow five appends, so the sixth high one overflows.
        assert v >> 44 == 63
        program = [(int(r > 0 and j >= 45), (v >> j) & 1) for j in range(50)]
        pairs = ([(0, 0)] + [(1, 1)] * 5 + program + [(int(r > 0), 0), (1, 1)]
                 + [(0, 1)] * (r + 7))
        assert x == origin + 117 + 2 * r
        assert ones(tape) == {origin + 2 * j + k for j, pair in enumerate(pairs)
                              for k, bit in enumerate(pair) if bit}
        if r == rollbacks:
            return i


def samples():
    yield from ((0, [1] * 5, [1] * 4, g) for g in range(47))
    for flag in (0, 1):
        for k in range(6):
            for g in range(30):
                yield flag, [], [1, 1] + [0] * k, g
    rng = Random(11)
    for _ in range(651):
        flag = rng.randrange(2)
        c = [1] * rng.randrange(10)
        p = rng.choices([0, 1], k=rng.randrange(9))
        yield flag, c, p, rng.randrange(11)


if __name__ == '__main__':
    steps, budget = check_blank()
    print(f"Blank tape through budget 46 (start of {budget}): {steps} steps")
    print("Blank through 333 rollbacks of the 50-bit query:", check_long_prefix(), "steps")
    results = [check_query(*case) for case in samples()]
    print(len(results), "rounds checked,", sum(b for _, b in results), "beeping,",
          sum(i for i, _ in results), "steps")
