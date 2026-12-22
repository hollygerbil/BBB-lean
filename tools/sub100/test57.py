"""Simulate bbb57.txt in lockstep with m38 and compare with an abstract round."""
from collections import deque
from pathlib import Path
from random import Random

import m38
from exportm import parse

MACHINE = Path(__file__).resolve().parents[2] / 'machine'
table = parse((MACHINE / 'bbb57.txt').read_text())
labels = {q: name for line in (MACHINE / 'bbb57.names').read_text().splitlines()
          for name, group in [line.split()] for q in group.split('|')}
if not __debug__:
    raise RuntimeError("Run these checks without Python optimization")
assert len(table) == 57 and labels[m38.START] == 'A' and labels[m38.BEEP] == 'V'

# Include transitions missed by the finite traces, including the three
# symbolic names of the shared state AG in the unmerged machine.
assert set(m38.M) == set(labels) and set(table) == set(labels.values())
for state, row in m38.M.items():
    for bit in (0, 1):
        write, move, target = row[bit]
        assert table[labels[state]][bit] == (write, move, labels[target])


def simulate(tape, h, q, limit):
    for i in range(limit):
        s = tape.get(h, 0)
        yield i, q, s, h
        w, d, nxt = m38.M[q][s]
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
    committed, need = [], 2
    while fuel >= need:
        fuel -= need
        if 1 in p:
            j = p.index(1)
            p[:j + 1] = [1] * j + [0]
            used = guest(p[j + 1:] + [0], fuel)
            if used is None:
                need = 0  # rollback reuses the two reserved pairs
            else:
                need = 2
                fuel -= used
                committed += [0] + [1] * (used + 1)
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
        committed, need = [], 2
        tape, h = layout(flag, [1] * c, p, fuel)
        yield h, ones(tape)
    yield True, -1 - 2 * flag, total + flag + 5


def check_reset(tape, h, pairs):
    # Synthetic queries may leave too few pairs for the writer.
    assert pairs >= 5
    assert ones(tape) == set(range(h + 2, h + 2 * pairs + 1, 2))


def check_query(flag, counter, program, fuel):
    expected = reference(flag, counter, program, fuel)
    tape, h = layout(flag, counter, program, fuel)
    beep = False
    previous = None
    for i, q, s, x in simulate(tape, h, 'Ff4', 2_000_000):
        if q == 'Ff4' and previous == 'Bk2f':
            assert s == 1
            assert next(expected) == (x, ones(tape))
        beep |= q == m38.BEEP
        if q == 'Ff4' and s == 0:
            pairs = len(ones(tape))
            check_reset(tape, x, pairs)
            assert list(expected) == [(beep, x, pairs)]
            return i, beep
        previous = q


def check_blank():
    """Check startup and every complete round from the blank tape through budget 100."""
    tape = {}
    round_step = 159
    budget = 1
    previous = None
    for i, q, s, x in simulate(tape, 0, m38.START, 6_000_000):
        if i < 159:
            continue
        if i == 159:
            assert q == 'Ff4' and not s and x == -11
        elif i > round_step + 104 and q == 'Ff4' and not s:
            # Round boundaries are visits to Ff4 on 0 outside the writer.
            new_budget = len(ones(tape)) - 8
            assert new_budget - budget in (3, 4)
            assert list(expected) == [(beep, x - origin, new_budget + 8)]
            assert beep
            round_step, budget = i, new_budget
        if i == round_step:
            check_reset(tape, x, budget + 8)
            if budget > 100:
                return i, budget
            origin = x - 3
            expected = reference(0, [1] * 4, [0, 1], budget)
            beep = False
        beep |= q == m38.BEEP
        # The 104-step writer ends at the first available pair.
        if i == round_step + 104:
            initial, head = layout(0, [1] * 4, [0, 1], budget)
            assert q == 'PlRv' and not beep
            assert (head + 2, ones(initial)) == (x - origin, {k - origin for k in ones(tape)})
        elif i > round_step + 104 and q == 'Ff4' and previous == 'Bk2f':
            assert s == 1
            assert next(expected) == (x - origin, {k - origin for k in ones(tape)})
        previous = q


def samples():
    yield from ((0, [1] * 4, [0, 1], g) for g in range(48))
    for flag in (0, 1):
        for k in range(6):
            for g in range(30):
                yield flag, [], [1, 1] + [0] * k, g
    rng = Random(11)
    for _ in range(650):
        flag = rng.randrange(2)
        c = [1] * rng.randrange(10)
        p = rng.choices([0, 1], k=rng.randrange(13))
        yield flag, c, p, rng.randrange(54)


if __name__ == '__main__':
    steps, budget = check_blank()
    print(f"Blank tape through budget 100 (start of {budget}): {steps} steps")
    results = [check_query(*case) for case in samples()]
    print(len(results), "rounds checked,", sum(b for _, b in results), "beeping,",
          sum(i for i, _ in results), "steps")
