"""Simulate bbb52.txt in lockstep with m43 and compare with an abstract round."""
from collections import deque
from pathlib import Path
from random import Random

import m43
from exportm import parse

MACHINE = Path(__file__).resolve().parents[2] / 'machine'
table = parse((MACHINE / 'bbb52.txt').read_text())
labels = {q: name for line in (MACHINE / 'bbb52.names').read_text().splitlines()
          for name, group in [line.split()] for q in group.split('|')}
if not __debug__:
    raise RuntimeError("Run these checks without Python optimization")
assert len(table) == 52 and labels[m43.START] == 'A' and labels[m43.BEEP] == 'U'

# Include transitions missed by the finite traces, including the three
# symbolic names of the shared state AC in the unmerged machine.
assert set(m43.M) == set(labels) and set(table) == set(labels.values())
for state, row in m43.M.items():
    for bit in (0, 1):
        write, move, target = row[bit]
        assert table[labels[state]][bit] == (write, move, labels[target])


def simulate(tape, h, q, limit):
    for i in range(limit):
        s = tape.get(h, 0)
        yield i, q, s, h
        w, d, nxt = m43.M[q][s]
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
    temporary = counter == [0]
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
        if temporary:
            temporary = False
            c = len(p) + 3
            p = committed
        elif c:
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
        beep |= q == m43.BEEP
        if q == 'Ff4' and s == 0:
            pairs = len(ones(tape)) - 1
            check_reset(tape, x, pairs)
            assert list(expected) == [(beep, x, pairs)]
            return i, beep


def check_blank():
    """Check the writer, query boundaries, and every round through budget 76."""
    tape = {}
    round_step, budget = 79, 2
    pending = False
    for i, q, s, x in simulate(tape, 0, m43.START, 500_000):
        if i < 79:
            continue
        if i == 79:
            assert q == 'Ff4' and not s and x == -11
        elif i > round_step + 110 and q == 'Ff4' and not s:
            new_budget = len(ones(tape)) - 6
            assert new_budget >= budget + 6
            assert list(expected) == [(beep, x - origin, new_budget + 5)]
            assert beep
            round_step, budget = i, new_budget
        if i == round_step:
            check_reset(tape, x, budget + 5)
            if budget > 76:
                return i, budget
            origin = x - 9
            expected = reference(0, [0], [0, 1, 1, 1, 1], budget)
            beep = False
        beep |= q == m43.BEEP
        if i == round_step + 110:
            initial, head = layout(0, [0], [0, 1, 1, 1, 1], budget)
            assert q == 'PlRv' and not beep
            assert (head + 2, ones(initial)) == (x - origin, {k - origin for k in ones(tape)})
        elif i > round_step + 110:
            if pending and q == 'Dn':
                assert next(expected) == (x - origin, {k - origin for k in ones(tape)})
                pending = False
            pending |= q == 'Bk2f' and s == 1


def check_prefix(rollbacks=512):
    """Check the entire tape after each rollback of the first 77-bit program."""
    tape = {}
    r = 0
    for i, q, s, x in simulate(tape, 0, m43.START, 8_000_000):
        if i < 337_869 or q != "PlRv":
            continue
        # The temporary 10 has become an extra unary pair. There are
        # nine free pairs, so the eighth high one overflows on append.
        v = (1 << 77) - 1 - r
        assert v >> 69 == 255
        program = [(int(r > 0 and j >= 70), (v >> j) & 1) for j in range(77)]
        pairs = ([(0, 0)] + [(1, 1)] * 9 + program + [(int(r > 0), 0), (1, 1)]
                 + [(0, 1)] * (r + 9))
        assert x == 89 + 2 * r
        assert ones(tape) == {-90 + 2 * j + k for j, pair in enumerate(pairs)
                              for k, bit in enumerate(pair) if bit}
        if r == rollbacks:
            return i
        r += 1


def samples():
    yield from ((0, [0], [0, 1, 1, 1, 1], g) for g in range(47))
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
    print(f"Blank through budget 76 (start of {budget}): {steps} steps")
    print("Blank through 512 rollbacks of the 77-bit query:", check_prefix(), "steps")
    results = [check_query(*case) for case in samples()]
    print(len(results), "rounds checked,", sum(b for _, b in results), "beeping,",
          sum(i for i, _ in results), "steps")
