"""Simulate bbb64.txt in lockstep with m32 and compare with an abstract round."""
from collections import deque
from pathlib import Path
from random import Random

import m32
from exportm import parse

MACHINE = Path(__file__).resolve().parents[2] / 'machine'
table = parse((MACHINE / 'bbb64.txt').read_text())
labels = {q: name for line in (MACHINE / 'bbb64.names').read_text().splitlines()
          for name, group in [line.split()] for q in group.split('|')}
if not __debug__:
    raise RuntimeError("Run these checks without Python optimization")
assert len(table) == 64 and labels[m32.START] == 'A' and labels[m32.BEEP] == 'AB'

# Include transitions missed by the finite traces, including the three
# symbolic names of the shared state AN in the unmerged machine.
assert set(m32.M) == set(labels) and set(table) == set(labels.values())
for state, row in m32.M.items():
    for bit in (0, 1):
        write, move, target = row[bit]
        assert table[labels[state]][bit] == (write, move, labels[target])


def simulate(tape, h, q, limit):
    for i in range(limit):
        s = tape.get(h, 0)
        yield i, q, s, h
        w, d, nxt = m32.M[q][s]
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
    used, deleted = 0, 0
    while True:
        for command in program:
            if command:
                data.popleft()
                deleted += 1
                if not data:
                    return used
            elif data[0]:
                if used == fuel:
                    return None
                # Each deletion toggles the output, starting with one.
                data.append(int(deleted % 2 == 0))
                used += 1


def reference(flag, counter, program, fuel):
    """Yield query boundaries, followed by the outcome, tape origin and next budget."""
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
            p = [1] * (len(p) + 3) + committed
        elif not flag:
            assert committed and committed[0] == 0
            flag = 1
            c = len(p) + 3
            p = committed[1:]
        else:
            yield False, -3, total - 2
            return
        committed, need = [], 2
        tape, h = layout(flag, [1] * c, p, fuel)
        yield h, ones(tape)
    yield True, -1 - 2 * flag, total + flag - 2


def check_reset(tape, h, budget):
    # K has budget + 7 fuel pairs. Its head starts on the preceding blank.
    assert budget >= 0
    assert ones(tape) == set(range(h + 2, h + 2 * (budget + 8), 2))


def check_query(flag, counter, program, fuel):
    expected = reference(flag, counter, program, fuel)
    tape, h = layout(flag, counter, program, fuel)
    beep = False
    for i, q, s, x in simulate(tape, h, 'Xs', 2_000_000):
        if q == 'Xs' and i:
            assert next(expected) == (x, ones(tape))
        beep |= q == m32.BEEP
        if q == 'Ff4' and s == 0:
            budget = len(ones(tape)) - 7
            check_reset(tape, x, budget)
            assert list(expected) == [(beep, x, budget)]
            return i, beep


def check_blank():
    """Check startup and each round from the blank tape through budget 84."""
    tape = {}
    previous = None
    expected = None
    for i, q, s, x in simulate(tape, 0, m32.START, 3_000_000):
        if q == 'Ff4' and not s and previous == 'RbF0':
            # The first two startup visits have too little fuel for a full round.
            if i == 8:
                assert x == -4 and ones(tape) == {-2, 0}
            elif i == 47:
                assert x == -11 and ones(tape) == set(range(-9, 5, 2))
            else:
                if expected is None:
                    assert i == 175 and x == -17
                    budget = 4
                else:
                    assert i > round_step + 186 and beep
                    assert list(expected) == [(beep, x - origin, budget + 4)]
                    budget += 4
                check_reset(tape, x, budget)
                if budget == 88:
                    return i
                # The new flag begins five cells to the left of the writer head.
                origin = x - 5
                round_step = i
                expected = reference(0, [1] * 5, [1], budget)
                beep = False
        if expected is not None:
            beep |= q == m32.BEEP
            if i == round_step + 186:
                # The writer reaches the value cell of the first fuel pair.
                initial, head = layout(0, [1] * 5, [1], budget)
                assert q == 'PlRv' and not beep
                assert (head + 2, ones(initial)) == (x - origin, {k - origin for k in ones(tape)})
            elif i > round_step + 186 and q == 'Xs':
                assert next(expected) == (x - origin, {k - origin for k in ones(tape)})
        previous = q


def samples():
    yield from ((0, [1] * 5, [1], g) for g in range(48))
    for flag in (0, 1):
        for k in range(6):
            for g in range(30):
                yield flag, [], [1, 1] + [0] * k, g
    rng = Random(11)
    for _ in range(650):
        flag = rng.randrange(2)
        c = [1] * rng.randrange(10)
        p = rng.choices([0, 1], k=rng.randrange(13))
        if not flag and not c and sum(v << i for i, v in enumerate(p)) < 3:
            p += [1, 1]
        yield flag, c, p, rng.randrange(54)


if __name__ == '__main__':
    print("Blank tape through budget 84 (start of 88):", check_blank(), "steps")
    results = [check_query(*case) for case in samples()]
    print(len(results), "rounds checked,", sum(b for _, b in results), "beeping,",
          sum(i for i, _ in results), "steps")
