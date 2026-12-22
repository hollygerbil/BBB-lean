"""Simulate bbb68.txt in lockstep with m29 and compare with an abstract round."""
from collections import deque
from pathlib import Path
from random import Random

import m29
from exportm import parse

MACHINE = Path(__file__).resolve().parents[2] / 'machine'
table = parse((MACHINE / 'bbb68.txt').read_text())
labels = {q: name for line in (MACHINE / 'bbb68.names').read_text().splitlines()
          for name, group in [line.split()] for q in group.split('|')}
assert len(table) == 68 and labels[m29.START] == 'A' and labels[m29.BEEP] == 'AC'


def simulate(tape, h, q, limit):
    for i in range(limit):
        s = tape.get(h, 0)
        yield i, q, s, h
        w, d, nxt = m29.M[q][s]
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
    output = [int(sum(program[i+1:]) % 2 == 0) for i in range(len(program))]
    used = 0
    while True:
        for command, value in zip(program, output):
            if command:
                data.popleft()
                if not data:
                    return used
            elif data[0]:
                if used == fuel:
                    return None
                used += 1
                data.append(value)


def reference(flag, counter, program, fuel):
    """Yield query boundaries, followed by the outcome, tape origin and next budget."""
    c, p = list(counter), list(program)
    total = len(c) + len(p) + fuel
    committed, need, origin = [], 2, 0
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
        if 1 in c:
            i = len(c) - 1 - c[::-1].index(1)
            c[i:] = [0] + [1] * (len(c) - i - 1)
            p = [1] * (len(p) + 2) + committed
        elif not flag:
            assert committed and committed[0] == 0
            flag = 1
            c = [1] * (len(c) + len(p) + 4)
            p = committed[1:]
            origin -= 2
        else:
            yield False, origin - 2, total - origin // 2
            return
        committed, need = [], 2
        tape, h = layout(flag, c, p, fuel)
        yield h + origin, {k + origin for k in ones(tape)}
    yield True, origin - 2 * flag, total - origin // 2 + flag


def check_reset(tape, h, budget):
    assert ones(tape) == set(range(h + 2, h + 2 * (budget + 6), 2))


def check_query(flag, counter, program, fuel):
    expected = reference(flag, counter, program, fuel)
    tape, h = layout(flag, counter, program, fuel)
    beep = False
    for i, q, s, x in simulate(tape, h, 'Xs', 2_000_000):
        if q == 'Xs' and i:
            assert next(expected) == (x, ones(tape))
        beep |= q == m29.BEEP
        if q == 'Ff4' and s == 0:
            budget = len(ones(tape)) - 5
            check_reset(tape, x, budget)
            assert list(expected) == [(beep, x + 1, budget)]
            return i, beep


def check_blank():
    tape = {}
    budget = 1
    for i, q, s, x in simulate(tape, 0, m29.START, 4_000_000):
        if q == 'Ff4' and s == 0 and i >= 41:
            if budget == 1:
                assert i == 41
            check_reset(tape, x, budget)
            if budget == 82:
                return i
            budget += 3


def samples():
    yield from ((0, [1, 1, 0], [], g) for g in range(48))
    for flag in (0, 1):
        for k in range(6):
            for g in range(30):
                yield flag, [0] * 3, [1, 1] + [0] * k, g
    rng = Random(11)
    for _ in range(650):
        flag = rng.randrange(2)
        c = rng.choices([0, 1], k=3 if not flag else rng.randrange(2, 10))
        p = rng.choices([0, 1], k=rng.randrange(13))
        if not flag and not any(c) and sum(v << i for i, v in enumerate(p)) < 3:
            p += [1, 1]
        yield flag, c, p, rng.randrange(54)


if __name__ == '__main__':
    print("Blank tape through budget 82:", check_blank(), "steps")
    results = [check_query(*case) for case in samples()]
    print(len(results), "rounds checked,", sum(b for _, b in results), "beeping,",
          sum(i for i, _ in results), "steps")
