"""Simulate the exported machine in lockstep with m26 and check the round semantics."""
from pathlib import Path
from random import Random

import m26
from exportm import parse
from ref6 import run

HERE = Path(__file__).resolve().parent
table = parse((HERE.parents[1] / "machine/bbb71.txt").read_text())
labels = {q: name for line in (HERE / "bbb71.names").read_text().splitlines()
          for name, group in [line.split()] for q in group.split('|')}
assert len(table) == 71 and labels[m26.START] == 'A' and labels[m26.BEEP] == 'AC'


def simulate(tape, h, q, limit):
    for i in range(limit):
        s = tape.get(h, 0)
        yield i, q, s, h
        w, d, nxt = m26.M[q][s]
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


def reference(flag, counter, program, fuel):
    """Yield query starts, then a Boolean saying whether the round beeps."""
    c, p = list(counter), list(program)
    com, need = [], 2
    while fuel >= need:
        fuel -= need
        if 1 in p:
            j = p.index(1)
            p[:j + 1] = [1] * j + [0]
            appends = run(p[j + 1:] + [0], fuel)
            if appends is None:
                need = 0
            else:
                need = 2
                fuel -= appends
                com += [0] + [1] * (appends + 1)
            continue
        if 1 in c:
            i = len(c) - 1 - c[::-1].index(1)
            c[i:] = [0] + [1] * (len(c) - i - 1)
            p = [1] * (len(p) + 2) + com
        elif not flag:
            assert com and com[0] == 0
            flag = 1
            c = [1] * (len(c) + len(p) + 3)
            p = com[1:]
        else:
            yield False
            return
        com, need = [], 2
        yield layout(flag, c, p, fuel)
    yield True


def check_query(flag, counter, program, fuel):
    expected = reference(flag, counter, program, fuel)
    tape, h = layout(flag, counter, program, fuel)
    beep = False
    for i, q, s, x in simulate(tape, h, 'Xs', 2_000_000):
        if q == 'Xs' and i:
            target, pos = next(expected)
            assert x == pos and ones(tape) == ones(target)
        beep |= q == m26.BEEP
        if q == 'Ff4' and s == 0:
            n = 5 + len(counter) + len(program) + fuel
            assert x == (0 if beep else -2)
            assert ones(tape) == set(range(x + 1, x + 2 * n, 2))
            assert list(expected) == [beep]
            return i, beep


def check_blank():
    tape = {}
    budget = 0
    for i, q, s, x in simulate(tape, 0, m26.START, 2_000_000):
        if q == 'Wv' and i >= 42:
            assert ones(tape) == {x - 1, x} | set(range(x + 2, x + 2 * (budget + 6), 2))
            if budget == 52:
                return i
            budget += 2


if __name__ == '__main__':
    print("Blank tape through budget 52:", check_blank(), "steps")
    rng = Random(1)
    cases = [(0, [1, 1, 0], [], g) for g in range(35)]
    for _ in range(200):
        flag = rng.randrange(2)
        c = rng.choices([0, 1], k=rng.randrange(6))
        p = rng.choices([0, 1], k=rng.randrange(9))
        if not flag and not any(p):
            p.append(1)
        cases.append((flag, c, p, rng.randrange(45)))
    results = [check_query(*case) for case in cases]
    print(len(results), "rounds checked,", sum(b for _, b in results), "beeping")
