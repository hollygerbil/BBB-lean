"""Simulate bbb53.txt in lockstep with m42 and compare with an abstract round."""
from collections import deque
from pathlib import Path
from random import Random

import m42
from exportm import parse

MACHINE = Path(__file__).resolve().parents[2] / 'machine'
table = parse((MACHINE / 'bbb53.txt').read_text())
labels = {q: name for line in (MACHINE / 'bbb53.names').read_text().splitlines()
          for name, group in [line.split()] for q in group.split('|')}
if not __debug__:
    raise RuntimeError("Run these checks without Python optimization")
assert len(table) == 53 and labels[m42.START] == 'A' and labels[m42.BEEP] == 'U'

# Include transitions missed by the finite traces, including the three
# symbolic names of the shared state AC in the unmerged machine.
assert set(m42.M) == set(labels) and set(table) == set(labels.values())
for state, row in m42.M.items():
    for bit in (0, 1):
        write, move, target = row[bit]
        assert table[labels[state]][bit] == (write, move, labels[target])


def simulate(tape, h, q, limit):
    for i in range(limit):
        s = tape.get(h, 0)
        yield i, q, s, h
        w, d, nxt = m42.M[q][s]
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
        beep |= q == m42.BEEP
        if q == 'Ff4' and s == 0:
            pairs = len(ones(tape)) - 1
            check_reset(tape, x, pairs)
            assert list(expected) == [(beep, x, pairs)]
            return i, beep


def check_blank():
    """Compare blank startup, writer, and first placement with the round model."""
    tape = {}
    for i, q, s, x in simulate(tape, 0, m42.START, 2586):
        if i == 1795:
            assert q == 'Ff4' and not s and x == -27
            check_reset(tape, x, 27)
        if i >= 1795:
            assert q != m42.BEEP
        if i == 2585:
            initial, h = layout(0, [1] * 7, [1] * 16, 3)
            assert q == 'PlRv' and (x + 32, {k + 32 for k in ones(tape)}) == (h + 2, ones(initial))
            return i


def long_round():
    """Compile the table as C control flow to check a billion individual steps."""
    from subprocess import run
    from tempfile import TemporaryDirectory

    # 16,383 programs start with two ones, so the second append overflows.
    # The next one starts with 10 and consumes the three remaining pairs.
    assert list(reference(0, [1] * 7, [1] * 16, 3)) == [(True, -1, 16415)]
    code = [r"""
#include <assert.h>
#include <stdio.h>

static unsigned char a[65536];

int main(void) {
    unsigned char *t = a + 80;
    int h = 0, r = 0;
    long long i = 0, beeps = 0;
    goto A;
"""]
    for q, row in table.items():
        code.append(f"{q}:")
        if q == labels["Ff4"]:
            code.append(r"""
    if (i > 2585 && !t[h]) {
        assert(h == -33 && r == 16385 && beeps == 16387);
        for (int j = -80; j < 65456; ++j)
            assert(t[j] == (j == h+1 || (j >= h+2 && j <= h+32830 && (j-h)%2 == 0)));
        assert(i == 1077022205LL);
        printf("Blank to budget 16391 in %lld steps with 16383 rollbacks.\n", i);
        return 0;
    }""")
        if q == labels[m42.BEEP]:
            code.append("if (i >= 1795) ++beeps;")
        if q == labels["PlRv"]:
            code.append(r"""
    if (i >= 2585 && !beeps) {
        int halt = r == 16384;
        assert(r <= 16384 && h == 23 + 2*r + 4*halt);
        for (int j = -80; j < -30; ++j) assert(!t[j]);
        for (int j = -30; j < -14; ++j) assert(t[j]);
        for (int j = 0; j < 16; ++j) {
            assert(t[2*j-14] == (r > 0 && !halt && j >= 15));
            assert(t[2*j-13] == ((65535-r) >> j & 1));
        }
        assert(t[18] == (r > 0 && !halt) && !t[19] && t[20] && t[21]);
        int end = halt ? h-2 : h+4;
        for (int j = 22; j <= end; ++j) assert(t[j] == ((j & 1) && !(halt && j == h-6)));
        for (int j = end+1; j < 65456; ++j) assert(!t[j]);
        ++r;
    }""")
        code.append("++i; assert(i <= 1077022205LL && h >= -80 && h < 65456);")
        for bit, (w, d, target) in enumerate(row):
            branch = "if (!t[h])" if bit == 0 else "else"
            code.append(f"{branch} {{ t[h] = {w}; h += {d}; goto {target}; }}")
    code.append("}")
    with TemporaryDirectory() as tmp:
        executable = Path(tmp) / "check"
        run(["cc", "-x", "c", "-O3", "-", "-o", executable],
            input="\n".join(code), text=True, check=True)
        run([executable], check=True)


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
    import sys
    print("Blank to first placement of budget 3:", check_blank(), "steps", flush=True)
    if "--long" in sys.argv:
        long_round()
    results = [check_query(*case) for case in samples()]
    print(len(results), "rounds checked,", sum(b for _, b in results), "beeping,",
          sum(i for i, _ in results), "steps")
