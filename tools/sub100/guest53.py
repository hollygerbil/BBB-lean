"""Compare every simulated guest command against an exact pair-tape model."""
from random import Random

from test53 import labels, table


def positions(bits):
    return {i for i, b in enumerate(bits) if b == "1"}


def live(data):
    # The front is unmasked. Every second value is complemented.
    return "".join(f"1{x ^ (i % 2)}" for i, x in enumerate(data))


def marked(p, i):
    # The high i+1 flags are marked, except at the extra delete where all are zero.
    cur = len(p) - i if i < len(p) else len(p) + 1
    return "".join(f"{int(j >= cur)}{x}" for j, x in enumerate(p + [0]))


def verify(table, p, com, fuel):
    prefix = "00" + "11" * 4
    records = "11" + "01" * com
    before = prefix + marked(p, len(p)) + records + "0011" + "01" * fuel
    tape = positions(before)
    head = len(prefix)
    state = labels['Df']
    j = p.index(1)
    p = [1] * j + [0] + p[j + 1:]
    commands = list(reversed(p)) + [0]
    queue = [1]
    pc = spent = used = cycles = count = 0
    stop = None
    for step in range(1_000_000):
        assert state != labels['Ff1']
        # At the left separator, B3v triggers a wrap instead of a command.
        if state == labels['B3v'] and head - 1 not in tape:
            assert stop is None
            count += 1
            front = prefix + marked(p, pc) + records
            expected = front + "00" + "01" * spent + live(queue) + "01" * (fuel - used)
            assert tape == positions(expected), (p, pc, queue)
            assert head == len(prefix) + 2 * ((len(p) - 1 - pc) % len(commands)) + 1
            if commands[pc] == 0:
                spent += 1
                queue = queue[1:]
                if not queue:
                    stop = "halt"
                    expected = front + "00" + "01" * spent + "01" * (fuel - used)
                    next_head = len(front) + 2 * (spent + 1) + 1
            elif queue[0]:
                if used == fuel:
                    stop = "rollback"
                    expected = front + "01" * (fuel + 3)
                    next_head = len(front) + 3
                else:
                    used += 1
                    tail = queue[1:]
                    queue = [1] + [1 - x for x in tail] + [len(tail) % 2]
            pc += 1
            if pc == len(commands):
                pc = 0
                cycles += 1
        if state == labels['PlRv']:
            assert stop is not None
            assert tape == positions(expected)
            assert head == next_head
            return step, count, cycles, int(stop == "rollback")
        write, direction, state = table[state][int(head in tape)]
        if write:
            tape.add(head)
        else:
            tape.discard(head)
        head += direction
    raise AssertionError("guest time limit exceeded")


def cases():
    rng = Random(481)
    for width in range(1, 9):
        for v in range(1, 2 ** width):
            p = [(v >> i) & 1 for i in range(width)]
            for fuel in (0, 1, 2, 5, 15):
                yield p, rng.randrange(17), fuel
    for _ in range(1000):
        p = rng.choices([0, 1], k=rng.randrange(1, 60))
        if not any(p):
            p[0] = 1
        yield p, rng.randrange(30), rng.randrange(45)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("checks require Python assertions")
    runs = [verify(table, *case) for case in cases()]
    steps, commands, cycles, rollbacks = map(sum, zip(*runs))
    print(f"{len(runs)} guests, {steps} steps, {commands} command checks, "
          f"{cycles} cycles, {rollbacks} rollbacks")
