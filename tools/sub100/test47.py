"""Compare the 47-state table with the countdown and queue operations."""
from collections import deque
from random import Random

import m47
from guest50 import Checks, ones


def cost(value, width, limit):
    """Count appends through the first empty queue, or return None on timeout."""
    if not value:
        return 0  # The all-ones physical program executes a synthetic delete.
    raw = f'{value:0{width}b}'.translate(str.maketrans('01', '10'))
    i = raw.index('0') + 1
    program = raw[i:] + raw[:i]
    data = deque([1])
    used = 0
    while True:
        for command in program:
            if command == '0':
                data.popleft()
                if not data:
                    return used
            elif data[0]:
                if used == limit:
                    return None
                tail = list(data)[1:]
                data = deque([1] + [1 - x for x in tail] + [len(tail) % 2])
                used += 1


def advance(case):
    """Return the next layout and number of intervening beeps."""
    phase, counter, width, value, fuel = case
    if value:
        if (width, value, fuel) == (2, 3, 2):
            return (phase, counter, 5, 24, 1), 1
        used = 0 if fuel == 1 else cost(value-1, width, fuel-2)
        if used is None:
            return (phase, counter, width+1, value-1, fuel), 0
        return (phase, counter, width+used+2, value-1, max(1, fuel-used-2)), int(fuel <= used+2)
    if counter:
        return (phase, counter-1, width+1, 2**(width+1)-1, fuel), 0
    if phase < 2:
        return (phase+1, width, 1, 0, max(1, fuel-2)), int(fuel <= 2)
    return None, 0


class ThreePass(Checks):
    @staticmethod
    def layout(b, phase, counter, width, value, fuel):
        marker = ('111100', '11110000', '1111001000')[phase]
        header = '00' + marker + '10' * counter + '01'
        program = ''.join('1' + '10'[value >> i & 1] for i in range(width))
        tail = '00' + ('11' if fuel > 1 else '10') + '01' * (fuel-2)
        return ones(header + program + tail, b), b + len(header)

    def match(self, tape, steps, b, case, count=1):
        beeps = 0
        for _ in range(count):
            point, expected_beeps = advance(case)
            if point is None:
                k = case[2] + case[4] + 2
                expected, head = ones('0011010000' + '01'*k, b), b+9
                state = 'AG'
            else:
                expected, head = self.layout(b, *point)
                state = 'O'
            seen = 0
            for i, q, _, h in steps:
                if q == self.m.BEEP:
                    seen += 1
                if q == state and h == head and tape == expected:
                    assert seen == expected_beeps, (case, i, seen)
                    beeps += seen
                    break
            case = point
            if not case:
                break
        return i, beeps, case

    def prepared(self, case, count=1):
        tape, head = self.layout(0, *case)
        steps = self.simulate(tape, head, 'O', 100_000_000)
        next(steps)
        return self.match(tape, steps, 0, case, count)

    def blank(self, count=522):
        tape = set()
        steps = self.simulate(tape, 0, self.m.START, 100_000_000)
        case = 0, 1, 1, 0, 1
        for _ in range(85):
            i, q, _, h = next(steps)
        assert (i, q) == (84, 'O') and (tape, h) == self.layout(-6, *case)
        i, n, end = self.match(tape, steps, -6, case, count)
        assert end == (1, 5, 1032, 2**1032-1, 1)
        print('blank steps', i, 'placements after startup', count,
              'beeps after startup', n, 'next width', end[2])

    def writers(self):
        for g in range(2, 130):
            tape = ones('0000' + '01' * (g+12), 0)
            steps = self.simulate(tape, 3, 'AG', 100_000)
            for _ in range(84):
                i, q, _, h = next(steps)
                assert q != self.m.BEEP
            case = 0, 0, 2, 3, g+7
            assert q == 'O' and (tape, h) == self.layout(0, *case)
            _, n, end = self.match(tape, steps, 0, case, 5)
            assert not n and end == (1, 7, 2, 3, g)
        print('writers through initial countdown', 128)

    def run(self):
        self.writers()
        src = [(b, (n+v+f) % 6, n, v, f)
               for n in range(1, 9) for v in range(1 << n)
               if v < 1 << (n-1) or v == 2**n-1
               for f in range(1, 20) for b in range(3)]
        src += [(b, 0, n, 0, f)
                for n in range(1, 10) for f in range(1, 20) for b in range(3)]
        rng = Random(427)
        for _ in range(2000):
            n = rng.randrange(3, 18)
            src.append((rng.randrange(3), rng.randrange(8), n,
                        rng.randrange(1 << (n-1)), rng.randrange(1, 60)))
        results = [self.prepared(c) for c in src]
        print('placements', len(results), 'steps', sum(i for i, _, _ in results),
              'beeps', sum(n for _, n, _ in results))
        results = [self.prepared((2, 0, n, v, f), v+30) for n in range(2, 7)
                   for v in (0, 1, (1 << (n-1))-1, (1 << n)-1) for f in range(1, 33)]
        assert all(case is None for _, _, case in results)
        print('complete final queries', len(results), 'steps', sum(i for i, _, _ in results),
              'beeps', sum(n for _, n, _ in results))
        self.blank()


if __name__ == '__main__':
    ThreePass(m47, 47, 'AR', '', None, None, 12).run()
