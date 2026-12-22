"""Simulate the zero-seed continuation, including every beep after exhaustion."""
from random import Random

import m46
from guest50 import Checks, guest


def advance(case):
    """Return the next layout and the number of beeps on the way to it."""
    flag, counter, width, value, fuel = case
    if value:
        used = 0 if fuel == 1 else guest(value-1, width, fuel-2)
        if used is None:
            return (flag, counter, width+1, value-1, fuel), 0
        beep = int(used + 2 >= fuel)
        return (flag, counter, width + used + 2 - beep, value-1, max(1, fuel-used-2)), beep
    if counter:
        return (flag, counter-1, width+1, 2**(width+1)-1, fuel), 0
    if not flag:
        return (1, width, 0, 0, fuel), 0
    return None, 0


class Continued(Checks):
    def match(self, tape, steps, b, case, count=1):
        """Compare every placement through a given number of steps of the model."""
        beeps = 0
        for _ in range(count):
            point, expected_beeps = advance(case)
            if point is None:
                k = case[2] + case[4] + 7
                expected, head = self.reset(b-4, k), b-3
            else:
                expected, head = self.layout(b, *point)
            seen = 0
            for i, q, s, h in steps:
                if q == self.m.BEEP:
                    seen += 1
                    assert h - (b+1) >= point[1] + point[2] + 1 and b+1 in tape
                if q == 'AG' and not s:
                    assert point is None and h == head and tape == expected and seen == 0
                    return i, beeps, None
                # Ignore intermediate O visits during the carry.
                if q == 'O' and point is not None and h == head and tape == expected:
                    assert seen == expected_beeps, (case, i, seen)
                    beeps += seen
                    break
            case = point
        return i, beeps, case

    def prepared(self, case, count=1):
        tape, h = self.layout(0, *case)
        steps = self.simulate(tape, h, 'O', 100_000_000)
        next(steps)
        return self.match(tape, steps, 0, case, count)

    def blank(self, count=2059):
        tape = set()
        steps = self.simulate(tape, 0, self.m.START, 100_000_000)
        time, b, fuel = self.startup
        for _ in range(time+1):
            i, q, s, h = next(steps)
        case = 0, 4, 0, 0, fuel
        assert (i, q) == (time, 'O') and (tape, h) == self.layout(b, *case)
        i, n, end = self.match(tape, steps, b, case, count)
        assert end == (0, 0, 2059, 2**2059-1, 1)
        print('blank steps', i, 'placements after startup', count,
              'beeps after startup', n, 'next width', end[2])

    def writers(self):
        for g in range(2, 130):
            tape = self.reset(0, g+self.offset)
            steps = self.simulate(tape, 1, 'AG', self.writer[0]+1)
            for _ in range(self.writer[0]+1):
                i, q, s, h = next(steps)
                assert q != self.m.BEEP
            assert q == 'O' and (tape, h) == self.layout(-self.writer[1], 0, 4, 0, 0, g)
        print('writers', 128, 'steps each', self.writer[0])

    def run(self):
        self.blank()
        self.writers()
        src = [(b, (n+v+f) % 6, n, v, f)
               for n in range(9) for v in range(1 << n)
               if (n >= 2 and v < 1 << (n-1)) or (n != 2 and v == 2**n-1)
               for f in range(1, 20) for b in (0, 1)]
        rng = Random(427)
        for _ in range(2000):
            n = rng.randrange(3, 18)
            src.append((rng.randrange(2), rng.randrange(8), n,
                        rng.randrange(1 << (n-1)), rng.randrange(1, 60)))
        results = [self.prepared(c) for c in src]
        print('placements', len(results), 'steps', sum(i for i, _, _ in results),
              'beeps', sum(b for _, b, _ in results))
        results = [self.prepared((1, 0, n, v, f), v+1) for n in range(3, 7)
                   for v in (0, 1, (1 << (n-1))-1, (1 << n)-1) for f in range(1, 33)]
        assert all(case is None for _, _, case in results)
        print('complete final queries', len(results), 'steps', sum(i for i, _, _ in results),
              'beeps', sum(b for _, b, _ in results))


if __name__ == '__main__':
    Continued(m46, 48, 'AU', '0111', (438, -16, 1), (235, 4), 7).run()
