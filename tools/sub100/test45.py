"""Lockstep checks of the 45-state machine against a queue and two counters."""
from random import Random

import m_45
from guest50 import Checks, ones
from test46 import cost


def advance(case):
    """Predict the displacement, new configuration, and beep count."""
    phase, counter, width, value, fuel = case
    if value:
        used = cost(value-1, width, fuel-2)
        if used is None:
            return 0, (phase, counter, width+1, value-1, fuel), 0
        new = (phase, counter, width+used+1, value-1, max(2, fuel-used-1))
        return 0, new, int(fuel == used+2)
    if counter:
        new = (phase, counter-1, width+1, 2**(width+1)-2, fuel)
        return 0, new, 0
    if not phase:
        assert width >= 2
        return -4, (1, width-2, 1, 1, max(2, fuel-1)), int(fuel == 2)
    assert width >= 3
    return -6, (0, 2, 6, 61, width+fuel+2), 0


class TwoPass(Checks):
    @staticmethod
    def layout(b, phase, counter, width, value, fuel):
        marker = ('', '01111100')[phase]
        header = marker + '11' * (counter+1) + '01'
        program = ''.join('1' + '01'[value >> i & 1] for i in range(width))
        assert fuel >= 2
        return ones(header + program + '0011' + '01' * (fuel-2), b), b + len(header)

    def match(self, tape, steps, b, case, count=1):
        beeps = 0
        for _ in range(count):
            delta, point, expected_beeps = advance(case)
            b += delta
            expected, head = self.layout(b, *point)
            seen = 0
            for i, q, _, h in steps:
                seen += q == self.m.BEEP
                if q == 'O' and h == head and tape == expected:
                    assert seen == expected_beeps, (case, i, seen)
                    beeps += seen
                    break
            if case[0] and not point[0]:
                return i, beeps, point
            case = point
        return i, beeps, case

    def prepared(self, case, count=1):
        tape, head = self.layout(0, *case)
        steps = self.simulate(tape, head, 'O', 100_000_000)
        next(steps)
        return self.match(tape, steps, 0, case, count)

    def blank(self, count=1000):
        tape = set()
        steps = self.simulate(tape, 0, self.m.START, 100_000_000)
        case = 0, 2, 4, 13, 5
        for _ in range(307):
            i, q, _, h = next(steps)
        assert (i, q) == (306, 'O') and (tape, h) == self.layout(-14, *case)
        i, n, end = self.match(tape, steps, -14, case, count)
        print('blank steps', i, 'moves since startup', count, 'beeps since startup', n, 'layout', end)

    def run(self):
        src = [(p, (n+v+f) % 6, n, v, f)
               for n in range(1, 9) for v in range(1 << n)
               for f in range(2, 27) for p in range(2)
               if v or (n+v+f) % 6 or n >= 2+p]
        src += [(p, 0, n, 0, f) for n in (37, 125, 521)
                for f in (2, 3, 4, 5, 63, 531) for p in range(2)]
        src += [(p, 0, n, 0, f)
                for n in range(3, 20) for f in range(2, 24) for p in range(2)]
        rng = Random(427)
        for _ in range(2000):
            n = rng.randrange(3, 18)
            src.append((rng.randrange(2), rng.randrange(8), n,
                        rng.randrange(1 << n), rng.randrange(2, 60)))
        results = []
        for c in src:
            try:
                results.append(self.prepared(c))
            except AssertionError:
                print('mismatch', c, advance(c))
                raise
        print('moves', len(results), 'steps', sum(i for i, _, _ in results),
              'beeps', sum(n for _, n, _ in results))
        results = [self.prepared((1, 0, n, v, f), v+2) for n in range(3, 8)
                   for v in (0, 1, (1 << (n-1))-1, (1 << n)-1) for f in range(2, 34)]
        assert all(case[:4] == (0, 2, 6, 61) for _, _, case in results)
        print('complete final queries', len(results), 'steps', sum(i for i, _, _ in results),
              'beeps', sum(n for _, n, _ in results))
        self.blank()


if __name__ == '__main__':
    TwoPass(m_45, 45, 'AO', '', None, None, 0).run()
