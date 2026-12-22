"""Reference semantics and concrete lockstep checks for the shared program track."""
from collections import deque
from pathlib import Path
from random import Random

from exportm import parse

MACHINE = Path(__file__).resolve().parents[2] / 'machine'


def guest(value, width, fuel):
    """Execute the cyclic word after the first zero of the complemented value."""
    raw = f'{value:0{width}b}'.translate(str.maketrans('01', '10')) + '0'
    split = raw.index('0') + 1
    program = raw[split:] + raw[:split]
    data = deque([1])
    used = 0
    while True:
        for command in program:
            if command == '0':
                data.popleft()
                if not data:
                    return used
            elif data[0]:
                if used == fuel:
                    return None
                tail = list(data)[1:]
                data = deque([1] + [1 - x for x in tail] + [len(tail) % 2])
                used += 1


def reference(flag, counter, width, value, fuel):
    """Yield all placements in a round, then the outcome and reset size."""
    while True:
        assert 0 <= value < 2 ** width and fuel >= 1
        yield flag, counter, width, value, fuel
        if value:
            if fuel == 1:
                yield True, counter + width + fuel + 8
                return
            value -= 1
            used = guest(value, width, fuel - 2)
            if used is None:
                width += 1
            else:
                width += used + 2
                fuel -= used + 2
                if not fuel:
                    yield True, counter + width + 7
                    return
        elif counter:
            counter -= 1
            width += 1
            value = 2 ** width - 1
        elif not flag:
            flag, counter, width = 1, width, 0
        else:
            yield False, width + fuel + 5
            return


def ones(bits, b):
    return {b + i for i, bit in enumerate(bits) if bit == '1'}


class Checks:
    def __init__(self, machine, n, beep, prefix, startup, writer, offset):
        if not __debug__:
            raise RuntimeError("Run these checks without Python optimization")
        self.m = machine
        self.prefix = prefix
        self.startup = startup  # steps, b, initial budget
        self.writer = writer    # steps, shift in b
        self.offset = offset    # K(g + offset) encodes starting budget g
        self.table = parse((MACHINE / f'bbb{n}.txt').read_text())
        self.labels = {q: state for line in (MACHINE / f'bbb{n}.names').read_text().splitlines()
                       for state, q in [line.split()]}
        assert self.labels[machine.START] == 'A' and self.labels[machine.BEEP] == beep
        assert len(self.table) == len(self.labels) == len(machine.M) == n
        for q, row in machine.M.items():
            for bit in (0, 1):
                w, move, target = row[bit]
                assert self.table[self.labels[q]][bit] == (w, move, self.labels[target])

    def layout(self, b, flag, counter, width, value, fuel):
        header = self.prefix + '1' + str(flag) + '11' + '10' * counter + '0110'
        program = ''.join('1' + '10'[value >> i & 1] for i in range(width))
        tail = '00' + ('11' if fuel > 1 else '10') + '01' * (fuel - 2)
        return ones(header + program + tail, b), b + len(header)

    def simulate(self, tape, h, q, limit):
        """Execute the public table and check every step against the symbolic one."""
        for i in range(limit):
            s = int(h in tape)
            yield i, q, s, h
            w, d, target = self.table[self.labels[q]][s]
            write, move, nxt = self.m.M[q][s]
            assert (w, d, target) == (write, move, self.labels[nxt])
            (tape.add if w else tape.discard)(h)
            h += d
            q = nxt
        raise AssertionError("simulation limit reached")

    @staticmethod
    def reset(b, k):
        return ones('0011' + '01' * (k-1), b)

    def round(self, steps, tape, b, case, once=False):
        beep = False
        for point in reference(*case):
            if len(point) == 2:
                outcome, k = point
                k += len(self.prefix) // 2
                expected, head = self.reset(b-4, k), b-3
            else:
                expected, head = self.layout(b, *point)
            for i, q, s, h in steps:
                beep |= q == self.m.BEEP
                if q == 'AG' and not s:
                    assert len(point) == 2 and h == head and tape == expected, (case, point, i, h)
                    assert beep == outcome
                    return i, beep, k
                # During carries O can cross the *next* header position prematurely.
                if q == 'O' and h == head and len(point) == 5 and tape == expected:
                    assert not beep and tape == expected, (case, point, i, h)
                    if once and i:
                        return i, beep, None
                    break

    def prepared(self, case, once=False):
        tape, h = self.layout(0, *case)
        return self.round(self.simulate(tape, h, 'O', 100_000_000), tape, 0, case, once)

    def blank(self, count):
        tape = set()
        steps = self.simulate(tape, 0, self.m.START, 100_000_000)
        time, b, budget = self.startup
        for _ in range(time + 1):
            i, q, s, h = next(steps)
        assert (i, q, s, h) == (time, 'AG', 0, b+1)
        for _ in range(count):
            assert tape == self.reset(b, budget+self.offset)
            b -= self.writer[1]
            for _ in range(self.writer[0]-1):
                _, q, _, _ = next(steps)
                assert q != self.m.BEEP
            case = (0, 4, 0, 0, budget)
            time, beep, k = self.round(steps, tape, b, case)
            b -= 4
            print(f'budget {budget}, beep {beep}, step {time}, next budget {k-self.offset}')
            budget = k-self.offset

    def run(self, rounds=7):
        self.blank(rounds)
        rng = Random(427)
        starts = [(flag, (n+v+f) % 6, n, v, f)
                  for n in range(9) for v in range(1 << n)
                  if (n >= 2 and v < 1 << (n-1)) or (n != 2 and v == 2**n-1)
                  for f in range(1, 20) for flag in (0, 1)]
        for _ in range(2000):
            n = rng.randrange(3, 18)
            starts.append((rng.randrange(2), rng.randrange(8), n,
                           rng.randrange(1 << (n-1)), rng.randrange(1, 60)))
        print('placements', len(starts), 'steps', sum(self.prepared(c, True)[0] for c in starts))
        cases = [(0, 4, 0, 0, f) for f in range(1, 101)]
        cases += [(1, 0, n, v, f) for n in range(3, 7)
                  for v in (0, 1, (1 << (n-1))-1, (1 << n)-1) for f in range(1, 61)]
        results = [self.prepared(c) for c in cases]
        print('rounds', len(results), 'steps', sum(i for i, _, _ in results),
              'beeping', sum(b for _, b, _ in results))
