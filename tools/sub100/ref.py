"""Reference semantics for the sub100 design (v1). Design by Claude under Alon Yuval's direction.

Guest: BCT program = code bits with leading zeros (left, MSB) stripped, read right to left,
cyclically. Command 0: delete front data bit. Command 1x: if front is 1 append x; a lone 1
(last bit of the cycle) acts as 1 with x = DEFAULT_X. Data starts as [1]. Halt when empty.
Usage = 1 + #appends (cells of the space budget). Zero code: no run (skipped).
"""
from collections import deque

DEFAULT_X = 1


def run(code, budget):
    """Return usage if the run halts within `budget` cells, else None."""
    i0 = next((i for i, b in enumerate(code) if b), None)
    if i0 is None or budget < 1:
        return None
    prog = code[i0:][::-1]          # reading order
    D = deque([1]); used = 1
    while True:
        j = 0
        while j < len(prog):
            c = prog[j]; j += 1
            if c == 0:
                D.popleft()
                if not D:
                    return used
            else:
                if j < len(prog):
                    x = prog[j]; j += 1
                else:
                    x = DEFAULT_X
                if D[0] == 1:
                    if used == budget:
                        return None
                    D.append(x); used += 1


def query(P, gap, beeps):
    """Run all codes from P (all ones) down to 0. Returns (acc, gap)."""
    x = len(P); acc = 0
    for v in range((1 << x) - 1, -1, -1):
        code = [(v >> (x - 1 - i)) & 1 for i in range(x)]
        u = run(code, gap)
        if u is not None:
            acc += u; gap -= u
            if gap == 0:
                beeps.append(True)
    return acc, gap


def round_(t, x0=1, c1=3, maxq=None):
    """One round with gap t. Pass 1: c1 queries; pass 2: X1 queries. Returns (beeps, xs)."""
    beeps = []; x = x0; gap = t; xs = [x]
    for p in range(2):
        n = c1 if p == 0 else x
        for _ in range(n):
            if maxq is not None and len(xs) > maxq:
                return beeps, xs
            acc, gap = query([1] * x, gap, beeps)
            x += acc; xs.append(x)
    return beeps, xs


if __name__ == '__main__':
    for x in range(1, 7):
        tot = 0; halting = 0
        for v in range(1 << x):
            code = [(v >> (x - 1 - i)) & 1 for i in range(x)]
            u = run(code, 10 ** 4)
            if u is not None:
                tot += u; halting += 1
        print('x', x, 'Gamma', tot, 'halting', halting, 'of', 1 << x)
