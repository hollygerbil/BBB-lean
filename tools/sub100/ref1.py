"""Reference model v1 (sub100). Design by Claude under Alon Yuval's direction.

Code u (list of bits, index 0 = left = LSB). Program = u with leading (left) zeros stripped,
then a final 0 (the permanent bit Z); read left to right, cyclically. 0 = delete front;
1x = append x if front is 1. Data starts [1]. Usage = 2 + #appends (pre-dead + first cell).
Enumeration: decrement u (LSB left) before each run, starting from all ones; the all-zero code
is skipped; decrementing zero underflows (query end; u back to all ones).
Query end: u := u + [1, 1] + [1]*acc (old Z, old S, acc). C-dec: if C > 0: C -= 1, else pass end:
markers -= 1; if markers > 0: C := len(u) - 4, u := [1, 1] (rename) else round end.
Placement before every run needs 2 gap pairs, else: beep and round end.
"""
from collections import deque


def run(u, budget):
    """usage if halts with usage <= budget, else None (exhausted). Assumes u has a 1."""
    i0 = u.index(1)
    prog = u[i0:] + [0]
    D = deque([1]); used = 2
    if used > budget:
        return None
    while True:
        j = 0
        while j < len(prog):
            c = prog[j]; j += 1
            if c == 0:
                D.popleft()
                if not D:
                    return used
            else:
                x = prog[j]; j += 1
                if D[0] == 1:
                    if used == budget:
                        return None
                    D.append(x); used += 1


def dec(u):
    u = u[:]
    for i in range(len(u)):
        if u[i] == 0:
            u[i] = 1
        else:
            u[i] = 0
            return u, False
    return u, True


def round_(g, K=3, x0=2, ev=None, maxq=10 ** 9):
    """Round with g gap pairs. Returns list of events."""
    ev = [] if ev is None else ev
    u = [1] * x0; C = 0; mk = K; acc = 0; nq = 0
    while True:
        # PLACE
        if g < 2:
            ev.append(('beep',)); ev.append(('end',)); return ev
        u, under = dec(u)
        if under:
            # merge (placement's 2 pairs become Z, S)
            g -= 2
            u = u + [1, 1] + [1] * acc; acc = 0
            ev.append(('merge', len(u)))
            nq += 1
            if nq >= maxq:
                return ev
            if C > 0:
                C -= 1
            else:
                mk -= 1
                if mk == 0:
                    ev.append(('end',)); return ev
                C = len(u) - 4; u = [1, 1]
                ev.append(('rename', C))
            continue
        if not any(u):
            continue
        r = run(u, g)
        if r is None:
            ev.append(('rb',))
        else:
            acc += r; g -= r
            ev.append(('commit', r))


if __name__ == '__main__':
    import sys
    for g in range(0, 40):
        e = round_(g, maxq=6)
        print(g, [x for x in e if x[0] != 'rb'][:12])
