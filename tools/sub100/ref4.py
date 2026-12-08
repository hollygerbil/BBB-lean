"""Reference v4 (sub100): unary query counter C, one rename (flag), Design by Claude under Alon
Yuval's direction. Same run/placement rules as ref3. Query end: C -= 1 (if C > 0) then merge;
C == 0 -> first time: rename (C := len(P) + 1 units, P := []), merge; second time: round end.
Merge: P := P + [1, 1] + ones(acc) (old Z and old S become 1-bits; u is all ones after underflow).
"""
from ref3 import run, dec


def round_(g, C0=4, P0=(), ev=None, maxev=10**6):
    ev = [] if ev is None else ev
    C = C0; flag = 0; P = list(P0); acc = 0; used = 0
    while True:
        if g - used < 2:
            ev.append(('beep',)); return ev
        if 1 in P:
            r = run(P[P.index(1):] + [0], g - used)
            if r is None:
                ev.append(('rb',))
            else:
                acc += r; used += r; ev.append(('commit', r))
        else:
            ev.append(('zero',))
        P, under = dec(P)
        if not under:
            continue
        if C > 0:
            C -= 1
        elif flag == 0:
            flag = 1; C = len(P) + 1; P = []; ev.append(('rename', C))
        else:
            ev.append(('end',)); return ev
        P = P + [1, 1] + [1] * acc; acc = 0; used += 2
        ev.append(('merge', len(P)))
        if len(ev) > maxev:
            ev.append(('cut',)); return ev


if __name__ == '__main__':
    import sys
    C0 = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    for g in range(0, 30):
        e = round_(g, C0=C0)
        print(g, e[-1], [x for x in e if x[0] in ('rename', 'merge')][:8])
