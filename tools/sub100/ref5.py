"""Reference model v5 "fuel" (sub100). Design by Claude under Alon Yuval's direction.

Mirrors tools/sub100/m5.py event by event. Round g starts with g fuel pairs.
u = P bits (LSB left). Program = bits after the first 1 of P, then Z (= 0). No 1 -> zero code.
Per code: PLACE (after a halt or at query start: RS + D = 2 fuel; after a rollback: D only,
RS is reused) -> DEC (u -= 1; underflow -> QUERY END) -> WRAP (zero code -> DEC again) -> RUN.
RUN: BCT, data [1]. An append needs one fuel pair; none left -> rollback (D + appended pairs
are refunded, RS stays). Halt (data empty) -> the run's pairs stay: RS (bit 0) + 1 + #appends
dead pairs (bits 1) are committed.
QUERY END (the unused placement becomes the new Z, S): C (LSB right) -= 1.
  no underflow: MERGE  P := ones(len(P)) + [1 (Z), 1 (S)] + committed bits
  first underflow: RENAME C := ones(len(C) + 1 + len(P) + 1), P := committed bits
  second underflow: END (quiet)
Events: ('halt', usage) ('rb',) ('zero',) ('merge', len P) ('rename', len C) ('end',) ('beep',)
"""
from collections import deque


def run(prog, fuel):
    """BCT run with `fuel` free pairs for appends. Returns #appends or None (exhausted)."""
    D = deque([1]); app = 0
    while True:
        j = 0
        while j < len(prog):
            c = prog[j]; j += 1
            if c == 0:
                D.popleft()
                if not D:
                    return app
            else:
                x = prog[j]; j += 1
                if D[0] == 1:
                    if app == fuel:
                        return None
                    D.append(x); app += 1


def dec(bits):
    """LSB-left binary decrement in place; returns True on underflow."""
    for i in range(len(bits)):
        if bits[i] == 0:
            bits[i] = 1
        else:
            bits[i] = 0
            return False
    return True


def round_(g, C0=(1, 1, 1), ev=None, maxev=10**6):
    ev = [] if ev is None else ev
    C = list(C0)[::-1]                  # store LSB first for dec
    flag = 0; P = []; committed = []; fuel = g
    need = 2                            # pairs needed by the next placement
    while True:
        if fuel < need:
            ev.append(('beep',)); return ev
        fuel -= need
        while True:                     # DEC / WRAP until a real code or a query end
            under = dec(P)
            if under:
                break
            if 1 in P:
                break
            ev.append(('zero',))
        if under:
            # query end: the unused placement (RS, D) becomes Z, S
            P = [1] * len(P)
            if dec(C):
                if flag:
                    ev.append(('end',)); return ev
                flag = 1
                C = [1] * (len(C) + 1 + len(P) + 1)
                P = committed; committed = []
                ev.append(('rename', len(C)))
            else:
                P = P + [1, 1] + committed; committed = []
                ev.append(('merge', len(P)))
            need = 2
            if len(ev) > maxev:
                ev.append(('cut',)); return ev
            continue
        k = P.index(1)
        prog = P[k + 1:] + [0]
        r = run(prog, fuel)
        if r is None:
            ev.append(('rb',)); need = 1
        else:
            fuel -= r
            committed += [0] + [1] * (1 + r)
            ev.append(('halt', 2 + r)); need = 2
        if len(ev) > maxev:
            ev.append(('cut',)); return ev


if __name__ == '__main__':
    for g in range(0, 40):
        e = round_(g)
        print(g, e[-1], [x for x in e if x[0] in ('rename', 'merge')][:6], len(e))
