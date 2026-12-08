"""Reference model v6 (sub100). Design by Claude under Alon Yuval's direction.

Mirrors tools/sub100/m6.py event by event. Round g starts with g fuel pairs.
P: code bits, LSB left. Per code:
  PLACE: need pairs (2 at query start / after a halt: RS + D; 0 net after a rollback: RS is
         reused and D is refunded then placed again, so it never fails).
         fuel < need -> BEEP, round ends.
  DEC P: first 1-bit at j -> P[:j] := 1, P[j] := 0, program = P[j+1:] + [0] (Z), RUN.
         no 1-bit -> QUERY END (the unused placement becomes the new Z, S).
  RUN: BCT, data [1]; an append needs a fuel pair; none left -> rollback;
       data empty -> halt: committed += [0] + [1]*(1 + appends) (RS + dead pairs), need = 2.
  Rollback: need = 0.
QUERY END: merged = ones(len P) + [1 (old Z), 1 (old S)] + committed.
  C (tape order, LSB right) -= 1.  No underflow: P := merged.
  First underflow (flag clear): flag := set, C := ones(len C) + [1 (old LB1)] + merged[:-1],
     P := []  (new LB1 = merged[-1]).
  Second underflow: round ends quietly (machine: reset with fuel + 1, no beep).
Events: ('halt', usage) ('rb',) ('merge', len P) ('rename', len C) ('end',) ('beep',)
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


def round_(g, C0=(1, 1, 1), ev=None, maxev=10**6, trace=None, state=None, snap=False):
    """state = (flag, C, P) at a query start (default: fresh round). snap: emit ('qs', ...)."""
    ev = [] if ev is None else ev
    C = list(C0); flag = 0; P = []; committed = []; fuel = g; need = 2
    if state is not None:
        flag, C, P = state[0], list(state[1]), list(state[2])
    if snap:
        ev.append(('qs', flag, tuple(C), tuple(P), fuel))
    while True:
        if fuel < need:
            ev.append(('beep',)); return ev
        fuel -= need
        if 1 in P:
            j = P.index(1)
            for i in range(j):
                P[i] = 1
            P[j] = 0
            prog = P[j + 1:] + [0]
            r = run(prog, fuel)
            if trace is not None:
                trace.append((tuple(P), j, r))
            if r is None:
                ev.append(('rb',)); need = 0     # D refunded and re-placed, RS reused
            else:
                fuel -= r
                committed += [0] + [1] * (1 + r)
                ev.append(('halt', 2 + r)); need = 2
        else:
            merged = [1] * len(P) + [1, 1] + committed; committed = []
            k = len(C) - 1
            while k >= 0 and C[k] == 0:
                C[k] = 1; k -= 1
            if k >= 0:
                C[k] = 0; P = merged
                ev.append(('merge', len(P)))
            elif not flag:
                flag = 1
                C = [1] * len(C) + [1] + merged[:-1]; P = []
                ev.append(('rename', len(C)))
            else:
                ev.append(('end',)); return ev
            need = 2
            if snap:
                ev.append(('qs', flag, tuple(C), tuple(P), fuel))
        if len(ev) > maxev:
            ev.append(('cut',)); return ev


def ideal(C0=(1, 1, 1), maxq=6):
    """Ideal chain (unbounded fuel) for the first maxq queries: lengths of P after each merge."""
    C = list(C0); P = []; lens = []
    for _ in range(maxq):
        committed = []
        while 1 in P:
            j = P.index(1)
            for i in range(j):
                P[i] = 1
            P[j] = 0
            r = run(P[j + 1:] + [0], 10**7)
            if r is not None:
                committed += [0] + [1] * (1 + r)
        P = [1] * len(P) + [1, 1] + committed
        lens.append(len(P))
    return lens


if __name__ == '__main__':
    for g in range(0, 30):
        e = round_(g)
        print(g, e[-1], [x for x in e if x[0] in ('rename', 'merge')][:6], len(e))
    print('ideal P lengths:', ideal(maxq=3))
