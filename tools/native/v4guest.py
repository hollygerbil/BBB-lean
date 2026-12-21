"""Native backend v4: guest microstep as a 2-symbol TM (prototype, not proved).

Written by Claude (Anthropic) under Alon Yuval's direction. See notes/native-backend-v4.md.

Pair encoding: B = 00 (blank / separator), G = 01 (consumed), L0 = 10, L1 = 11.
Tape: B [fuel: G^s L1^(t-s)] B [A: G^consumed, live bits of m (low first), width W] B
      [D: G^popped, mode pair, queue...] B...
The head starts each microstep at the first cell of the first fuel pair.
Exits (handled by the caller in this test): RUNOVER (fuel exhausted), EVENT (halt event),
WRAP (A must be recopied from m, then return), and the microstep returns to 'T' by itself.
Semantics checked against refRun3 (tools/Nodes.lean), re-implemented as ref_events below.
"""
import sys
from collections import deque

R, L = 1, -1
M = {}  # state -> {sym: (write, move, next)}


def st(name, on0, on1):
    M[name] = {0: on0, 1: on1}


# Layout v2: B [fuel: L1^(t-s) G^s] B [A] B [D] B. The tick happens at the end of the return walk.
# Microstep entry: 'Tk' on the second cell of the just-ticked fuel pair.
st('Tk', (1, R, 'F'), (1, R, 'F'))
st('F', (0, R, 'Fs'), (0, R, 'Fs'))           # right of the tick: only G, then B
st('Fs', (0, R, 'AW'), (1, R, 'F'))
# --- A: skip consumed G, read token f (consume it); B = A exhausted: token "0 0"
st('AW', (0, R, 'AWg'), (0, R, 'AWv'))
st('AWg', (0, R, 'DW0'), (1, R, 'AW'))
st('AWv', (1, R, 'C'), (1, R, 'E'))
st('C', (0, R, 'Cb'), (0, R, 'Cv'))
st('Cb', (0, R, 'DW0'), (0, R, 'DW0'))
st('Cv', (1, R, 'W0'), (1, R, 'W1'))
for c in (0, 1):
    st(f'W{c}', (0, R, f'Wb{c}'), (1, R, f'Wx{c}'))
    st(f'Wx{c}', (0, R, f'W{c}'), (1, R, f'W{c}'))
    st(f'Wb{c}', (0, R, f'DW{c}'), (0, R, f'DW{c}'))
    st(f'DW{c}', (0, R, f'DG{c}'), (1, R, f'DM{c}'))
    st(f'DG{c}', (0, L, 'RSx'), (1, R, f'DW{c}'))
    st(f'DM{c}', (0, L, 'RSx'), (1, R, f'AP{c}'))
    st(f'AP{c}', (1, R, f'APw{c}'), (1, R, f'APs{c}'))
    st(f'APs{c}', (0, R, f'AP{c}'), (1, R, f'AP{c}'))
    st(f'APw{c}', (c, L, 'RSx'), (c, L, 'RSx'))
# --- END: walk over the rest of A, pop (single copy), wrap flag decided on the way back
st('E', (0, R, 'Eb'), (1, R, 'Ev'))
st('Ev', (0, R, 'E'), (1, R, 'E'))
st('Eb', (0, R, 'P'), (0, R, 'P'))
st('P', (0, R, 'PG'), (0, R, 'PM'))
st('PG', (0, R, 'EVENT'), (1, R, 'P'))
st('PM', (1, R, 'PN'), (1, R, 'PN'))
st('PN', (0, R, 'EVENT'), (1, L, 'RZ0'))
# return with pending wrap check: D zone left of the erased mode pair = G^* then B
st('RZ0', (0, L, 'RZ1x'), (1, L, 'RZ0x'))      # second cell: 1 = G, 0 = B
st('RZ0x', (0, L, 'RZ0'), (1, L, 'RZ0'))
st('RZ1x', (0, L, 'RZ1'), (0, L, 'RZ1'))       # first cell of the A/D separator B
st('RZ1', (0, L, 'RZF'), (1, L, 'RZX'))        # A zone, no 1 seen yet (second cell)
st('RZX', (0, L, 'WRAP'), (1, L, 'RS1'))       # G: rest all zero -> wrap; L1: seen a 1
st('RZF', (0, L, 'WRAP'), (1, L, 'RZ1'))       # B: rest all zero; L0: continue
# --- plain return: 'RSx' on a first cell -> step to the previous second cell
st('RSx', (0, L, 'RS0'), (1, L, 'RS0'))
for k in (0, 1):
    st(f'RS{k}', (0, L, f'RF{k}'), (1, L, f'RX{k}'))
    st(f'RX{k}', (0, L, f'RS{k}'), (1, L, f'RS{k}'))
    st(f'RF{k}', (0, L, f'RS{k+1}'), (1, L, f'RS{k}'))
# fuel zone: second cells L1 = G = 1, B = 0
st('RS2', (0, L, 'RUNOVER'), (1, L, 'RT'))
st('RT', (0, L, 'RS2'), (0, R, 'Tk'))          # L1: tick (first cell := 0), start the microstep

EXITS = {'RUNOVER', 'EVENT', 'WRAP'}


def bits(m):
    out = []
    while m:
        out.append(m & 1)
        m >>= 1
    return out


def ref_events(m, t):
    A = deque(bits(m)); D = deque(); b = 1; ev = []; halted = False
    for cnt in range(1, t + 1):
        f = A.popleft() if A else 0
        if f:
            if halted:
                ev.append(cnt)
            elif not D:
                ev.append(cnt); halted = True
            else:
                b = D.popleft()
                if not any(A):
                    A = deque(bits(m))
        else:
            c = A.popleft() if A else 0
            if b and not halted:
                D.append(c)
    return ev


PAIR = {'B': (0, 0), 'G': (0, 1), 'L0': (1, 0), 'L1': (1, 1)}


def run_native(m, t, W):
    syms = ['B'] + ['L1'] * t + ['B'] + [('L1' if x else 'L0') for x in bits(m) + [0] * (W - len(bits(m)))] \
        + ['B'] + ['L1']
    tape = {}
    for i, s in enumerate(syms):
        tape[2 * i], tape[2 * i + 1] = PAIR[s]
    a0 = 2 * (t + 2)  # first cell of A
    head, q, ticks, ev = a0 - 3, 'RS2', 0, []   # second cell of the last fuel pair
    for _ in range(10 ** 7):
        if q == 'T' and head == 2 and _ > 0:
            pass
        if q in EXITS:
            if q == 'RUNOVER':
                return ev
            if q == 'EVENT':
                ev.append(sum(1 for i in range(1, t + 1) if tape[2 * i] == 0))
            if q == 'WRAP':
                for j, x in enumerate(bits(m) + [0] * (W - len(bits(m)))):
                    tape[a0 + 2 * j], tape[a0 + 2 * j + 1] = (1, x)
            head, q = a0 - 3, 'RS2'
            continue
        s = tape.get(head, 0)
        w, mv, nq = M[q][s]
        tape[head] = w
        head += mv
        q = nq
    raise RuntimeError('no RUNOVER')


if __name__ == '__main__':
    bad = 0
    for x in range(0, 4):
        W = 2 ** x
        for m in range(2 ** W):
            for t in range(0, 14):
                if run_native(m, t, W) != ref_events(m, t):
                    bad += 1
                    if bad < 5:
                        print('mismatch', m, t, W, run_native(m, t, W), ref_events(m, t))
    print('states', len(M), 'mismatches', bad)
