"""Embedding experiments (paper proof support for the small-v2 machine).

Layer 1: standard cyclic tag system (CTS) -> our guest code m (see notes/proof-plan-v2.md 1.6).

Our guest (CT8 semantics), on the bit stream A = bits of m (low first, then zeros):
  token "0 c" = symbol c, token "1" = end of appendant.
  start: D = [], b = 1 (the first appendant is appended: it is the initial data).
  microstep: read f; if f = 1: if D empty -> HALT (this microstep counts) else b := pop D, and
  if the rest of A is all zeros: A := bits m.  if f = 0: read c; if b: append c to D.

Standard CTS (Cook): appendants alpha_0..alpha_{p-1}, data w, pointer i = 0.
  step: if w empty -> halt; x := pop w; if x: append alpha_i; i := i+1 mod p.

Parity trick: encode a bit x as "x 0". Code appendants (length 2p cycle, beta_0 = data):
  beta_0 = enc(w), beta_{2i+1} = enc(alpha_i), beta_{2i+2} = empty (i < p-1),
  i.e. beta = [enc w, enc a0, (), enc a1, (), ..., enc a_{p-1}]  -> length 2p.
  Index 0 (enc w) is only ever reached by pad (0) bits after the start, so it is never re-appended.
"""
import random
from collections import deque


def bits(m):
    out = []
    while m:
        out.append(m & 1)
        m >>= 1
    return out


def guest_run(m, fuel):
    """Our guest. Returns (halt microstep or None, number of data pops)."""
    B = bits(m)
    A = deque(B)
    D = deque()
    b = 1
    pops = 0
    for cnt in range(1, fuel + 1):
        f = A.popleft() if A else 0
        if f:
            if not D:
                return cnt, pops
            b = D.popleft()
            pops += 1
            if not any(A):
                A = deque(B)
        else:
            c = A.popleft() if A else 0
            if b:
                D.append(c)
    return None, pops


def cts_run(apps, w, fuel):
    """Standard CTS. Returns number of steps until halt (empty data), or None."""
    D = deque(w)
    i = 0
    p = len(apps)
    for step in range(fuel):
        if not D:
            return step
        x = D.popleft()
        if x:
            D.extend(apps[i])
        i = (i + 1) % p
    return None


def enc(word):
    out = []
    for x in word:
        out += [x, 0]
    return out


def code_of(betas):
    """Appendant list -> code m (tokens low first)."""
    toks = []
    for beta in betas:
        for c in beta:
            toks += [0, c]
        toks.append(1)
    m = 0
    for k, t in enumerate(toks):
        m |= t << k
    return m, len(toks)


def cts_to_code(apps, w):
    betas = [enc(w)]
    for i, a in enumerate(apps):
        betas.append(enc(a))
        if i < len(apps) - 1:
            betas.append([])
    # cycle length must be even: [w, a0, (), a1, (), ..., a_{p-1}] has 2p entries
    assert len(betas) == 2 * len(apps)
    return code_of(betas)


def test_layer1(trials=3000, seed=1):
    rnd = random.Random(seed)
    bad = 0
    for _ in range(trials):
        p = rnd.randint(1, 5)
        apps = [[rnd.randint(0, 1) for _ in range(rnd.randint(0, 4))] for _ in range(p)]
        w = [rnd.randint(0, 1) for _ in range(rnd.randint(1, 6))]
        s = cts_run(apps, w, 20000)
        if s is None: continue
        m, L = cts_to_code(apps, w)
        g, pops = guest_run(m, 3000000)
        ok = (s is None and g is None) or (s is not None and g is not None and g >= s)
        # stronger: when the CTS halts, the guest halts and its data pops = 2 * CTS steps
        if s is not None and g is not None and pops != 2 * s:
            ok = False
        if not ok:
            bad += 1
            if bad < 5:
                print("MISMATCH", apps, w, s, g, pops)
    print("layer 1: trials", trials, "mismatches", bad)


# ---------------------------------------------------------------------------------------------
# Layer 2: 2-tag' -> standard CTS (Cook).
# 2-tag' semantics (exactly what the CTS does): word over {0..k-1}; step: if empty -> halt;
#   a := pop; append P[a]; if empty -> halt; pop (discard).  Steps counted per "pop a".
# CTS: symbol a -> one-hot block e(a) of length k; appendants [e(P[0]),...,e(P[k-1])] + k empty.

def tag2_run(P, w, fuel):
    D = deque(w)
    for step in range(fuel):
        if not D:
            return step
        a = D.popleft()
        D.extend(P[a])
        if not D:
            return step + 1
        D.popleft()
    return None


def onehot(a, k):
    return [1 if i == a else 0 for i in range(k)]


def enc_word(w, k):
    out = []
    for a in w:
        out += onehot(a, k)
    return out


def tag2_to_cts(P, w):
    k = len(P)
    apps = [enc_word(P[a], k) for a in range(k)] + [[] for _ in range(k)]
    return apps, enc_word(w, k)


def test_layer2(trials=3000, seed=2):
    rnd = random.Random(seed)
    bad = 0
    checked = 0
    for _ in range(trials):
        k = rnd.randint(1, 4)
        P = [[rnd.randrange(k) for _ in range(rnd.randint(0, 3))] for _ in range(k)]
        w = [rnd.randrange(k) for _ in range(rnd.randint(1, 6))]
        s = tag2_run(P, w, 3000)
        if s is None:
            continue
        apps, cw = tag2_to_cts(P, w)
        c = cts_run(apps, cw, 3000 * 4 * k + 100)
        checked += 1
        if c is None or c < s:
            bad += 1
            if bad < 5:
                print("MISMATCH L2", P, w, s, c)
    print("layer 2: halting cases checked", checked, "mismatches", bad)


def test_layers12(trials=1500, seed=3):
    rnd = random.Random(seed)
    bad = 0
    checked = 0
    for _ in range(trials):
        k = rnd.randint(1, 3)
        P = [[rnd.randrange(k) for _ in range(rnd.randint(0, 3))] for _ in range(k)]
        w = [rnd.randrange(k) for _ in range(rnd.randint(1, 5))]
        s = tag2_run(P, w, 300)
        if s is None:
            continue
        apps, cw = tag2_to_cts(P, w)
        m, L = cts_to_code(apps, cw)
        g, pops = guest_run(m, 3000000)
        checked += 1
        if g is None or g < s:
            bad += 1
            if bad < 5:
                print("MISMATCH L12", P, w, s, g)
    print("layers 1+2: halting cases checked", checked, "mismatches", bad)


# ---------------------------------------------------------------------------------------------
# Layer 3: TM -> 2-tag' (own Minsky-style design).
# TM: states 1..k, delta[(q,a)] = (w, d, q2) with d in {'R','L'}, q2 = 0 means halt.
# Config (q, h, L, R): h = head symbol, L/R = left/right tape as binary numbers, LSB next to head.
# Word for a config: units (s s): [H H] [a a]^L [M M] [b b]^R with symbols of family (q,h).
# One TM step = 3 rounds (passes). Round 1 halves the block that the head moves into (single
# symbols), doubles the other (+w); round 2 reads the halved block from offset 1 (floor) and the
# parity of the halved block decides the offset o of round 3: o = 0 <=> new head bit h' = 1.
# Round 2 emits units (X X') whose two symbols are read in round 3 by offset: unprimed (o=0, h'=1),
# primed (o=1, h'=0); round 3 emits the config units of (q2, h'), the primed header with a dummy
# 'z' in front so that the following round is aligned again. Halt family (q2 = 0): no productions.

def tm_to_tag(k, delta):
    syms = {}

    def S(*name):
        if name not in syms:
            syms[name] = len(syms)
        return syms[name]

    prods = {}

    def rule(lhs, rhs):
        prods[lhs] = rhs

    z = S('z')
    rule(z, [])

    def conf(q, h, kind):
        return S('C', q, h, kind)

    for q in range(0, k + 1):
        for h in (0, 1):
            for kind in 'HaMb':
                conf(q, h, kind)
    for h in (0, 1):
        for kind in 'HaMb':
            rule(conf(0, h, kind), [])           # halt family: empties the word
    for q in range(1, k + 1):
        for h in (0, 1):
            w, d, q2 = delta[(q, h)]
            H, a, M, b = (conf(q, h, x) for x in 'HaMb')
            r1 = {x: S('r1', q, h, x) for x in 'HaMb'}
            r2 = {x: (S('r2', q, h, x, 0), S('r2', q, h, x, 1)) for x in 'HaMb'}
            if d == 'R':
                rule(H, [r1['H'], r1['H']] + ([r1['a'], r1['a']] if w else []))
                rule(a, [r1['a']] * 4)
                rule(M, [r1['M']])
                rule(b, [r1['b']])
            else:
                rule(H, [r1['H']])
                rule(a, [r1['a']])
                rule(M, [r1['M'], r1['M']] + ([r1['b'], r1['b']] if w else []))
                rule(b, [r1['b']] * 4)
            for x in 'HaMb':
                rule(r1[x], [r2[x][0], r2[x][1]])
            for x in 'HaMb':
                tgt1 = conf(q2, 1, x)
                tgt0 = conf(q2, 0, x)
                rule(r2[x][0], [tgt1, tgt1])                       # o = 0: h' = 1
                rule(r2[x][1], ([z] if x == 'H' else []) + [tgt0, tgt0])   # o = 1: h' = 0
    P = [prods.get(i, []) for i in range(len(syms))]
    w0 = [conf(1, 0, 'H')] * 2 + [conf(1, 0, 'M')] * 2
    return P, w0, syms


def tm_run(delta, fuel):
    tape = {}
    pos = 0
    q = 1
    for step in range(1, fuel + 1):
        a = tape.get(pos, 0)
        w, d, q2 = delta[(q, a)]
        tape[pos] = w
        pos += 1 if d == 'R' else -1
        if q2 == 0:
            return step
        q = q2
    return None


def random_tm(rnd, k):
    return {(q, a): (rnd.randint(0, 1), rnd.choice('RL'), rnd.randint(0, k))
            for q in range(1, k + 1) for a in (0, 1)}


def test_layer3(trials=2000, seed=4):
    rnd = random.Random(seed)
    bad = 0
    checked = 0
    for _ in range(trials):
        k = rnd.randint(1, 3)
        delta = random_tm(rnd, k)
        s = tm_run(delta, 60)
        P, w0, _ = tm_to_tag(k, delta)
        g = tag2_run(P, w0, 2000000)
        if s is None:
            if g is not None and g < 10**6:
                # a TM that did not halt within 60 steps may still halt later: check longer
                s2 = tm_run(delta, 10**5)
                if s2 is None:
                    bad += 1
                    if bad < 5:
                        print("TAG HALTS BUT TM DOES NOT", delta, g)
            continue
        checked += 1
        if g is None or g < s:
            bad += 1
            if bad < 5:
                print("MISMATCH L3", delta, s, g)
    print("layer 3: halting TMs checked", checked, "mismatches", bad)


# Busy beaver champions (bbchallenge format), as sanity checks
def parse_bb(code):
    rows = code.split('_')
    delta = {}
    for qi, row in enumerate(rows, start=1):
        for a in (0, 1):
            t = row[3 * a:3 * a + 3]
            w = int(t[0]); d = t[1]; nx = t[2]
            q2 = 0 if nx == 'Z' else ord(nx) - ord('A') + 1
            delta[(qi, a)] = (w, d, q2)
    return len(rows), delta


def tm_to_code(k, delta):
    P, w0, syms = tm_to_tag(k, delta)
    apps, cw = tag2_to_cts(P, w0)
    m, ntok = cts_to_code(apps, cw)
    return m, ntok


def test_all(trials=300, seed=5):
    rnd = random.Random(seed)
    bad = 0
    checked = 0
    for _ in range(trials):
        k = rnd.randint(1, 2)
        delta = random_tm(rnd, k)
        s = tm_run(delta, 30)
        if s is None:
            continue
        m, ntok = tm_to_code(k, delta)
        g, pops = guest_run(m, 50_000_000)
        checked += 1
        if g is None or g < s:
            bad += 1
            print("MISMATCH ALL", delta, s, g)
    print("all layers: halting TMs checked", checked, "mismatches", bad)


if __name__ == "__main__":
    test_all()
    for k in range(1, 9):
        rnd = random.Random(k)
        m, ntok = tm_to_code(k, random_tm(rnd, k))
        print("k", k, "code length (bits)", ntok)
    k, delta = parse_bb("1RB1LB_1LA1RZ")
    m, ntok = tm_to_code(k, delta)
    g, pops = guest_run(m, 10**8)
    print("BB(2) champion through all layers: guest halts at microstep", g, "code bits", ntok)
