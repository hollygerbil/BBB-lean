"""Numeric checks for the paper proof (notes/paper-proof-v2.md)."""
import random, sys
sys.path.insert(0, '.')
from embed import tm_to_tag, tag2_to_cts, cts_to_code, guest_run, random_tm

def L(k):
    return 8960 * k * k + 3160 * k + 180

# (1) code length bound, worst case over random TMs (all w = 1 maximises productions)
worst = {}
for k in range(1, 13):
    best = 0
    for seed in range(40):
        rnd = random.Random(seed)
        d = random_tm(rnd, k)
        if seed == 0:
            d = {key: (1, v[1], v[2]) for key, v in d.items()}
        P, w0, syms = tm_to_tag(k, d)
        assert len(syms) == 32 * k + 9
        assert sum(len(p) for p in P) <= 70 * k
        apps, cw = tag2_to_cts(P, w0)
        m, ntok = cts_to_code(apps, cw)
        assert m.bit_length() == ntok
        best = max(best, ntok)
    worst[k] = best
    assert best <= L(k), (k, best, L(k))
print("code length: max over samples vs L(k):", [(k, worst[k], L(k)) for k in (1, 2, 4, 8, 12)])

# (2) quadratic family: code 2^(2j) halts at (j+1)^2
for j in range(0, 40):
    g, _ = guest_run(1 << (2 * j), 10 ** 6)
    assert g == (j + 1) ** 2, (j, g)
print("quadratic family: run(2^(2j)) = (j+1)^2 for j < 40")

# (3) threshold: L(y) <= 2^y for y >= 23, fails at 22
print("L(22) <= 2^22:", L(22) <= 2 ** 22, " L(23) <= 2^23:", L(23) <= 2 ** 23,
      " all y in 23..2000:", all(L(y) <= 2 ** y for y in range(23, 2001)))
print("L(399) =", L(399), "<= 2^(4^15):", L(399).bit_length() <= 4 ** 15)
