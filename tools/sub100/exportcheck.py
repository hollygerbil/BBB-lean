"""The exported bbchallenge string must visit its beep state exactly when the raw machine visits
BEEP (step-exact), from a blank tape. By Claude under Alon Yuval's direction.
Usage: MACH=m11 python exportcheck.py bbb84.txt AN [steps]"""
import os, sys, importlib
MACH = os.environ.get('MACH', 'm11')
MOD = importlib.import_module(MACH)
from exportm import parse
tab = parse(open(sys.argv[1]).read()); beep = sys.argv[2]
N = int(sys.argv[3]) if len(sys.argv) > 3 else 3_000_000
RAW = MOD.m.M
t1 = {}; h1 = getattr(MOD, 'START_HEAD', 0); q1 = MOD.START
t2 = {}; h2 = h1; q2 = 'A'
for i in range(N):
    assert (q1 == MOD.BEEP) == (q2 == beep), ('beep mismatch at step', i, q1, q2)
    w, d, q1 = RAW[q1][t1.get(h1, 0)]; t1[h1] = w; h1 += d
    w, d, q2 = tab[q2][t2.get(h2, 0)]; t2[h2] = w; h2 += d
    assert h1 == h2 and w == t1[h1 - d], ('trace mismatch at step', i)
print('export', sys.argv[1], 'matches raw', MACH, 'step by step for', N, 'steps (beep state', beep, ')')
