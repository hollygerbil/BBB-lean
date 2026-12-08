"""Randomized check of the merged machine (merged_<MACH>.pkl) against ref6 from random query-start
states. By Claude under Alon Yuval's direction.  Usage: MACH=m8 python randtest.py N seed"""
import os, sys, random, pickle, importlib
import harness7 as H
from dsl import TM
MACH = os.environ.get('MACH', 'm8')
MOD = importlib.import_module(MACH)
RAWM = os.environ.get('RAW') == '1'          # RAW=1: test the raw machine <MACH>.py itself
M = MOD.m.M if RAWM else pickle.load(open('merged_%s.pkl' % MACH, 'rb'))
seen = pickle.load(open('reads_%s.pkl' % MACH, 'rb'))
mm = TM(); mm.M = M
def orig(q, s):
    for o in q.split('|'):
        if s in seen[o]:
            return o
    return q.split('|')[0]
if not RAWM:
    H.m = mm; H.ORIG = orig
H.BEEPQ = [q for q in M if MOD.BEEP in q.split('|')][0]
xs = [q for q in M if 'Xs' in q.split('|')][0]
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
bad = 0; kinds = set(); tot = 0
for i in range(N):
    flag = random.randint(0, 1)
    C = tuple(random.randint(0, 1) for _ in range(random.randint(0, 4)))
    P = tuple(random.randint(0, 1) for _ in range(random.randint(0, 9)))
    fuel = random.randint(0, 90)
    tape, head = H.encode(flag, C, P, fuel)
    try:
        rounds, steps = H.simulate(tape, head, xs, 3 * 10**7, 2)
    except Exception as e:
        print('EXC', (flag, C, P, fuel), e); bad += 1; continue
    if len(rounds) < 2:
        continue                      # step cap hit: skip (no verdict)
    tot += 1
    refs = [ref for ref in [H.ref6.round_(fuel, state=(flag, list(C), list(P)), snap=True)[1:]]]
    refs.append(H.ref6.round_(len(C) + len(P) + fuel - 2, snap=True))
    if not (H.compare(rounds[:2], refs, 'rand %s' % ((flag, C, P, fuel),)) and H.check_beeps(rounds[:2])):
        bad += 1
    kinds |= {e[0] for r in rounds for e in r}
print('random cases compared', tot, 'of', N, 'bad', bad, 'event kinds', sorted(kinds))
