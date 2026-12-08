"""Run harness6 on the merged machine m6m. By Claude under Alon Yuval's direction."""
import sys
import harness6 as H
import m6m
H.m = m6m.mm; H.START = m6m.START; H.ORIG = m6m.orig
ok = H.full(int(sys.argv[1]) if len(sys.argv) > 1 else 40)
cases = [(1, (), (), 3), (1, (), (), 9), (1, (0,), (), 12), (1, (0, 1), (1, 0, 1), 40),
         (0, (), (), 6), (0, (), (), 25), (0, (), (), 60), (0, (0,), (1, 1), 30),
         (0, (1,), (), 200), (1, (1, 0, 0), (1, 0), 150)]
ok = all([H.custom(*c) for c in cases]) and ok
print('MERGED MACHINE', len(m6m.mm.M), 'states:', 'ALL OK' if ok else 'FAIL')
