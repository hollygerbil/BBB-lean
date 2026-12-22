"""47-state machine with the delimiter and the live queue on the same track.

The pair alphabet is 00 for a boundary, 01 for a spent or unused pair,
and 10/11 for an active program or queue bit. A guest starts at the
instruction following its first zero, or performs a synthetic delete
if all the bits are one. No separate allocation sweep is
needed when a record joins the next program.
"""
from types import SimpleNamespace

START, BEEP, START_HEAD = 'AW', 'y', 0
L, R = -1, 1

TABLE = """
D 1Ly 0RE
E 1LA 0RAU
H 1LHG 1LHD
HD 1LH 1RX
HG 1LJ 0RZ1
J 0LK 1LK
K 1LJ 1LL
L 0LM 1LM
M 0RZ1 1LL
Z1 0RWW 1RO
O 0LA 1RP
P 1RBO 0RO
BO 0LT 1RBN
BN 0RBO 1RBO
T 0LBK 1LU
U 0RHD 0LT
BH 0RAL 1LBI
BI 0RBP 1RAV
AL 0RAN 0RAT
AN 0RAL 1RAL
AY 0RAV 1RAZ
AV 0RAY 1RAY
AT 1RAU 1RAU
AU 0RD 1RBB
BP 0RBL 1RBL
BL 1RBP 1LT
AW 1RBD 1RAX
AX 1RAW 0RAW
AZ 0LBF 1RAW
BA 0LBE 1RBB
BB 1RBA 0RBA
BD 1RC 1LBF
BE 0LBF 1LBF
BF 0LBJ 1LBE
BJ 0LBK 1LBK
BK 0LBJ 0LBH
BQ 1LBS 1LC
C 0LBQ 0LBQ
BS 0LAG 0LBQ
A 0LQ 0LHD
Q 0LH 1LA
X 1RAN 1RRNv
AG 0LWW 1RZ1
y 0RD 1RD
RNv 0RX 0RRNv
WW 1RWW 1RNN
NN 0LE 1RHD
"""


def transition(cell):
    return int(cell[0]), R if cell[1] == 'R' else L, cell[2:]


M = {q: {0: transition(a), 1: transition(b)}
     for q, a, b in (line.split() for line in TABLE.strip().splitlines())}
m = SimpleNamespace(M=M)


def merge():
    assert len(M) == 47
    return {q: {0, 1} for q in M}, M
