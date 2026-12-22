"""A 45-state beeper with a shared sweep for placement and underflow.

The program uses a 01 delimiter and a 00 separator. Each successful
guest contributes one high zero per append plus one more high zero.
The last spent pair becomes the separator for the next guest.
"""
from types import SimpleNamespace

START, BEEP, START_HEAD = 'D', 'y', 0
L, R = -1, 1

TABLE = """
D 1Ly 1LBO
E 0LU 0LO
H 1LHG 0LHD
HD 1LH 0LRNv
HG 0RJ 1LH
J 1LK 0LK
K 1LJ 1LL
L 1LM 0LM
M 0RZ1 1LL
Z1 1RO 1RH
O 0LH 1RP
P 0RO 1RAW
BO 0LBQ 1LE
T 0LBK 1LU
U 0RNN 0LT
BH 0RAL 1LBI
BI 0RBP 1RAV
AL 0RAN 0RAT
AN 0RAL 1RAL
AY 0RAV 1RAZ
AV 0RAY 1RAY
AT 1RAU 1RAU
AU 1RD 1RBB
BP 0RBL 1RBL
BL 1RBP 1LT
AW 1RBD 1RAX
AX 1RAW 0RAW
AZ 0LBF 1RAW
BA 0LBE 1RBB
BB 1RBA 0RBA
BD 0RBO 1LBF
BE 0LBF 1LBF
BF 0LBJ 1LBE
BJ 0LBK 1LBK
BK 0LBJ 0LBH
BQ 1LBS 1LC
C 0LBQ 0LBQ
BS 0RA 0LBQ
A 1LBH 0RA
X 1RBN 0RU
y 0RWW 1RD
RNv 1LX 1RM
WW 0RBD 1Ry
NN 1RAN 1RNN
BN 1RX 0LBN
"""


def transition(cell):
    return int(cell[0]), R if cell[1] == 'R' else L, cell[2:]


M = {q: {0: transition(a), 1: transition(b)}
     for q, a, b in (line.split() for line in TABLE.strip().splitlines())}
m = SimpleNamespace(M=M)


def merge():
    assert len(M) == 45
    return {q: {0, 1} for q in M}, M
