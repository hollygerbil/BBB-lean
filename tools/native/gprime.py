import sys
def bits(m):
    out=[]
    while m: out.append(m&1); m>>=1
    return out
def run(m,t):
    B=bits(m); A=list(B); D=[]; b=1; i=0
    from collections import deque
    A=deque(A); D=deque()
    for cnt in range(1,t+1):
        f=A.popleft() if A else 0
        if f:
            if not D: return cnt
            b=D.popleft()
            if not any(A): A=deque(B)
        else:
            c=A.popleft() if A else 0
            if b: D.append(c)
    return None
T=int(sys.argv[1])
for x in range(1,int(sys.argv[2])+1):
    best=0;arg=None
    for m in range(2**x):
        r=run(m,T)
        if r and r>best: best=r;arg=m
    print(x,best,bin(arg) if arg is not None else None,flush=True)
