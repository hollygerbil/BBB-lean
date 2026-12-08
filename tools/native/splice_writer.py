import sys
src, dst, K, nW = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
lines=open(src).read().split('\n')
N,C1=map(int,lines[0].split())
T={}
for l in lines[1:]:
    if not l.strip(): continue
    i,b,w,m,j,x=map(int,l.split()); T[(i,b)]=(w,m,j,x)
# straight writer = states 0..nW-1 in BFS order (chain); last one goes to root
root=T[(nW-1,0)][2]
body=[i for i in range(N) if i>=nW]
# new writer states
names=['M','Z1','Z2']+['W%d'%k for k in range(1,K+1)]+['A','B','C','D','E1','E2','T','F']
newidx={n:k for k,n in enumerate(names)}
off=len(names)
remap={i:off+(i-nW) for i in body}
R,L=1,0
W={}
def tr(n,b,w,m,nx,x=0): W[(newidx[n],b)]=(w,m,nx,x)
for b in (0,1):
    tr('M',b,1,R,newidx['Z1']); tr('Z1',b,0,R,newidx['Z2']); tr('Z2',b,0,R,newidx['W1'])
    for k in range(1,K+1):
        tr('W%d'%k,b,1,R,newidx['W%d'%(k+1)] if k<K else newidx['A'])
tr('A',1,1,R,newidx['A']); tr('A',0,0,R,newidx['B'])
tr('B',1,1,R,newidx['A']); tr('B',0,1,L,newidx['C'])
tr('C',1,1,L,newidx['C']); tr('C',0,0,L,newidx['D'])
tr('D',1,1,L,newidx['C']); tr('D',0,0,R,newidx['E1'])
for b in (0,1): tr('E1',b,b,R,newidx['E2'])
tr('E2',1,0,R,newidx['T']); tr('E2',0,0,R,newidx['T'])
tr('T',1,1,R,newidx['A']); tr('T',0,0,L,newidx['F'])
tr('F',0,0,L,newidx['F']); tr('F',1,1,R,remap[root])
out=['%d %d'%(off+len(body), remap[C1])]
for (i,b),(w,m,j,x) in sorted(W.items()): out.append('%d %d %d %d %d %d'%(i,b,w,m,j,x))
for i in body:
    for b in (0,1):
        w,m,j,x=T[(i,b)]; out.append('%d %d %d %d %d %d'%(remap[i],b,w,m,remap[j],x))
open(dst,'w').write('\n'.join(out)+'\n')
print('writer states',off,'body',len(body),'total incl beep/back',off+len(body)+2)
