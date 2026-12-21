"""Clique lower bound for merging m11 (ISFSM incompatibility with closure). Measurement only."""
import sys, pickle, itertools, time
import networkx as nx
sys.path.insert(0, 'C:/Users/User/Documents/BBB-lean/tools/sub100')
import m19 as m11
M = m11.m.M
seen = pickle.load(open('C:/Users/User/Documents/BBB-lean/tools/sub100/reads_m19.pkl', 'rb'))
Q = list(M)
mode = sys.argv[1] if len(sys.argv) > 1 else 'state'
inc = set()
def key(a, b): return (a, b) if a < b else (b, a)
for a, b in itertools.combinations(Q, 2):
    if mode == 'state' and m11.BEEP in (a, b):
        inc.add(key(a, b)); continue
    for s in seen[a] & seen[b]:
        if M[a][s][:2] != M[b][s][:2]:
            inc.add(key(a, b)); break
if mode == 'slot':   # slot (Ff1,1): no other member may read 1
    for b in Q:
        if b != 'Ff1' and 1 in seen[b]: inc.add(key('Ff1', b))
changed = True
while changed:
    changed = False
    for a, b in itertools.combinations(Q, 2):
        k = key(a, b)
        if k in inc: continue
        for s in seen[a] & seen[b]:
            ta, tb = M[a][s][2], M[b][s][2]
            if ta != tb and key(ta, tb) in inc:
                inc.add(k); changed = True; break
G = nx.Graph(); G.add_nodes_from(Q); G.add_edges_from(inc)
print(mode, 'states', len(Q), 'incompatible pairs', len(inc), 'of', len(Q)*(len(Q)-1)//2)
t = time.time()
c, w = nx.max_weight_clique(G, weight=None)
print('max clique size', len(c), 'time %.1fs' % (time.time() - t))
print(sorted(c))
