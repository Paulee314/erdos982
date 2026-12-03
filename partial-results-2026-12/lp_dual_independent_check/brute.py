import json,sys
from fractions import Fraction as Fr
d=json.load(open('dual24.json'));K,Q,Y,Z=d['K'],d['Q'],d['Y'],d['Z'];H=K//2
def yv(k,n):
    q=Fr(min(k,n-k),n); return next(Y[j] for j in range(H) if Fr(j,K)<q<=Fr(j+1,K))
def zv(k,n): return Z[max(j for j in range(K) if Fr(j,K)<=Fr(k,n))]
for n in map(int,sys.argv[1:]):
    y=[0]+[yv(k,n) for k in range(1,n)]; z=[0]+[zv(k,n) for k in range(1,n)]
    best=None
    def rec(start,S,cov):
        global best
        if len(S)>=3:
            sl=cov-Q*(len(S)-2)
            if best is None or sl<best[0]: best=(sl,tuple(S))
        for t in range(start,n):
            rec(t+1,S+[t],cov+y[t]+sum(z[t-x] for x in S))
    rec(1,[],0)
    print(f'n={n}: min Q(cover-(s-2)) over all {2**(n-1)} subsets = {best[0]} at {best[1]}',flush=True)
