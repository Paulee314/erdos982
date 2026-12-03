# Independent finite-n check (exact integers): evaluate y,z at grid points k/n from dual{K}.json and
# (a) DFS over ALL subsets S of {1..n-1}, |S|>=3, that sum_{t in S} y(t/n) + sum_{t<u in S} z((u-t)/n) >= |S|-2
# (b) compute the exact dual objective sum_pairs y + sum_chordsides z and compare with D n^2 + D K n.
import json, sys
from fractions import Fraction as Fr
d=json.load(open(sys.argv[1])); K=d['K']; Q=d['Q']; Y=d['Y']; Z=d['Z']; H=K//2
def yv(k,n):   # y(k/n)=Y(min(q,1-q)), Y left-continuous: value Y_j on (j/K,(j+1)/K]
    q=min(k,n-k)            # q/n in (0,1/2]
    j=-(-q*K//n)-1           # ceil(qK/n)-1
    return Y[j]
def zv(k,n): return Z[k*K//n]  # floor(lambda K)
for n in map(int,sys.argv[2:]):
    ye=[0]+[yv(k,n) for k in range(1,n)]; zc=[0]+[zv(k,n) for k in range(1,n)]
    best=[-10**18,None]; cnt=[0]
    def grow(c,gain,cand):      # gain = Q*s - sum y - sum z ; need gain-2Q <= 0
        cnt[0]+=1
        if len(c)>=3 and gain-2*Q>best[0]: best[0]=gain-2*Q; best[1]=tuple(c)
        if gain-2*Q+sum(max(0,Q-ye[t]) for t in cand)<=best[0]: return
        for i,t in enumerate(cand):
            grow(c+[t],gain+Q-ye[t]-sum(zc[t-x] for x in c),cand[i+1:])
    for x in range(1,n): grow([x],Q-ye[x],list(range(x+1,n)))
    obj=Fr(n*sum(ye[1:]),2*Q)+Fr(n*sum(zc[1:]),Q)
    D=Fr(sum(Y)*2,2*Q*K)+Fr(sum(Z),Q*K)
    print(f'n={n}: max violation (s-2 - cover) = {Fr(best[0],Q)} at {best[1]} nodes {cnt[0]}; '
          f'dual obj/n^2 = {float(obj/n**2):.5f}, D = {float(D):.5f}, obj<=D n^2: {obj<=D*n*n}',flush=True)
