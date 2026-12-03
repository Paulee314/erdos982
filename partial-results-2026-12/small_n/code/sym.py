import numpy as np, itertools, random, math, sys
from scipy.optimize import fsolve
from collections import Counter
def poly(params,k,m):
    # m orbits of k-fold symmetry; orbit 0 at radius 1 angle 0; others (r_i, th_i), th in (0, 2pi/k)
    pts=[]
    orb=[(1.0,0.0)]+[(params[2*i],params[2*i+1]) for i in range(m-1)]
    for j in range(k):
        for (r,t) in orb:
            a=t+2*math.pi*j/k; pts.append((r*math.cos(a),r*math.sin(a)))
    pts.sort(key=lambda p: math.atan2(p[1],p[0]))
    return np.array(pts)
def convex(P):
    n=len(P); mn=1e9
    for i in range(n):
        a,b=P[i],P[(i+1)%n]
        for kk in range(n):
            if kk in (i,(i+1)%n): continue
            cr=(b[0]-a[0])*(P[kk][1]-a[1])-(b[1]-a[1])*(P[kk][0]-a[0]); mn=min(mn,cr)
    return mn
def stats(P,tol=1e-9):
    n=len(P); D=((P[:,None,:]-P[None,:,:])**2).sum(-1); per=[]
    for c in range(n):
        ds=sorted(D[c,v] for v in range(n) if v!=c); g=[1]
        for a,b in zip(ds,ds[1:]):
            if b-a<tol: g[-1]+=1
            else: g.append(1)
        per.append(sum(x*(x-1)//2 for x in g))
    s=sorted(per,reverse=True); return sum(per)-s[0], sum(per)-s[0]-s[1], per
n=int(sys.argv[1]); k=int(sys.argv[2]); m=n//k
npar=2*(m-1)
rng=random.Random(1); best1=(0,None); best2=(0,None)
pairs=[(c,u,v) for c in range(n) for u in range(n) for v in range(u+1,n) if c not in (u,v)]
for it in range(int(sys.argv[3])):
    x0=[]
    for i in range(m-1): x0+= [rng.uniform(0.6,1.4), rng.uniform(0,2*math.pi/k)]
    P=poly(x0,k,m)
    if npar==0: eqs=[]
    else: eqs=rng.sample(pairs,npar)
    def F(x):
        P=poly(x,k,m); D=((P[:,None,:]-P[None,:,:])**2).sum(-1)
        return [D[c,u]-D[c,v] for c,u,v in eqs]
    if npar:
        x,info,ier,msg=fsolve(F,x0,full_output=True)
        if ier!=1 or max(abs(np.array(F(x))))>1e-11: continue
    else: x=x0
    P=poly(x,k,m)
    if convex(P)<1e-4 or min(((P[a]-P[b])**2).sum() for a in range(n) for b in range(a+1,n))<1e-4: continue
    v1,v2,per=stats(P)
    if v1>best1[0]: best1=(v1,per,list(x)); print('M1',best1,flush=True)
    if v2>best2[0]: best2=(v2,per,list(x)); print('M2',best2,flush=True)
