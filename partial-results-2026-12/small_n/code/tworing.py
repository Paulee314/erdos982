import mpmath as mp, itertools, json, sys
mp.mp.dps=90
def P(r,k):
    pts=[]
    for j in range(2*k):
        rad = 1 if j%2==0 else r
        a = mp.pi*j/k
        pts.append((rad*mp.cos(a), rad*mp.sin(a)))
    return pts
def d2(p,q): return (p[0]-q[0])**2+(p[1]-q[1])**2
def analyse(pts,tol):
    n=len(pts); per=[]; eqs=[]
    for c in range(n):
        cnt=0
        for u in range(n):
            for v in range(u+1,n):
                if c in (u,v): continue
                if abs(d2(pts[c],pts[u])-d2(pts[c],pts[v]))<tol: cnt+=1; eqs.append((c,u,v))
        per.append(cnt)
    return per,eqs
def gap(pts,eqs):
    n=len(pts); es=set(eqs); g=mp.inf
    for c in range(n):
        for u in range(n):
            for v in range(u+1,n):
                if c in (u,v) or (c,u,v) in es: continue
                g=min(g,abs(d2(pts[c],pts[u])-d2(pts[c],pts[v])))
    return g
def convex_margin(Pp):
    n=len(Pp); mn=None
    for i in range(n):
        a,b=Pp[i],Pp[(i+1)%n]
        for k in range(n):
            if k in (i,(i+1)%n): continue
            cr=(b[0]-a[0])*(Pp[k][1]-a[1])-(b[1]-a[1])*(Pp[k][0]-a[0])
            mn=cr if mn is None or cr<mn else mn
    return mn
r0={3:None,4:0.8593118248579913,5:1.1085085392554648,6:1.0704662693185534,7:1.052791354593197,8:0.9623088328261826,10:0.9756798118504582}
for k,rf in r0.items():
    if rf is None: continue
    pts=P(mp.mpf(rf),k)
    per0,eqs0=analyse(pts,mp.mpf(10)**-8)
    # extra equalities not forced by symmetry: those that fail at a perturbed r
    ptsx=P(mp.mpf(rf)*mp.mpf('1.01'),k)
    perx,eqsx=analyse(ptsx,mp.mpf(10)**-8)
    extra=[e for e in eqs0 if e not in set(eqsx)]
    c,u,v=extra[0]
    f=lambda r: d2(P(r,k)[c],P(r,k)[u])-d2(P(r,k)[c],P(r,k)[v])
    r=mp.findroot(f,mp.mpf(rf))
    pts=P(r,k)
    per,eqs=analyse(pts,mp.mpf(10)**-70)
    res=max(abs(d2(pts[a],pts[b])-d2(pts[a],pts[cc])) for a,b,cc in eqs)
    s=sorted(per,reverse=True); n=2*k
    print(json.dumps(dict(n=n,r=mp.nstr(r,60),per=per[:2],Isum=sum(per),M1=sum(per)-s[0],M2=sum(per)-s[0]-s[1],Cn2=n*(n-1)//2,
        residual=mp.nstr(res,3),mingap=mp.nstr(gap(pts,eqs),5),convex=mp.nstr(convex_margin(pts),5),extra_eq_example=[c,u,v])))
