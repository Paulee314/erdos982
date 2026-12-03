import numpy as np, collections, sys
from scipy.optimize import least_squares
from multiprocessing import Pool
def eqs_of(p):
    n=len(p); E=[]
    for v in range(n):
        d=collections.defaultdict(list)
        for u,ch in zip([u for u in range(n) if u!=v],p[v]): d[ch].append(u)
        for m in d.values():
            for x,y in zip(m,m[1:]): E.append((v,x,y))
    return E
def neq_ok(p,X):
    # distinct-distance classes must really differ: min gap between different classes at each vertex
    n=len(p); g=1e9
    for v in range(n):
        d=collections.defaultdict(list)
        for u,ch in zip([u for u in range(n) if u!=v],p[v]): d[ch].append(np.linalg.norm(X[v]-X[u]))
        r=sorted(np.mean(x) for x in d.values()); g=min([g]+[b-a for a,b in zip(r,r[1:])])
    return g
def run(args):
    idx,p,starts,seed=args; n=len(p); E=eqs_of(p); rng=np.random.default_rng(seed)
    def res(z):
        X=z.reshape(n,2); d=lambda a,b:((X[a]-X[b])**2).sum()
        sep=[min(0.0, ((X[a]-X[b])**2).sum()-0.01) for a in range(n) for b in range(a+1,n)]   # forbid collapse: all points at least 0.1 apart
        return np.array([d(v,x)-d(v,y) for v,x,y in E]+[d(0,1)-1.0, X[0,0], X[0,1], X[1,1]]+sep)
    best_conv=(9,None); best_any=9
    for t in range(starts):
        ang=np.sort(rng.uniform(0,2*np.pi,n)); rad=1+rng.normal(0,0.15 if t%2 else 0.03,n)
        X=np.c_[rad*np.cos(ang),rad*np.sin(ang)]; X-=X[0]; c,s=X[1]/np.linalg.norm(X[1]); R=np.array([[c,s],[-s,c]]); X=(X@R.T)/np.linalg.norm(X[1])
        sol=least_squares(res,X.ravel(),xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=4000)
        e=np.abs(res(sol.x)).max(); best_any=min(best_any,e); Y=sol.x.reshape(n,2)
        cr=np.array([np.cross(np.r_[Y[(i+1)%n]-Y[i],0],np.r_[Y[(i+2)%n]-Y[(i+1)%n],0])[2] for i in range(n)])
        conv=cr.min()>1e-6 or cr.max()<-1e-6
        if conv and e<best_conv[0]: best_conv=(e,Y)
    out=dict(idx=idx,eqs=len(E),best_any=float(best_any),best_convex=float(best_conv[0]))
    if best_conv[1] is not None and best_conv[0]<1e-10: out['gap']=float(neq_ok(p,best_conv[1])); out['P']=best_conv[1].tolist()
    return out
if __name__=='__main__':
    pats=[l.split() for l in open(sys.argv[1]) if l.strip()]; S=int(sys.argv[2])
    with Pool(2) as pool:
        for r in pool.imap(run,[(i,p,S,i) for i,p in enumerate(pats)]): print(r if 'P' in r else {k:(round(v,12) if isinstance(v,float) else v) for k,v in r.items()},flush=True)
