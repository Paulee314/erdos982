# Exact treatment of matching-test survivors that contain an equilateral rhombus (24 Nov 2026).
# Fix the rhombus, put every other corner that is forced onto a known line (a class {x,y} at it with x,y fixed)
# on that line with one parameter, collect all equalities among fixed + line corners, compute a Groebner basis
# over Q (h = sqrt(3)/2 as a variable with 4h^2 = 3).  Basis {1} => no configuration at all (even non-convex).
# Otherwise list the real solutions and test strict convexity in the prescribed cyclic order.
import sympy as sp, itertools, collections, sys
def classes(pat):
    n=len(pat); cl=[]
    for v in range(n):
        d=collections.defaultdict(list)
        for u,ch in zip([u for u in range(n) if u!=v],pat[v]): d[ch].append(u)
        cl.append([m for m in d.values() if len(m)>1])
    return cl
def analyse(pat):
    n=len(pat); cl=classes(pat); h=sp.Symbol('h')
    rh=None
    for a,b in itertools.combinations(range(n),2):
        ca=[m for m in cl[a] if b in m]; cb=[m for m in cl[b] if a in m]
        if ca and cb:
            com=set(ca[0])&set(cb[0])
            if len(com)>=2: rh=(a,b,sorted(com)[:2]); break
    if rh is None: return 'no rhombus',None
    a,b,(p,q)=rh
    P={a:(sp.Integer(0),sp.Integer(0)),b:(sp.Integer(1),sp.Integer(0)),p:(sp.Rational(1,2),h),q:(sp.Rational(1,2),-h)}
    params=[]
    for v in range(n):
        if v in P: continue
        for m in cl[v]:
            fx=[x for x in m if x in (a,b,p,q)]
            if len(fx)>=2:
                x,y=fx[:2]; mx=((P[x][0]+P[y][0])/2,(P[x][1]+P[y][1])/2); dx=(-(P[x][1]-P[y][1]),P[x][0]-P[y][0])
                t=sp.Symbol(f't{v}'); params.append(t); P[v]=(mx[0]+t*dx[0],mx[1]+t*dx[1]); break
    d=lambda i,j: (P[i][0]-P[j][0])**2+(P[i][1]-P[j][1])**2
    eqs=[4*h**2-3]
    for v in P:
        for m in cl[v]:
            mm=[x for x in m if x in P]
            for x,y in zip(mm,mm[1:]):
                e=sp.expand(d(v,x)-d(v,y))
                if e!=0: eqs.append(e)
    G=sp.groebner(eqs,*params,h,order='lex')
    if G.exprs==[1]: return 'DEAD (basis 1): no configuration, convex or not',(rh,sorted(P),len(eqs)-1)
    # zero-dimensional? enumerate numerically
    try:
        sols=sp.solve_poly_system(eqs,*params,h)
    except Exception as ex:
        return f'basis not 1, solve failed: {ex}',(rh,sorted(P),G.exprs)
    good=[]
    for s in sols or []:
        val=[complex(sp.N(x,30)) for x in s]
        if any(abs(z.imag)>1e-15 for z in val): continue
        sub=dict(zip(params+[h],[sp.N(x,30) for x in s]))
        pts={v:(float(sp.re(sp.N(P[v][0].subs(sub),30))),float(sp.re(sp.N(P[v][1].subs(sub),30)))) for v in P}
        order=sorted(P); k=len(order)
        cr=[(pts[order[(i+1)%k]][0]-pts[order[i]][0])*(pts[order[(i+2)%k]][1]-pts[order[(i+1)%k]][1])-(pts[order[(i+1)%k]][1]-pts[order[i]][1])*(pts[order[(i+2)%k]][0]-pts[order[(i+1)%k]][0]) for i in range(k)]
        good.append((min(cr),max(cr),{v:(round(x,5),round(y,5)) for v,(x,y) in pts.items()}))
    conv=[g for g in good if g[0]>1e-9 or g[1]<-1e-9]
    return f'basis not 1: {len(sols or [])} solutions, {len(good)} real, {len(conv)} strictly convex in order',(rh,sorted(P),conv[:2] if conv else [ (round(g[0],6),round(g[1],6)) for g in good])
if __name__=='__main__':
    for i,line in enumerate(open(sys.argv[1])):
        pat=line.split('|')[0].split()
        if not pat: continue
        r,info=analyse(pat); print(i,r,info,flush=True)
