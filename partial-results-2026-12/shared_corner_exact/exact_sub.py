# For a pattern, look for a vertex subset S whose own equal-distance relations (classes restricted to S) plus
# "points of S distinct" have no solution at all (Singular: saturated ideal = <1>).  That proves the pattern impossible
# (exactly, over C, hence over R, convex or not).  Subsets tried by size, cached by canonical relation set.
import sys, collections, subprocess, itertools, time
def rels_on(p, S):
    n=len(p); R=[]
    for v in S:
        d=collections.defaultdict(list)
        for u,ch in zip([u for u in range(n) if u!=v],p[v]):
            if u in S: d[ch].append(u)
        for m in d.values():
            for x,y in zip(m,m[1:]): R.append((v,x,y))
    return R
def script(S, R):
    S=list(S); k=len(S); idx={v:i for i,v in enumerate(S)}
    X=lambda i: '0' if i==0 else ('1' if i==1 else f'x{i}'); Y=lambda i: '0' if i in (0,1) else f'y{i}'
    D=lambda a,b: f'(({X(a)})-({X(b)}))^2+(({Y(a)})-({Y(b)}))^2'
    vs=','.join([f'x{i}' for i in range(2,k)]+[f'y{i}' for i in range(2,k)])
    eq=[f'{D(idx[v],idx[x])}-({D(idx[v],idx[y])})' for v,x,y in R]
    s=f'LIB "elim.lib"; option(redSB); ring R=0,({vs}),dp; ideal I={",".join(eq)}; I=std(I);\n'
    for a,b in itertools.combinations(range(k),2):
        s+=f'if (I[1]!=1) {{ I=sat(I,{D(a,b)})[1]; }}\n'
    s+='if (I[1]==1) { print("DEAD"); } else { print("ALIVE"); }\nquit;\n'
    return s
cache={}
def canon(S,R):
    best=None
    S=list(S)
    for perm in itertools.permutations(S):
        m={v:i for i,v in enumerate(perm)}
        key=tuple(sorted((m[v],)+tuple(sorted((m[x],m[y]))) for v,x,y in R))
        if best is None or key<best: best=key
    return best
def dead(S,R,T):
    if len(R)<3: return False
    key=(len(S),tuple(sorted(R)))   # cheap key; canonical form below for small S
    ck=canon(S,R) if len(S)<=7 else key
    if ck in cache: return cache[ck]
    try:
        r=subprocess.run(['Singular','-q'],input=script(S,R),capture_output=True,text=True,timeout=T); ok='DEAD' in r.stdout
    except subprocess.TimeoutExpired: ok=False
    cache[ck]=ok; return ok
if __name__=='__main__':
    lines=[l for l in open(sys.argv[1]) if l.strip()]
    a,b=map(int,sys.argv[2].split(':')); sizes=[int(x) for x in sys.argv[3].split(',')]; T=float(sys.argv[4])
    for i in range(a,min(b,len(lines))):
        p=lines[i].split('|')[0].split(); n=len(p); t=time.time(); hit=None
        for k in sizes:
            # try subsets with the most relations first
            subs=sorted(itertools.combinations(range(n),k), key=lambda S:-len(rels_on(p,S)))
            for S in subs[:400]:
                R=rels_on(p,S)
                if dead(S,R,T): hit=(S,len(R)); break
            if hit: break
        print(i,'DEAD' if hit else 'not found',hit,f'{time.time()-t:.1f}s',flush=True)
