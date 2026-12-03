# Independent re-check of Lemma 5.1 of the few-circles note: additivity test T = D_w D_v log(G_v/G_w) on Z(G).
import sympy as sp, sys
u,v,w=sp.symbols('u v w')
def test(G):
    Gu,Gv,Gw=[sp.diff(G,s) for s in (u,v,w)]
    D=lambda f,s,Gs: sp.diff(f,s)-(Gs/Gu)*sp.diff(f,u)
    h=Gv/Gw
    T=D(D(h,v,Gv)/h, w, Gw)
    N=sp.numer(sp.together(T)); N=sp.expand(N)
    if sp.degree(G,u)==0: return 'n/a'
    r=sp.prem(N,G,u)
    return 'additive (rem 0)' if sp.expand(r)==0 else 'NOT additive'
for name,G in [('u+v+w-1',u+v+w-1),('uvw-1',u*v*w-1),('u^2+v+w^3',u**2+v+w**3),('(u+v)(w+1)-1',(u+v)*(w+1)-1),
               ('generic u^2 v+ v^2 w + w^2 u + 1',u**2*v+v**2*w+w**2*u+1)]:
    print(name,'->',test(G))
for p,q in [(2,3),(sp.Rational(1,2),5),(3,7)]:
    c=p**2-q**2
    G=u**2*(q*v-p*w)+c*u*v*w+v*w*(q*w-p*v)
    print('concentric p,q =',p,q,'->',test(G), '| irreducible:', len(sp.factor_list(G)[1])==1)
p=q=2; G=u**2*(q*v-p*w)+v*w*(q*w-p*v); print('p=q:',sp.factor(G))
