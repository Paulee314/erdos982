# Lemma 5.1(c) of the few-circles argument with symbolic radii p, q (independent of the original script).
# G = u^2 (q v - p w) + (p^2 - q^2) u v w + v w (q w - p v).  If G had additive structure, G would divide
# N = numerator of D_w D_v log(G_v/G_w) (tangential derivatives on Z(G)).  We compute the pseudo-remainder
# of N by G in u and show it is a non-zero polynomial for all p, q > 0 with p != q.
import sympy as sp, time
u,v,w,p,q=sp.symbols('u v w p q')
G=u**2*(q*v-p*w)+(p**2-q**2)*u*v*w+v*w*(q*w-p*v)
Gu,Gv,Gw=[sp.diff(G,s) for s in (u,v,w)]
D=lambda f,s,Gs: sp.diff(f,s)-(Gs/Gu)*sp.diff(f,u)
h=Gv/Gw
t=time.time()
T=D(D(h,v,Gv)/h, w, Gw)
N=sp.expand(sp.numer(sp.together(T)))
r=sp.expand(sp.prem(N,G,u))
print('remainder is zero polynomial:', r==0, '| terms:', len(sp.Add.make_args(r)), '| time %.1fs'%(time.time()-t))
f=sp.factor_list(r)
print('constant:', f[0])
for fac,m in f[1]:
    s=str(fac)
    print('factor^%d:'%m, s if len(s)<80 else '(polynomial with %d terms, degree in u %d)'%(len(sp.Add.make_args(sp.expand(fac))), sp.degree(fac,u)))
big=max(f[1], key=lambda fm: len(sp.Add.make_args(sp.expand(fm[0]))))[0]
P_=sp.Poly(big,u,v,w)
# coefficients that are a single monomial in p, q: non-zero whenever p, q != 0
mono=[(m,c) for m,c in P_.terms() if len(sp.Add.make_args(sp.expand(c)))==1]
print('monomial coefficients of the big factor (u,v,w exponents -> coefficient):', mono[:6])
