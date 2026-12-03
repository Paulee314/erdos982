# Exact (integer) check of a binned continuum dual for the no-share LP.
# Input: json with K, Q (denominator), Y (H=K/2 ints), Z (K ints): Y_j/Q, zeta_k/Q.
# Checks: 1) all >=0, Y and Z nonincreasing, Z[0]>0
#         2) for EVERY integer vector m>=0 (m_b = number of points in bin b):
#            F(m) = 2Q - Q*s + sum m_b E_b + Z0*sum C(m_b,2) + sum_{b<b'} m_b m_b' Z_{b'-b} >= 0
#            where E_b = Y_b (b<H), Y_{K-1-b} (b>=H).  (s<=2 holds trivially; we check all m anyway.)
#         3) prints D = (1/2 int y + int z) as an exact fraction, and the finite-n constant.
import json, sys
from fractions import Fraction as Fr
d=json.load(open(sys.argv[1])); K=d['K']; Q=d['Q']; Y=d['Y']; Z=d['Z']; H=K//2
assert K%2==0 and len(Y)==H and len(Z)==K
assert all(v>=0 for v in Y+Z) and Z[0]>0
assert all(Y[i]>=Y[i+1] for i in range(H-1)) and all(Z[i]>=Z[i+1] for i in range(K-1))
E=[Y[b] if b<H else Y[K-1-b] for b in range(K)]
nodes=0; worst=[None,None]
def gmin(c):
    # min over k>=0 of k*c + Z0*k(k-1)/2  (convex in k), exact
    if c>=0: return 0
    k=(-c)//Z[0]+1      # marginal of the (k+1)-th point is c+Z0*k ; first k with c+Z0*k>=0 is ceil(-c/Z0)
    return min(kk*c+Z[0]*(kk*(kk-1)//2) for kk in (k-1,k,k+1) if kk>=0)
def LB(j,cross):
    return sum(gmin(E[b]-Q+cross[b]) for b in range(j,K))
m=[0]*K
def dfs(j,val,cross):
    global nodes
    nodes+=1
    if j==K:
        if worst[0] is None or val<worst[0]: worst[0]=val; worst[1]=m[:]
        return
    c=E[j]-Q+cross[j]; k=0; add=0
    while True:
        nc=cross if k==0 else [cross[b]+(k*Z[b-j] if b>j else 0) for b in range(K)]
        lb=val+add+LB(j+1,nc)
        if worst[0] is None or lb<worst[0]:
            m[j]=k; dfs(j+1,val+add,nc); m[j]=0
        # marginal of next point:
        marg=c+Z[0]*k
        if marg>=0 and lb>=worst[0]: break       # g_j increasing from here and LB nondecreasing in k
        add+=marg; k+=1
dfs(0,2*Q,[0]*K)
print('nodes',nodes,'exact min over all m of F(m)/Q =',Fr(worst[0],Q),'at m',worst[1])
assert worst[0]>=0, 'INFEASIBLE'
D=Fr(sum(E),2*Q*K)+Fr(sum(Z),Q*K)
print('D = 1/2 int y + int z =',D,'=',float(D),' bar 5/18 =',float(Fr(5,18)),' D<5/18:',D<Fr(5,18))
print('finite-n: since Y, Z are nonincreasing, right-endpoint sums give dual objective <= D*n^2 for EVERY n')
