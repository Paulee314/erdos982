# min F(m) over integer m >= 0 by MILP (HiGHS), unary on m_b, bilinear terms linearised against integer m_b'.
import json, numpy as np, sys
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
d = json.load(open('dual24.json')); K, Q, Y, Z = d['K'], d['Q'], d['Y'], d['Z']; H = K // 2
E = [Y[b] if b < H else Y[K - 1 - b] for b in range(K)]
g = lambda b, k: k * (E[b] - Q) + Z[0] * k * (k - 1) // 2
mins = [min(g(b, k) for k in range(80)) for b in range(K)]
caps = [max(k for k in range(80) if 2 * Q + g(b, k) + sum(mins) - mins[b] < 1) for b in range(K)]  # any m with F<1 obeys these
# variables: u[b][k] k=1..cap (binary, nonincreasing), m[b] int, v[b][k][b'] for b'>b (>=0): v = u_bk * m_b'
idx = {}; lb = []; ub = []; integ = []; c = []
def var(key, lo, hi, it, cost):
    idx[key] = len(lb); lb.append(lo); ub.append(hi); integ.append(it); c.append(cost)
for b in range(K):
    var(('m', b), 0, caps[b], 1, E[b] - Q)
    for k in range(1, caps[b] + 1): var(('u', b, k), 0, 1, 1, Z[0] * (k - 1))   # C(m,2) = sum_k (k-1) u_k
for b in range(K):
    for k in range(1, caps[b] + 1):
        for b2 in range(b + 1, K):
            if Z[b2 - b] > 0: var(('v', b, k, b2), 0, caps[b2], 0, Z[b2 - b])
N = len(lb); rows = []
A = lil_matrix((0, N))
cons_lo, cons_hi, data = [], [], []
def row(coefs, lo, hi):
    data.append(coefs); cons_lo.append(lo); cons_hi.append(hi)
for b in range(K):
    row({idx[('m', b)]: 1, **{idx[('u', b, k)]: -1 for k in range(1, caps[b] + 1)}}, 0, 0)
    for k in range(1, caps[b]): row({idx[('u', b, k)]: 1, idx[('u', b, k + 1)]: -1}, 0, np.inf)
    for k in range(1, caps[b] + 1):
        for b2 in range(b + 1, K):
            if Z[b2 - b] > 0:  # v >= m_b2 - cap_b2 (1 - u_bk)
                row({idx[('v', b, k, b2)]: 1, idx[('m', b2)]: -1, idx[('u', b, k)]: -caps[b2]}, -caps[b2], np.inf)
A = lil_matrix((len(data), N))
for i, co in enumerate(data):
    for j, v in co.items(): A[i, j] = v
res = milp(np.array(c, float), constraints=LinearConstraint(A.tocsr(), cons_lo, cons_hi), integrality=np.array(integ),
           bounds=Bounds(lb, ub), options={'time_limit': float(sys.argv[1]) if len(sys.argv) > 1 else 1800, 'disp': False, 'mip_rel_gap': 0})
print('caps', caps, 'vars', N, 'rows', len(data))
print(res.status, res.message)
m = [int(round(res.x[idx[('m', b)]])) for b in range(K)]
F = 2 * Q + sum(m[b] * (E[b] - Q) + Z[0] * m[b] * (m[b] - 1) // 2 for b in range(K)) + sum(m[b] * m[b2] * Z[b2 - b] for b in range(K) for b2 in range(b + 1, K))
print('MILP obj + 2Q =', res.fun + 2 * Q, ' dual bound + 2Q =', getattr(res, 'mip_dual_bound', None) and res.mip_dual_bound + 2 * Q, ' exact F at argmin =', F, 'm =', m)
