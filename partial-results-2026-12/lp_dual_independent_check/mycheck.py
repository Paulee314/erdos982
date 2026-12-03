# Independent check of Duet's 24-bin dual for the no-share LP (written from the NOTE's statement only).
import json, sys, itertools
from fractions import Fraction as Fr
d = json.load(open('dual24.json')); K, Q, Y, Z = d['K'], d['Q'], d['Y'], d['Z']; H = K // 2

# exact y, z on rationals, straight from the definitions
def Yc(q):  # q in (0,1/2], left-continuous step: Y_j on (j/K,(j+1)/K]
    for j in range(H):
        if Fr(j, K) < q <= Fr(j + 1, K): return Y[j]
    raise ValueError(q)
def y(p): return Yc(min(p, 1 - p))
def z(l):
    j = 0
    while Fr(j + 1, K) <= l: j += 1
    return Z[j]
def bin_(p):
    j = 0
    while Fr(j + 1, K) <= p: j += 1
    return j
E = [Y[b] if b < H else Y[K - 1 - b] for b in range(K)]

# 1. monotonicity / signs
assert all(v >= 0 for v in Y + Z) and Z[0] > 0
assert all(Y[i] >= Y[i + 1] for i in range(H - 1)) and all(Z[i] >= Z[i + 1] for i in range(K - 1))

# 2. binning lower bounds at every grid point and pair, n = 3..N1
N1 = int(sys.argv[1]) if len(sys.argv) > 1 else 200
for n in range(3, N1 + 1):
    yy = [None] + [y(Fr(k, n)) for k in range(1, n)]
    bb = [None] + [bin_(Fr(k, n)) for k in range(1, n)]
    zz = [None] + [z(Fr(k, n)) for k in range(1, n)]
    for k in range(1, n): assert yy[k] >= E[bb[k]], (n, k)
    for i in range(1, n):
        for j in range(i + 1, n): assert zz[j - i] >= Z[bb[j] - bb[i]], (n, i, j)
print('binning bounds OK for n = 3 ..', N1)

# 3. objective: exact dual objective <= D n^2 for n = 3..N2
D = Fr(sum(E), 2 * Q * K) + Fr(sum(Z), Q * K)
print('D =', D, float(D), ' 5/18 =', float(Fr(5, 18)))
N2 = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
worst = 0
for n in range(3, N2 + 1):
    obj = Fr(n * sum(y(Fr(k, n)) for k in range(1, n)), 2 * Q) + Fr(n * sum(z(Fr(k, n)) for k in range(1, n)), Q)
    assert obj <= D * n * n, n
    worst = max(worst, obj / n / n)
print('objective <= D n^2 for n = 3 ..', N2, ' max obj/n^2 =', float(worst))
