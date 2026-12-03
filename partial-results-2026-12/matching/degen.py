# Describe the zero-margin configurations found by convex_push for given idx (inside runs/apexbal/match).
import numpy as np, sys, itertools
sys.path.insert(0, '.')
from scipy.optimize import least_squares
from realize_any import eqs_of
pats = [l.split() for l in open('newchk_rest.txt') if l.strip()]
for idx in [int(x) for x in sys.argv[1].split(',')]:
    p = pats[idx]; n = len(p); E = eqs_of(p); rng = np.random.default_rng(7 + idx)
    cross = lambda Y: np.array([np.cross(Y[(i+1)%n]-Y[i], Y[(i+2)%n]-Y[(i+1)%n]) for i in range(n)])
    def eq(Y):
        d = lambda a, b: ((Y[a]-Y[b])**2).sum()
        return np.array([d(v, x)-d(v, y) for v, x, y in E] + [d(0, 1)-1.0, Y[0, 0], Y[0, 1], Y[1, 1]])
    best = None
    for t in range(60):
        ang = np.sort(rng.uniform(0, 2*np.pi, n)); X = np.c_[np.cos(ang), np.sin(ang)] * (1 + rng.normal(0, .1, n))[:, None]
        X -= X[0]; c, s = X[1]/np.linalg.norm(X[1]); X = (X @ np.array([[c, s], [-s, c]]).T)/np.linalg.norm(X[1])
        for mg in (0.02, 0.005, 0.0):
            f = lambda z, mg=mg: np.r_[1e3*eq(z.reshape(n, 2)), np.minimum(cross(z.reshape(n, 2)) - mg, 0)*10]
            X = least_squares(f, X.ravel(), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=3000).x.reshape(n, 2)
        e = np.abs(eq(X)).max(); m = cross(X).min()
        if e < 1e-10 and (best is None or m > best[0]): best = (m, X.copy())
    if best is None: print(idx, 'no exact solution reached'); continue
    m, X = best; D = np.linalg.norm(X[:, None]-X[None], axis=-1); np.fill_diagonal(D, 9)
    coinc = [(i, j, round(D[i, j], 8)) for i, j in itertools.combinations(range(n), 2) if D[i, j] < 1e-6]
    cr = cross(X); flat = [(i, (i+1) % n, (i+2) % n, float(cr[i])) for i in range(n) if abs(cr[i]) < 1e-7]
    print(idx, 'margin', m, '| coincident pairs', coinc, '| zero-turn corners (consecutive triples)', flat)
    print('   points', np.round(X, 5).tolist())
