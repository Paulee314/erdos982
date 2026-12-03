# For patterns with exact real (non-convex) solutions: try hard to find a STRICTLY CONVEX realisation.
# Equalities as hard-ish residuals (weight 1e3) + hinge on the orientation cross products and on point separation.
# Reports per pattern: best max-equality-residual among runs that end strictly convex, and the best convexity margin
# among runs whose equalities hold to 1e-10 (negative = never convex).  Run inside runs/apexbal/match.
import numpy as np, ast, sys
from scipy.optimize import least_squares
from multiprocessing import Pool
sys.path.insert(0, '.')
from realize_any import eqs_of
def run(args):
    idx, p, starts, seed = args; n = len(p); E = eqs_of(p); rng = np.random.default_rng(seed)
    def cross(Y): return np.array([np.cross(Y[(i+1)%n]-Y[i], Y[(i+2)%n]-Y[(i+1)%n]) for i in range(n)])
    def eq(Y):
        d = lambda a, b: ((Y[a]-Y[b])**2).sum()
        return np.array([d(v, x)-d(v, y) for v, x, y in E] + [d(0, 1)-1.0, Y[0, 0], Y[0, 1], Y[1, 1]])
    best_conv_eq = 9.0; best_margin_exact = -9.0; keep = None
    for t in range(starts):
        ang = np.sort(rng.uniform(0, 2*np.pi, n)); rad = 1 + rng.normal(0, 0.1, n)
        X = np.c_[rad*np.cos(ang), rad*np.sin(ang)]; X -= X[0]; c, s = X[1]/np.linalg.norm(X[1]); X = (X @ np.array([[c, s], [-s, c]]).T)/np.linalg.norm(X[1])
        for mg in (0.02, 0.005, 0.0):
            f = lambda z, mg=mg: np.r_[1e3*eq(z.reshape(n, 2)), np.minimum(cross(z.reshape(n, 2)) - mg, 0)*10]
            sol = least_squares(f, X.ravel(), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=3000); X = sol.x.reshape(n, 2)
        e = np.abs(eq(X)).max(); cr = cross(X); m = cr.min()
        if m > 1e-7 and e < best_conv_eq: best_conv_eq = e; keep = X.copy() if e < 1e-10 else keep
        if e < 1e-10 and m > best_margin_exact: best_margin_exact = m
    out = dict(idx=idx, best_convex_eq=float(best_conv_eq), best_margin_exact=float(best_margin_exact))
    if keep is not None: out['P'] = keep.tolist()
    return out
if __name__ == '__main__':
    pats = [l.split() for l in open(sys.argv[1]) if l.strip()]; ids = [int(x) for x in sys.argv[3].split(',')] if len(sys.argv) > 3 else range(len(pats))
    with Pool(2) as pool:
        for r in pool.imap(run, [(i, pats[i], int(sys.argv[2]), 1000+i) for i in ids]): print(r, flush=True)
