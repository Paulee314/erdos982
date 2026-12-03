#!/usr/bin/env python3
"""Claude 2026-11-09 (Paul OK 14:57 CT): numeric pre-screen for patterns the exact tools cannot kill quickly.

dead(n, eqs) -> True if, from `starts` random starts, Levenberg-Marquardt on the distance equalities ALONE (no convexity
requirement) finds no solution with all n points distinct.  This is NUMERIC EVIDENCE ONLY, never a proof: a pattern
screened out here is still recorded as a SURVIVOR (tagged SURVIVOR-numdead) and the run's claim stays conditional on
resolving it exactly.  The screen only decides whether to spend ~4 minutes of Singular + realisation attempts on it now.
If any genuine-looking solution exists (convex or not) it returns False and the normal pipeline runs."""
import math, random
import numpy as np
from scipy.optimize import least_squares
import realise

def _eq_only(z, n, eqs):
    P = realise._unpack(z, n); D = ((P[:, None, :] - P[None, :, :]) ** 2).sum(-1)
    f = [D[c, u] - D[c, v] for c, u, v in eqs]
    return np.array(f + [0.0] * max(0, 2 * n - 4 - len(f)))     # pad: LM needs at least as many residuals as unknowns

def dead(n, eqs, starts=40, seed=11):
    rng = random.Random(seed)
    for t in range(starts):
        z0 = realise._start(n, rng) if t % 2 == 0 else np.array([rng.uniform(-1.5, 1.5) for _ in range(2 * n - 4)])
        try:
            r = least_squares(_eq_only, z0, args=(n, eqs), method='lm', max_nfev=3000, xtol=1e-15, ftol=1e-15)
        except Exception:
            continue
        if float((r.fun ** 2).sum()) > 1e-16: continue
        P = realise._unpack(r.x, n)
        if min(math.dist(P[a], P[b]) for a in range(n) for b in range(a + 1, n)) > 1e-3:
            return False          # a solution with distinct points exists: let the full pipeline look at it
    return True
