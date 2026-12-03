#!/usr/bin/env python3
"""Numeric certification (mpmath) of realised polygons for M1/M2: take the best record (max obj) of a run's realised*
files, re-polish its equality pattern at 110 digits (Gauss-Newton from the stored 60-digit point), then report:
max residual of the claimed equalities, the smallest gap between distinct squared distances at each apex (relative),
the strict-convexity margin, per-vertex I(a), Isum, M1 = Isum - max, M2 = Isum - top2.  Evidence, not an exact proof.
usage: certify_m.py rundir [more rundirs...]"""
import sys, os, json, glob
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import mpmath as mp
import realise

DIG = 110


def certify(rec):
    n = len(rec['P'])
    mp.mp.dps = DIG
    P = [(mp.mpf(x), mp.mpf(y)) for x, y in rec['P']]
    # normalise p0=(0,0), p1=(1,0) (realise already does) and rebuild the pattern from the 60-digit point with tol 1e-40
    d = lambda Q, a, b: (Q[a][0] - Q[b][0]) ** 2 + (Q[a][1] - Q[b][1]) ** 2
    eqs = [(c, u, v) for c in range(n) for u in range(n) for v in range(u + 1, n)
           if c not in (u, v) and abs(d(P, c, u) - d(P, c, v)) < mp.mpf(10) ** -40]
    z = [t for p in P[2:] for t in p]
    x, res = realise.polish(n, eqs, z, digits=DIG, iters=80)
    mp.mp.dps = DIG
    Q = [(mp.mpf(0), mp.mpf(0)), (mp.mpf(1), mp.mpf(0))] + [(x[2 * i], x[2 * i + 1]) for i in range(n - 2)]
    eqres = max([abs(d(Q, c, u) - d(Q, c, v)) for c, u, v in eqs] or [mp.mpf(0)])
    eqset = set(eqs)
    gap = min(abs(d(Q, c, u) - d(Q, c, v)) / max(d(Q, c, u), d(Q, c, v)) for c in range(n) for u in range(n)
              for v in range(u + 1, n) if c not in (u, v) and (c, u, v) not in eqset)
    cm = realise.convex_margin(Q)
    per = [sum(1 for (c2, u, v) in eqs if c2 == c) for c in range(n)]
    s = sorted(per, reverse=True)
    return dict(n=n, eqs=len(eqs), eq_residual=mp.nstr(eqres, 5), min_rel_gap_noneq=mp.nstr(gap, 8),
                convex_margin=mp.nstr(cm, 8), per=per, Isum=sum(per), M1=sum(per) - s[0], M2=sum(per) - s[0] - s[1],
                P=[[mp.nstr(a, 55), mp.nstr(b, 55)] for a, b in Q])


for rd in sys.argv[1:]:
    recs = []
    for fn in glob.glob(os.path.join(rd, 'realised*')):
        for line in open(fn):
            if line.strip(): recs.append(json.loads(line))
    if not recs: print(rd, 'no realised records'); continue
    best = max(recs, key=lambda r: r['obj'])
    out = certify(best)
    out['run'] = rd; out['mode'] = best.get('mode'); out['pattern'] = best['pattern']
    print(json.dumps(out), flush=True)
