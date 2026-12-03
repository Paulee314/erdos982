#!/usr/bin/env python3
"""How many genuinely different angle arguments exclude the matching-test candidates? (24 Nov 2026)
Reads lambda.w* certificates of a run, canonicalises each core (set of facts |cu| rel |cv|) under the 2n rotations
and reflections of the corner labels, and counts distinct cores.  usage: minecores.py n rundir [nproc]"""
import sys, json, glob, os, collections
from multiprocessing import Pool
def canon(n, core):
    best = None
    for s in (1, -1):
        for k in range(n):
            g = lambda x: (s * x + k) % n
            lits = []
            for c, u, v, rel in core:
                a, b = g(u), g(v)
                if rel == '=': a, b = min(a, b), max(a, b)
                elif rel == '>': a, b, rel = b, a, '<'
                lits.append((g(c), a, b, rel))
            t = tuple(sorted(lits))
            if best is None or t < best: best = t
    return best
def work(args):
    n, f = args; C = collections.Counter()
    for line in open(f):
        try: d = json.loads(line)
        except Exception: continue
        C[canon(n, d['core'])] += 1
    return C
if __name__ == '__main__':
    n, rd = int(sys.argv[1]), sys.argv[2]; nproc = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    files = sorted(glob.glob(os.path.join(rd, 'lambda.w*')))
    with Pool(nproc) as p: parts = p.map(work, [(n, f) for f in files])
    C = collections.Counter()
    for c in parts: C.update(c)
    tot = sum(C.values()); print(f'n={n} certificates {tot} distinct cores up to symmetry {len(C)}')
    mc = C.most_common(); cum = 0; marks = {1, 10, 100, 1000, 10000}
    for i, (c, k) in enumerate(mc, 1):
        cum += k
        if i in marks or i == len(mc): print(f'  top {i}: cover {cum} = {100 * cum / tot:.1f}%')
    sz = collections.Counter(len(c) for c in C); print('  core size -> distinct cores:', dict(sorted(sz.items())))
    szw = collections.Counter(); 
    for c, k in C.items(): szw[len(c)] += k
    print('  core size -> certificates:', dict(sorted(szw.items())))
    nv = collections.Counter(len({x for l in c for x in l[:3]}) for c in C); print('  corners involved -> distinct cores:', dict(sorted(nv.items())))
    na = collections.Counter(len({l[0] for l in c}) for c in C); print('  centres involved -> distinct cores:', dict(sorted(na.items())))
    print('  most common cores:')
    for c, k in mc[:8]: print('   ', k, [list(l) for l in c])
    json.dump([[k, [list(l) for l in c]] for c, k in mc], open(rd.rstrip('/') + '_cores_canonical.json', 'w'))
