#!/usr/bin/env python3
"""Census of "Danzer-type" convex n-gons (22 Nov 2026, surplus ledger): strictly convex n-gons in which EVERY vertex
has at least three other vertices at one common distance (so every vertex has surplus L >= 1).
Erdos conjectured (1946) that no such polygon exists; Danzer found one with n = 9.  A counterexample to Erdos #982
must be of this type, so this is the first layer of the surplus question.

Built on iconv_sat.IWorker unchanged (encoding Enc + families G, X, O, Lambda filter, cores, numeric realisation),
with the reviewed lex cover and allmax=True (every realised pattern is recorded, blocked, and the search continues).
Extra clauses: for each vertex c, OR over triples u < v < w (all != c) of t(c,u,v,w), with t -> e(c;u,v), t -> e(c;v,w).
The property is invariant under the dihedral relabellings, so the lex cover stays complete.
A piece whose partition at vertex 0 has no class of size >= 3 is skipped (vertex 0 would have no triple).
usage: danzer_sat.py n outdir [--r r --W W]"""
import sys, os, time, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib')); sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import iconv_sat
from iconv_sat import IWorker, partitions


class DWorker(IWorker):
    def __init__(self, n, outdir, tag=''):
        super().__init__(n, 0, outdir, tag=tag, allmax=True, cover='lex')
        enc = self.enc; self.ntri = 0
        for c in range(n):
            others = [v for v in range(n) if v != c]; big = []
            for u, v, w in itertools.combinations(others, 3):
                t = enc.pool.id(('tri', c, u, v, w)); big.append(t); self.ntri += 1
                self.solver.add_clause([-t, enc.e(c, u, v)]); self.solver.add_clause([-t, enc.e(c, v, w)])
            self.solver.add_clause(big)


def main():
    n, outdir = int(sys.argv[1]), sys.argv[2]
    opt = lambda k, d=None: sys.argv[sys.argv.index(k) + 1] if k in sys.argv else d
    r, W = int(opt('--r', 0)), int(opt('--W', 1))
    t0 = time.time()
    w = DWorker(n, outdir, tag=f'.w{r}')
    allp = list(partitions(n - 1, n - 1, exact=False)); keep = w.enc.keep(allp)
    pieces = [(i, rg) for i, rg in enumerate(allp) if keep[i]]
    skipped = [(i, rg) for i, rg in pieces if max(rg.count(x) for x in set(rg)) < 3]
    pieces = [(i, rg) for i, rg in pieces if max(rg.count(x) for x in set(rg)) >= 3]
    mine = pieces[r::W]
    print(f'n={n} danzer census: pieces {len(pieces)} (+{len(skipped)} skipped: no triple at vertex 0); worker {r}/{W}: '
          f'{len(mine)}; triple vars {w.ntri}; tag {w.vtag}; build {time.time() - t0:.1f}s', flush=True)
    for j, (idx, rg) in enumerate(mine):
        if idx in w.done: continue
        if j % 20 == 0: w.load_lib()
        models, cpu = w.run_piece(idx, rg)
        if models or j % 100 == 0:
            print(f'piece {idx} {"".join(map(str, rg))}: {models} models, cpu {cpu:.1f}s; {w.stats}; wall {time.time() - t0:.0f}s', flush=True)
    print(f'DONE worker {r}: {w.stats}; wall {time.time() - t0:.0f}s', flush=True)


if __name__ == '__main__':
    main()
