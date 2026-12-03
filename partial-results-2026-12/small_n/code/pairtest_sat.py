#!/usr/bin/env python3
"""Exact small-n test of the pairing rule's single-class form (Erdos #982, 22 Nov 2026), by SAT + CEGAR on iconv_sat.IWorker unchanged.

Claim under test:  among any three vertices u, v, w equidistant from a fourth vertex a, at least one sees some distance exactly once.
A counterexample is a strictly convex n-gon with a, u, v, w such that |au| = |av| = |aw| and none of u, v, w has a once-only distance.
Encoding (one-directional, so every real counterexample is a model):
    paired(b, x) -> OR_{y != b, x} e(b; x, y)          (x shares its distance from b with some y)
    nos(b)       -> paired(b, x) for every x != b       (b has no once-only distance)
    sel(a,u,v,w) -> e(a;u,v), e(a;v,w), nos(u), nos(v), nos(w)
    OR over all (a; u < v < w) of sel.
The property is dihedrally invariant: lex cover, all pieces.  Census mode: every realised polygon is recorded and blocked.
0 realised and 0 survivors over all pieces  =>  the claim holds at n (solver-only).
--need k (default 3): require only k of u, v, w to lack a once-only distance; k = 2 is satisfiable (validation: two-ring hexagon).
--kind member (default): none of u, v, w SEES a once-only distance (refuted at n = 8, 23 Nov).
--kind seen: nobody sees u, v or w AT a once-only distance.   --kind touch: both, and the centre a is not involved either.
usage: pairtest_sat.py n outdir [--r r --W W] [--need k] [--kind member|seen|touch]"""
import sys, os, time, json, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib')); sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import iconv_sat
from iconv_sat import IWorker, partitions
from surplus_sat import SWorker


class PWorker(IWorker):
    handle_model = SWorker.handle_model            # same CEGAR step; mode 'minL' = record and block realised polygons

    def __init__(self, n, outdir, tag='', need=3, kind='member'):
        self.mode, self.k = 'minL', 0
        super().__init__(n, 0, outdir, tag=tag, allmax=True, cover='lex')
        enc = self.enc; E = lambda c, x, y: enc.e(c, min(x, y), max(x, y)); nos = {}
        for b in range(n):
            nos[b] = enc.pool.id(('nos', b))
            for x in range(n):
                if x == b: continue
                p = enc.pool.id(('paired', b, x))
                self.solver.add_clause([-p] + [E(b, x, y) for y in range(n) if y not in (b, x)])
                self.solver.add_clause([-nos[b], p])
        sels = []
        for a in range(n):
            for u, v, w in itertools.combinations([x for x in range(n) if x != a], 3):
                s = enc.pool.id(('sel', a, u, v, w)); sels.append(s)
                for lit in (E(a, u, v), E(a, v, w)): self.solver.add_clause([-s, lit])
                if kind in ('member', 'touch'):
                    trio = [nos[u], nos[v], nos[w]]      # at least `need` of the three have no once-only distance
                    for sub in itertools.combinations(trio, 4 - need): self.solver.add_clause([-s] + list(sub))
                if kind in ('seen', 'touch'):          # nobody sees u, v or w at a once-only distance
                    for x in (u, v, w):
                        for bb in range(n):
                            if bb != x: self.solver.add_clause([-s, enc.pool.id(('paired', bb, x))])
                if kind == 'touch':                    # ... and the centre is not involved in a once-only distance either
                    self.solver.add_clause([-s, nos[a]])
                    for bb in range(n):
                        if bb != a: self.solver.add_clause([-s, enc.pool.id(('paired', bb, a))])
        self.solver.add_clause(sels); self.allth = sels; self.NS = len(sels)

    def card_assump(self):
        return []


def main():
    n, outdir = int(sys.argv[1]), sys.argv[2]
    opt = lambda k, d=None: sys.argv[sys.argv.index(k) + 1] if k in sys.argv else d
    r, W = int(opt('--r', 0)), int(opt('--W', 1)); t0 = time.time()
    need = int(opt('--need', 3))
    kind = opt('--kind', 'member')
    w = PWorker(n, outdir, tag=f'.w{r}', need=need, kind=kind)
    allp = list(partitions(n - 1, n - 1, exact=False)); keep = w.enc.keep(allp)
    pieces = [(i, rg) for i, rg in enumerate(allp) if keep[i]]; mine = pieces[r::W]
    print(f'n={n} pairing test kind={kind} need={need}; pieces {len(pieces)} (worker {r}/{W}: {len(mine)}); sel vars {w.NS}; tag {w.vtag}; build {time.time() - t0:.1f}s', flush=True)
    for j, (idx, rg) in enumerate(mine):
        if idx in w.done: continue
        if j % 20 == 0: w.load_lib()
        models, cpu = w.run_piece(idx, rg)
        if models or j % 200 == 0:
            print(f'piece {idx} {"".join(map(str, rg))}: {models} models, cpu {cpu:.1f}s; {w.stats}; wall {time.time() - t0:.0f}s', flush=True)
    print(f'DONE worker {r}: {w.stats}; wall {time.time() - t0:.0f}s', flush=True)


if __name__ == '__main__':
    main()
