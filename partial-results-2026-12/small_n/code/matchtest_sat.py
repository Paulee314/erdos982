#!/usr/bin/env python3
"""Exact small-n test of the MATCHING form of the 'seen' pairing rule (Erdos #982, 24 Nov 2026): can two units of
surplus be forced to share one payment?  SAT + CEGAR on iconv_sat.IWorker unchanged (same pipeline as pairtest_sat.py).

Setting.  A unit of surplus is a class C at a centre a (|C| >= 3 gives |C| - 2 units).  A payment for it is an ordered
pair (b, m) with m in C such that b sees m at a once-only distance.  The matching rule says the units can be matched
to distinct payments (this would give Sum L <= Sum s1, the sum conjecture, hence #982).  Hall's condition for TWO
units fails iff there are two units whose classes together have at most ONE payment.
Search target: a strictly convex n-gon with two distinct equidistant triples (a; u,v,w), (a'; u',v',w') -- two
different classes, or two triples inside one class of size >= 4 -- such that all pairs (b, m), m in the two
triples, are 'paired' (b sees m at a repeated distance) except for at most E exception slots (default E = 1).
Encoding (one-directional, every real violation is a model):
    paired(b, x) -> OR_{y != b, x} e(b; x, y)
    x_j(b, m), j < E : exception slot j is the pair (b, m); at most one pair per slot
    c1(s), c2(s)     : first / second chosen triple;  not both on the same s;  OR c1, OR c2
    c_i(s) -> e(a;u,v), e(a;v,w);  c_i(s) -> paired(b, m) OR x_0(b, m) OR ... for every m in {u,v,w}, b != m
Models are a superset of true Hall violations (a class larger than the chosen triples may have more payments), so
every REALISED polygon must be post-checked by a full matching computation (matchcheck.py).
0 realised and 0 survivors => no two units share a payment at this n (solver-only).
--exc 2 is the validation setting (two units, two payments: not a violation; realised polygons are expected).
usage: matchtest_sat.py n outdir [--r r --W W] [--exc E]"""
import sys, os, time, json, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib')); sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import iconv_sat
from iconv_sat import IWorker, partitions
from surplus_sat import SWorker


class MWorker(IWorker):
    handle_model = SWorker.handle_model            # same CEGAR step; mode 'minL' = record and block realised polygons

    def __init__(self, n, outdir, tag='', exc=1):
        self.mode, self.k = 'minL', 0
        super().__init__(n, 0, outdir, tag=tag, allmax=True, cover='lex')
        enc = self.enc; E = lambda c, x, y: enc.e(c, min(x, y), max(x, y)); add = self.solver.add_clause
        prd = {}
        for b in range(n):
            for x in range(n):
                if x == b: continue
                p = enc.pool.id(('paired', b, x)); prd[b, x] = p
                add([-p] + [E(b, x, y) for y in range(n) if y not in (b, x)])
        slots = []
        for j in range(exc):
            xs = {k: enc.pool.id(('exc', j) + k) for k in prd}
            for k1, k2 in itertools.combinations(sorted(xs), 2): add([-xs[k1], -xs[k2]])
            slots.append(xs)
        c1s, c2s = [], []
        for a in range(n):
            for u, v, w in itertools.combinations([x for x in range(n) if x != a], 3):
                c1 = enc.pool.id(('c1', a, u, v, w)); c2 = enc.pool.id(('c2', a, u, v, w)); c1s.append(c1); c2s.append(c2)
                add([-c1, -c2])
                for c in (c1, c2):
                    for lit in (E(a, u, v), E(a, v, w)): add([-c, lit])
                    for m in (u, v, w):
                        for b in range(n):
                            if b != m: add([-c, prd[b, m]] + [xs[b, m] for xs in slots])
        add(c1s); add(c2s)
        for i, c2 in enumerate(c2s):               # symmetry: the second triple comes later in the list than the first
            pass
        self.allth = c1s + c2s; self.NS = len(c1s)

    def card_assump(self):
        return []


def main():
    n, outdir = int(sys.argv[1]), sys.argv[2]
    opt = lambda k, d=None: sys.argv[sys.argv.index(k) + 1] if k in sys.argv else d
    r, W = int(opt('--r', 0)), int(opt('--W', 1)); t0 = time.time()
    exc = int(opt('--exc', 1))
    w = MWorker(n, outdir, tag=f'.w{r}', exc=exc)
    allp = list(partitions(n - 1, n - 1, exact=False)); keep = w.enc.keep(allp)
    pieces = [(i, rg) for i, rg in enumerate(allp) if keep[i]]; mine = pieces[r::W]
    print(f'n={n} matching test exc={exc}; pieces {len(pieces)} (worker {r}/{W}: {len(mine)}); triples {w.NS}; tag {w.vtag}; build {time.time() - t0:.1f}s', flush=True)
    for j, (idx, rg) in enumerate(mine):
        if idx in w.done: continue
        if j % 20 == 0: w.load_lib()
        models, cpu = w.run_piece(idx, rg)
        if models or j % 200 == 0:
            print(f'piece {idx} {"".join(map(str, rg))}: {models} models, cpu {cpu:.1f}s; {w.stats}; wall {time.time() - t0:.0f}s', flush=True)
    print(f'DONE worker {r}: {w.stats}; wall {time.time() - t0:.0f}s', flush=True)


if __name__ == '__main__':
    main()
