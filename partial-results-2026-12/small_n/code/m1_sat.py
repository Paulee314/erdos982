#!/usr/bin/env python3
"""M1(n) / M2(n) upper bounds by SAT + CEGAR, built on iconv_sat.IWorker (Erdos #982, hub-excluded isosceles count).

  M1(n) = max over strictly convex n-gons of  Isum - max_a I(a)
  M2(n) = max over strictly convex n-gons of  Isum - (two largest I(a))
where I(a) = sum over distance classes at a of C(m,2)  (= Z_a in iconv; equilateral triangles count once per apex).

Symmetry handling ("top-vertex cover", NOT the iconv lex cover):
  every real polygon can be rotated so that a vertex of maximum I sits at position 0, then reflected through vertex 0
  (k -> n-k, which keeps vertex 0 a top vertex) so that the restricted-growth string rg of vertex 0's distance partition
  satisfies rg <= mirror(rg).  The dihedral relabelling preserves strict convexity, cyclic order and every I(a), and all
  clause families of Enc / fams_v2 are dihedrally invariant.  So the pieces are {rg : rg <= mirror(rg)} (enc.keep), each
  piece fixes vertex 0's partition by units (so I(0) = A = apex(rg) exactly) and assumes I(c) <= A for c = 1..n-1.
  The iconv lex-leader clauses (sym_compact) are NOT added: they choose vertex 0 by lex order of partitions, which is
  incompatible with "vertex 0 is a top vertex".
  M1:  sum_{c != 0} I(c) >= T,  I(c) <= A.            Piece skipped if (n-1) A < T.
  M2:  for j = A, A-1, ...: I(c) <= j (c != 0) and sum_{c != 0} I(c) >= T + j.   (n-2) j >= T needed.
       (Exact: a polygon with M2-value >= T has j := its 2nd largest I with sum_{c!=0} I(c) >= T + j; conversely
       I(c) <= j for all c != 0 and sum_{c!=0} >= T + j give Isum - top2 >= sum_{c!=0} - j >= T.)
CEGAR: unchanged from iconv (Lambda/Farkas, Singular cores, whole-pattern saturation, numeric realisation); a realised
polygon has all the model's equalities, hence its true objective value is >= the model's (>= T), and T := value + 1.
usage: m1_sat.py n T0 outdir [--mode M1|M2] [--r r --W W] [--validate]"""
import sys, os, time, json, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib')); sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import iconv_sat
from iconv_sat import IWorker, v1, realise, partitions
from pysat.card import ITotalizer


def objval(per, mode):
    s = sorted(per, reverse=True)
    return sum(per) - s[0] - (s[1] if mode == 'M2' else 0)


class MWorker(IWorker):
    def __init__(self, n, T0, outdir, mode='M1', tag=''):
        self.mode = mode
        super().__init__(n, T0, outdir, tag=tag, cover='apex')
        enc = self.enc
        self.obj1 = [enc.e(c, u, v) for c in range(1, n) for u in range(n) for v in range(u + 1, n) if c not in (u, v)]
        self.N1 = len(self.obj1)
        tp = enc.pool.top
        self.otot = ITotalizer(lits=[-l for l in self.obj1], ubound=self.N1, top_id=tp)
        enc.pool.occupy(tp + 1, self.otot.top_id); enc.pool.top = self.otot.top_id
        self.solver.append_formula(self.otot.cnf.clauses)
        self.T = T0; self.sync_T()

    def target_assump(self, t):
        k = self.N1 - t
        if k < 0: return None
        return [-self.otot.rhs[k]] if k < len(self.otot.rhs) else []

    def jrange(self, A):
        n = self.n
        if self.mode == 'M1':
            return [A] if (n - 1) * A >= self.T else []
        return [j for j in range(A, -1, -1) if (n - 2) * j >= self.T]

    def handle_model(self, idx, m):
        enc, n = self.enc, self.n
        tm = time.time(); st = enc.structure(m); eqs = self.model_eqs(m)
        per_m = [sum(1 for u in range(n) for v in range(u + 1, n) if c not in (u, v) and enc.e(c, u, v) in m) for c in range(n)]
        cnt = objval(per_m, self.mode)
        if self.lf is not None:
            r = self.lf.check(m)
            if r is not None:
                clause, rec, tier = r; rec['piece'] = idx
                self.flam.write(json.dumps(rec) + '\n'); self.flam.flush()
                self.solver.add_clause(clause); self.stats['lam'] += 1; self.logblock('lambda', idx, clause)
                self.fmodels.write(f'{st} | piece {idx} lambda-{tier} ({len(clause)} lits) cnt={cnt} T={self.T} '
                                   f't={time.time() - tm:.1f}\n'); self.fmodels.flush()
                return
        kind, lits, info = self.find_core(eqs)
        if kind is None:
            if v1.whole_dead(n, eqs):
                self.stats['big'] += 1; self.fbig.write(st + '\n'); self.fbig.flush()
                cl_ = [-x for x in enc.lits if x in m]; self.solver.add_clause(cl_); kind = 'big'
                self.logblock('big', idx, cl_)
            else:
                res = realise.realise(n, eqs, tries=60)
                if res is not None:
                    P, Z, per, neq = res
                    self.stats['real'] += 1
                    obj = objval(per, self.mode)
                    self.freal.write(json.dumps({'obj': obj, 'mode': self.mode, 'Z': Z, 'per': per, 'equilateral': neq,
                                                 'model_cnt': cnt, 'piece': idx, 'pattern': st,
                                                 'P': [[mp_str(a), mp_str(b)] for a, b in P]}) + '\n'); self.freal.flush()
                    print(f'  REALISED {self.mode}={obj} Z={Z} per={per} (model {cnt}) piece {idx}: {st}', flush=True)
                    kind = f'REALISED obj={obj}'
                    self.T = max(self.T, obj + 1)
                else:
                    self.stats['surv'] += 1; self.fsurv.write(st + f' | piece {idx} cnt={cnt}\n'); self.fsurv.flush()
                    self.solver.add_clause(enc.block_clause(m)); kind = 'SURVIVOR'
                    self.logblock('SURVIVOR', idx, enc.block_clause(m))
        else:
            self.solver.add_clause([-x for x in lits]); self.logblock('core-' + kind, idx, [-x for x in lits])
        self.fmodels.write(f'{st} | piece {idx} {kind} {info} cnt={cnt} T={self.T} t={time.time() - tm:.1f}\n')
        self.fmodels.flush()

    def run_piece(self, idx, rg):
        enc, n = self.enc, self.n
        t0 = time.process_time(); act = enc.pool.id(('act', idx))
        units = [c[0] for c in enc.unit_clauses(rg)]
        A = v1.apex_of(rg)
        models = 0
        for j in range(A, -1, -1):
            if j not in self.jrange(A): continue
            cap = [-self.vtot[c].rhs[j] for c in range(1, n) if j < len(self.vtot[c].rhs)]
            while True:
                if j not in self.jrange(A): break
                ca = self.target_assump(self.T + (j if self.mode == 'M2' else 0))
                if ca is None: break
                if not self.solver.solve(assumptions=units + cap + [act] + ca): break
                m = set(l for l in self.solver.get_model() if l > 0); models += 1; self.stats['models'] += 1
                self.handle_model(idx, m)
            if self.mode == 'M1': break
        self.solver.add_clause([-act])
        cpu = time.process_time() - t0
        self.fdone.write(f'{idx} {"".join(map(str, rg))} {self.T} {models} {cpu:.2f} ver={self.vtag} cover=top-{self.mode}\n')
        self.fdone.flush()
        return models, cpu


def mp_str(x):
    import mpmath as mp
    return mp.nstr(x, 60)


def validate(n, mode):
    """no-over-pruning test: real strictly convex polygons (relabelled to the top-vertex frame) must be SAT with all their
    equality literals fixed, in their piece, at T = their true objective value."""
    import math, random, mpmath as mp
    mp.mp.dps = 60
    out = []
    def norm(P):
        # rotate a top vertex to 0, then reflect through 0 if rg > mirror(rg)
        Z, per, neq = realise.analyse(P)
        a = max(range(n), key=lambda c: per[c]); P = P[a:] + P[:a]
        return P
    def rg_of(P, enc):
        d = lambda a, b: (P[a][0] - P[b][0]) ** 2 + (P[a][1] - P[b][1]) ** 2
        lab = []; reps = []
        for v in range(1, n):
            for i, r in enumerate(reps):
                if abs(d(0, v) - d(0, r)) < mp.mpf(10) ** -30: lab.append(i); break
            else: reps.append(v); lab.append(len(reps) - 1)
        return tuple(lab)
    polys = []
    # regular n-gon, and subsets of regular N-gons (+ centre), random convex
    for N in range(n, n + 13):
        for _ in range(6):
            S = sorted(random.Random(N * 100 + _).sample(range(N), n)) if N > n else list(range(n))
            polys.append([(mp.cos(2 * mp.pi * k / N), mp.sin(2 * mp.pi * k / N)) for k in S])
    for N in range(6, 30, 6):
        k = N // 2
        if k >= n - 1: polys.append([(mp.mpf(0), mp.mpf(0))] + [(mp.cos(2 * mp.pi * t / N), mp.sin(2 * mp.pi * t / N)) for t in range(n - 1)])
    extra = os.environ.get('VALPOLYS')
    if extra:
        for line in open(extra):
            d = json.loads(line)
            if len(d['P']) == n: polys.append([(mp.mpf(x), mp.mpf(y)) for x, y in d['P']])
    w = MWorker(n, 1, os.path.join(HERE, '..', 'val', f'm1val_{n}_{mode}_{os.getpid()}'), mode=mode)
    enc = w.enc; ok = bad = 0
    for P in polys:
        if realise.convex_margin(P) <= 0: continue
        P = norm(P)
        rg = rg_of(P, enc)
        if not enc.keep([rg])[0]:
            P = [P[0]] + P[1:][::-1]; rg = rg_of(P, enc)
        assert enc.keep([rg])[0]
        Z, per, neq = realise.analyse(P); val = objval(per, mode)
        d = lambda a, b: (P[a][0] - P[b][0]) ** 2 + (P[a][1] - P[b][1]) ** 2
        lits = [l if abs(d(c, u) - d(c, v)) < mp.mpf(10) ** -30 else -l for (c, u, v), l in zip(enc.local, enc.lits)]
        A = v1.apex_of(rg); assert A == per[0], (A, per)
        j = A if mode == 'M1' else sorted(per[1:], reverse=True)[0]
        cap = [-w.vtot[c].rhs[j] for c in range(1, n) if j < len(w.vtot[c].rhs)]
        units = [c[0] for c in enc.unit_clauses(rg)]
        r = w.solver.solve(assumptions=lits + units + cap + w.target_assump(val + (j if mode == 'M2' else 0)))
        r2 = w.solver.solve(assumptions=lits + units + cap + w.target_assump(val + 1 + (j if mode == 'M2' else 0)))
        if r and not r2: ok += 1
        else: bad += 1; print('BAD', r, r2, per, val)
    print(f'validate n={n} {mode}: ok {ok} bad {bad}', flush=True)


def main():
    n, T0, outdir = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    opt = lambda k, d=None: sys.argv[sys.argv.index(k) + 1] if k in sys.argv else d
    mode = opt('--mode', 'M1')
    if '--validate' in sys.argv: validate(n, mode); return
    r, W = int(opt('--r', 0)), int(opt('--W', 1))
    t0 = time.time()
    w = MWorker(n, T0, outdir, mode=mode, tag=f'.w{r}')
    allp = list(partitions(n - 1, n - 1, exact=False)); keep = w.enc.keep(allp)
    pieces = [(i, rg) for i, rg in enumerate(allp) if keep[i] and w.jrange(v1.apex_of(rg))]
    mine = pieces[r::W]
    print(f'n={n} mode={mode} T0={T0} T={w.T} N1={w.N1} pieces {len(pieces)} (worker {r}/{W}: {len(mine)}); '
          f'clauses {len(w.enc.clauses)}; fams {w.famcounts}; tag {w.vtag}; build {time.time() - t0:.1f}s', flush=True)
    for j, (idx, rg) in enumerate(mine):
        if idx in w.done: continue
        if j % 10 == 0: w.load_lib(); w.sync_T()
        if not w.jrange(v1.apex_of(rg)): continue
        models, cpu = w.run_piece(idx, rg)
        if models or j % 100 == 0:
            print(f'piece {idx} {"".join(map(str, rg))} A={v1.apex_of(rg)}: {models} models, cpu {cpu:.1f}s; T={w.T}; '
                  f'{w.stats}; lib {len(w.lib)}; wall {time.time() - t0:.0f}s', flush=True)
    print(f'DONE worker {r}: final T={w.T} (UNSAT at T for all my pieces if no survivors); {w.stats}; '
          f'wall {time.time() - t0:.0f}s', flush=True)


if __name__ == '__main__':
    main()
