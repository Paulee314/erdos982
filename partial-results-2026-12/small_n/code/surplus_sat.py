#!/usr/bin/env python3
"""Exact small-n surplus questions by SAT + CEGAR, on iconv_sat.IWorker unchanged (Erdos #982 surplus ledger, 22 Nov 2026).

For a vertex c of a strictly convex n-gon, the surplus is L(c) = sum over distance classes of size s >= 3 of (s - 2).
Encoding: th(c, v) -> "v is at least the third member (by index) of its class at c":
    th(c,v) -> OR_{u < u' < v} t(c,u,u',v),   t(c,u,u',v) -> e(c;u,v), t(c,u,u',v) -> e(c;u',v).
In any real polygon L(c) = #{v : v is third-or-later in its class}, so setting th truthfully satisfies the clauses, and in any
model #{v : th(c,v)} <= L(c) of the model's equality pattern.  The property is dihedrally invariant: lex cover.

modes
  --mode total   maximise S = sum_c L(c): find polygons with S >= T, raise T after each realisation (T0 from the command line).
  --mode minL --k K   census of polygons with L(c) >= K at EVERY vertex (allmax: record, block, continue).  K = 1 is danzer_sat.
usage: surplus_sat.py n T0 outdir --mode total|minL [--k K] [--r r --W W] [--only RG,RG,...]"""
import sys, os, time, json, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib')); sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import iconv_sat
from iconv_sat import IWorker, v1, realise, partitions
from pysat.card import ITotalizer


def ledger(P):
    """per-vertex (d, L, s1) from high-precision coordinates"""
    import mpmath as mp
    n = len(P); out = []
    for a in range(n):
        ds = sorted((P[a][0] - P[j][0]) ** 2 + (P[a][1] - P[j][1]) ** 2 for j in range(n) if j != a); cl = [1]
        for i in range(1, len(ds)):
            if abs(ds[i] - ds[i - 1]) < mp.mpf(10) ** -25 * (1 + abs(ds[i])): cl[-1] += 1
            else: cl.append(1)
        out.append((len(cl), sum(s - 2 for s in cl if s >= 3), cl.count(1)))
    return out


class SWorker(IWorker):
    def __init__(self, n, T0, outdir, mode='total', k=1, tag=''):
        self.mode, self.k = mode, k
        super().__init__(n, T0, outdir, tag=tag, allmax=(mode == 'minL'), cover='lex')
        enc = self.enc; self.th = {}; allth = []
        for c in range(n):
            others = [v for v in range(n) if v != c]; row = []
            for v in others[2:]:
                th = enc.pool.id(('th', c, v)); ts = []
                for u, u2 in itertools.combinations([w for w in others if w < v], 2):
                    t = enc.pool.id(('t3', c, u, u2, v)); ts.append(t)
                    self.solver.add_clause([-t, enc.e(c, u, v)]); self.solver.add_clause([-t, enc.e(c, u2, v)])
                self.solver.add_clause([-th] + ts); row.append(th); self.th[(c, v)] = th
            allth += row
            if mode == 'minL':      # at least k of row true  <=>  at most len(row) - k of the negations true
                tp = enc.pool.top
                tt = ITotalizer(lits=[-l for l in row], ubound=len(row), top_id=tp)
                enc.pool.occupy(tp + 1, tt.top_id); enc.pool.top = tt.top_id
                self.solver.append_formula(tt.cnf.clauses)
                m = len(row) - k
                if m < 0: self.solver.add_clause([])
                elif m < len(tt.rhs): self.solver.add_clause([-tt.rhs[m]])
        self.allth = allth; self.NS = len(allth)
        if mode == 'total':
            tp = enc.pool.top
            self.stot = ITotalizer(lits=[-l for l in allth], ubound=self.NS, top_id=tp)
            enc.pool.occupy(tp + 1, self.stot.top_id); enc.pool.top = self.stot.top_id
            self.solver.append_formula(self.stot.cnf.clauses)

    def card_assump(self):
        if self.mode == 'minL': return []
        m = self.NS - self.T
        if m < 0: return None
        return [-self.stot.rhs[m]] if m < len(self.stot.rhs) else []

    def handle_model(self, idx, m):
        enc, n = self.enc, self.n
        tm = time.time(); st = enc.structure(m); eqs = self.model_eqs(m)
        cnt = sum(1 for l in self.allth if l in m)
        if self.lf is not None:
            r = self.lf.check(m)
            if r is not None:
                clause, rec, tier = r; rec['piece'] = idx
                self.flam.write(json.dumps(rec) + '\n'); self.flam.flush()
                self.solver.add_clause(clause); self.stats['lam'] += 1; self.logblock('lambda', idx, clause)
                self.fmodels.write(f'{st} | piece {idx} lambda-{tier} ({len(clause)} lits) cnt={cnt} T={self.T} t={time.time() - tm:.1f}\n'); self.fmodels.flush()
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
                    led = ledger(P); obj = sum(x[1] for x in led)
                    import mpmath as mp
                    self.freal.write(json.dumps({'obj': obj, 'mode': self.mode, 'Z': Z, 'per': per, 'equilateral': neq, 'ledger': led,
                                                 'model_cnt': cnt, 'piece': idx, 'pattern': st,
                                                 'P': [[mp.nstr(a, 40), mp.nstr(b, 40)] for a, b in P]}) + '\n'); self.freal.flush()
                    print(f'  REALISED S={obj} Z={Z} (d,L,s1)={led} (model {cnt}) piece {idx}: {st}', flush=True)
                    kind = f'REALISED obj={obj}'
                    if self.mode == 'minL':
                        self.solver.add_clause(enc.block_clause(m)); self.logblock('allmax-realised', idx, enc.block_clause(m))
                    else: self.T = max(self.T, obj + 1)
                else:
                    self.stats['surv'] += 1; self.fsurv.write(st + f' | piece {idx} cnt={cnt}\n'); self.fsurv.flush()
                    self.solver.add_clause(enc.block_clause(m)); kind = 'SURVIVOR'
                    self.logblock('SURVIVOR', idx, enc.block_clause(m))
        else:
            self.solver.add_clause([-x for x in lits]); self.logblock('core-' + kind, idx, [-x for x in lits])
        self.fmodels.write(f'{st} | piece {idx} {kind} {info} cnt={cnt} T={self.T} t={time.time() - tm:.1f}\n')
        self.fmodels.flush()


def main():
    n, T0, outdir = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    opt = lambda k, d=None: sys.argv[sys.argv.index(k) + 1] if k in sys.argv else d
    mode, k = opt('--mode', 'total'), int(opt('--k', 1)); r, W = int(opt('--r', 0)), int(opt('--W', 1))
    t0 = time.time()
    w = SWorker(n, T0, outdir, mode=mode, k=k, tag=f'.w{r}')
    allp = list(partitions(n - 1, n - 1, exact=False)); keep = w.enc.keep(allp)
    pieces = [(i, rg) for i, rg in enumerate(allp) if keep[i]]
    if mode == 'minL':          # vertex 0 needs surplus >= k
        pieces = [(i, rg) for i, rg in pieces if sum(max(0, rg.count(x) - 2) for x in set(rg)) >= k]
    if opt('--only'): pieces = [(i, rg) for i, rg in pieces if ''.join(map(str, rg)) in opt('--only').split(',')]
    mine = pieces[r::W]
    print(f'n={n} mode={mode} k={k} T0={T0} T={w.T} pieces {len(pieces)} (worker {r}/{W}: {len(mine)}); th vars {w.NS}; tag {w.vtag}; '
          f'build {time.time() - t0:.1f}s', flush=True)
    for j, (idx, rg) in enumerate(mine):
        if idx in w.done: continue
        if j % 20 == 0: w.load_lib(); w.sync_T()
        models, cpu = w.run_piece(idx, rg)
        if models or j % 200 == 0:
            print(f'piece {idx} {"".join(map(str, rg))}: {models} models, cpu {cpu:.1f}s; T={w.T}; {w.stats}; wall {time.time() - t0:.0f}s', flush=True)
    print(f'DONE worker {r}: final T={w.T}; {w.stats}; wall {time.time() - t0:.0f}s', flush=True)


if __name__ == '__main__':
    main()
