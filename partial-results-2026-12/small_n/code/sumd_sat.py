#!/usr/bin/env python3
"""Exact small-n test of the Erdos-Fishburn sum conjecture  sum_a d(a) >= C(n,2)  (d(a) = distinct distances at vertex a),
by SAT + CEGAR on iconv_sat.IWorker unchanged (22 Nov 2026).  Built from surplus_sat.py.

Encoding: nf(c, v) -> "v is not the first member (by index) of its distance class at c":
    nf(c,v) -> OR_{u < v} e(c;u,v).
In a real polygon #{(c,v) : v not first in its class at c} = n(n-1) - sum_c d(c); setting nf truthfully satisfies the clauses, and in
any model #{nf true} <= that count for the model's equality pattern.  Constraint: #{nf true} >= T.
  T = C(n,2) + 1  <=>  sum d <= C(n,2) - 1: a counterexample to the sum conjecture.   (0 realised, 0 survivors => conjecture holds at n)
  T = C(n,2)      <=>  sum d <= C(n,2): also finds the tie polygons (validation that nothing is over-pruned).
After a realisation with n(n-1) - sum d = S the threshold is raised to S + 1.  The property is dihedrally invariant: lex cover.
usage: sumd_sat.py n T0 outdir [--r r --W W] [--only RG,RG,...]"""
import sys, os, time, json, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib')); sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import iconv_sat
from iconv_sat import IWorker, v1, realise, partitions
from pysat.card import ITotalizer
from surplus_sat import ledger


class SWorker(IWorker):
    def __init__(self, n, T0, outdir, tag=''):
        self.mode = 'sumd'
        super().__init__(n, T0, outdir, tag=tag, allmax=False, cover='lex')
        enc = self.enc; allth = []
        for c in range(n):
            others = [v for v in range(n) if v != c]
            for v in others[1:]:
                nf = enc.pool.id(('nf', c, v))
                self.solver.add_clause([-nf] + [enc.e(c, u, v) for u in others if u < v]); allth.append(nf)
        self.allth = allth; self.NS = len(allth)
        tp = enc.pool.top
        self.stot = ITotalizer(lits=[-l for l in allth], ubound=self.NS, top_id=tp)
        enc.pool.occupy(tp + 1, self.stot.top_id); enc.pool.top = self.stot.top_id
        self.solver.append_formula(self.stot.cnf.clauses)

    def card_assump(self):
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
                    led = ledger(P); sumd = sum(x[0] for x in led); obj = n * (n - 1) - sumd
                    import mpmath as mp
                    self.freal.write(json.dumps({'obj': obj, 'sumd': sumd, 'binom': n * (n - 1) // 2, 'mode': self.mode, 'Z': Z, 'per': per, 'equilateral': neq, 'ledger': led,
                                                 'model_cnt': cnt, 'piece': idx, 'pattern': st,
                                                 'P': [[mp.nstr(a, 40), mp.nstr(b, 40)] for a, b in P]}) + '\n'); self.freal.flush()
                    print(f'  REALISED sum d={sumd} (C(n,2)={n * (n - 1) // 2}; {"COUNTEREXAMPLE TO THE SUM CONJECTURE" if sumd < n * (n - 1) // 2 else "tie" if sumd == n * (n - 1) // 2 else "above"}) Z={Z} (d,L,s1)={led} (model {cnt}) piece {idx}: {st}', flush=True)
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



def main():
    n, T0, outdir = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    opt = lambda k, d=None: sys.argv[sys.argv.index(k) + 1] if k in sys.argv else d
    r, W = int(opt('--r', 0)), int(opt('--W', 1))
    t0 = time.time()
    w = SWorker(n, T0, outdir, tag=f'.w{r}')
    allp = list(partitions(n - 1, n - 1, exact=False)); keep = w.enc.keep(allp)
    pieces = [(i, rg) for i, rg in enumerate(allp) if keep[i]]
    if opt('--only'): pieces = [(i, rg) for i, rg in pieces if ''.join(map(str, rg)) in opt('--only').split(',')]
    mine = pieces[r::W]
    print(f'n={n} mode=sumd T0={T0} T={w.T} (C(n,2)={n * (n - 1) // 2}) pieces {len(pieces)} (worker {r}/{W}: {len(mine)}); nf vars {w.NS}; tag {w.vtag}; '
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
