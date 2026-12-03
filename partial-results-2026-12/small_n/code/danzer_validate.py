#!/usr/bin/env python3
"""No-over-pruning test for danzer_sat.py: a known Danzer-type polygon (JSON with 'P': [[x, y], ...] in cyclic order) must be
SAT with all its equality literals fixed (a) in the bare encoding + triple clauses for every dihedral relabelling, and
(b) inside the lex cover (piece units + sym_compact) for at least one relabelling.   usage: danzer_validate.py FILE.json"""
import sys, os, json, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib')); sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import danzer_sat
P0 = [tuple(p) for p in json.load(open(sys.argv[1]))['P']]; n = len(P0)
w = danzer_sat.DWorker(n, os.path.join(HERE, '..', '..', 'danzer', f'val_{os.getpid()}'))
enc = w.enc
def d2(P, a, b): return (P[a][0]-P[b][0])**2 + (P[a][1]-P[b][1])**2
def rg_of(P):
    lab = []; reps = []
    for v in range(1, n):
        for i, r in enumerate(reps):
            if abs(d2(P, 0, v) - d2(P, 0, r)) < 1e-8: lab.append(i); break
        else: reps.append(v); lab.append(len(reps) - 1)
    return tuple(lab)
base_ok = cover_ok = kept = 0; pieces = set()
rels = []
for k in range(n):
    Q = P0[k:] + P0[:k]; rels.append(Q); rels.append([Q[0]] + Q[1:][::-1])
for i, P in enumerate(rels):
    lits = [l if abs(d2(P, c, u) - d2(P, c, v)) < 1e-8 else -l for (c, u, v), l in zip(enc.local, enc.lits)]
    r1 = w.solver.solve(assumptions=lits); base_ok += bool(r1)
    rg = rg_of(P)
    if enc.keep([rg])[0]:
        kept += 1
        act = enc.pool.id(('valact', i))
        for cl in enc.sym_compact(rg): w.solver.add_clause(cl + [-act])
        units = [c[0] for c in enc.unit_clauses(rg)]
        r2 = w.solver.solve(assumptions=lits + units + [act])
        if r2: cover_ok += 1; pieces.add(''.join(map(str, rg)))
        w.solver.add_clause([-act])
print(f'n={n}: equalities {sum(1 for (c,u,v) in enc.local if abs(d2(P0,c,u)-d2(P0,c,v))<1e-8)}; bare encoding SAT for {base_ok}/{len(rels)} relabellings; '
      f'kept by mirror rule {kept}; SAT inside the lex cover for {cover_ok}; piece(s) {sorted(pieces)}')
