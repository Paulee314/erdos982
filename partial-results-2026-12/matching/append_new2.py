# Append newchk results to the private near-miss list (run on the Studio inside runs/apexbal/match).
import re, ast, itertools, collections, sys
sys.path.insert(0, '.')
from killsurv import classes
def rh(p):
    cl = classes(p)
    for a, b in itertools.combinations(range(len(p)), 2):
        ca = [m for m in cl[a] if b in m]; cb = [m for m in cl[b] if a in m]
        if ca and cb:
            com = set(ca[0]) & set(cb[0])
            if len(com) >= 2: t = sorted(com)[:2]; return f"rhombus centres {a},{b} tips {t[0]},{t[1]}"
    return "no rhombus: two 3-classes sharing a corner"
pats = [l.split() for l in open('newchk.txt') if l.strip()]; L = open('newchk.out').read().split('\n')
rest = [l.split() for l in open('newchk_rest.txt') if l.strip()]
R = {' '.join(rest[r['idx']]): r for r in (ast.literal_eval(l) for l in open('newchk_rest.out') if l.startswith('{'))}
rows = []
for l in L:
    m = re.match(r'^(\d+) ', l)
    if not m: continue
    p = pats[int(m.group(1))]
    if 'DEAD' in l: how = 'exact: no configuration at all (Groebner basis {1})'
    elif ' 0 strictly convex' in l: how = 'exact: sub-configuration has real solutions, none convex'
    else: how = f"numerical, collapse forbidden: no real solution with corners at least 0.1 apart (best residual {R[' '.join(p)]['best_any']:.3f})"
    rows.append(f"{' '.join(p)} | {rh(p)} | {how}")
F = '../mining/match_n10_nearmisses.txt'
s = open(F).read().rstrip('\n') + '\n' + '\n'.join(rows) + '\n'
s = re.sub(r'\([\d,]+ distinct survivor patterns as of [^)]*\)', '(2675 distinct survivor patterns as of 26 Nov 15:50 CT, run 99.1% complete)', s)
open(F, 'w').write(s)
body = [x for x in s.split('\n') if x and not x.startswith('#')]
print(len(rows), len(body), collections.Counter(x.split(' | ')[2].split(':')[0] for x in body), collections.Counter(x.split(' | ')[1] for x in body).most_common())
