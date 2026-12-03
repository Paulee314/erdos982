#!/bin/sh
# Check matching n=10 survivors not yet in the private near-miss list (runs on the Studio, 2 cores).
A=$ERDOS_ROOT/agent_runs/gmin/runs/apexbal; M=$A/match; PY=$ERDOS_ROOT/agent_runs/c4_studio/venv/bin/python
cd $M
grep -v '^#' $A/mining/match_n10_nearmisses.txt | cut -d'|' -f1 | sed 's/ *$//' | sort -u > known.txt
cat n10/surv.w* | cut -d'|' -f1 | sed 's/ *$//' | sort -u > all_now.txt
comm -13 known.txt all_now.txt > newchk.txt
echo "new $(wc -l < newchk.txt)" > newchk.status
nice -n 15 $PY killsurv.py newchk.txt > newchk.out 2>&1
$PY - <<'P'
import re
L=open('newchk.out').read().split('\n'); pats=[l.split() for l in open('newchk.txt') if l.strip()]
rest=[int(re.match(r'^(\d+) ',l).group(1)) for l in L if re.match(r'^(\d+) ',l) and 'DEAD' not in l and ' 0 strictly convex' not in l]
open('newchk_rest.txt','w').write('\n'.join(' '.join(pats[i]) for i in rest)+'\n')
open('newchk.status','a').write(f"dead {sum('DEAD' in l for l in L)} nonconvex {sum(' 0 strictly convex' in l for l in L)} undecided {len(rest)}\n")
P
sed 's/Pool(8)/Pool(2)/' realize_any.py > realize_any2.py
nice -n 15 $PY realize_sep.py newchk_rest.txt 120 > newchk_rest.out 2>&1
$PY - <<'P'
import ast
R=[ast.literal_eval(l) for l in open('newchk_rest.out') if l.startswith('{')]
open('newchk.status','a').write(f"realise checked {len(R)} exact convex {[r['idx'] for r in R if r['best_convex']<1e-10]} min residual {min([r['best_any'] for r in R] or [None])}\nDONE\n")
P
