#!/usr/bin/env python3
"""Run danzer_sat on selected pieces only (by restricted-growth string).  usage: danzer_piece.py n outdir RG [RG ...]"""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib')); sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import danzer_sat
from iconv_sat import partitions
n, outdir, want = int(sys.argv[1]), sys.argv[2], set(sys.argv[3:])
w = danzer_sat.DWorker(n, outdir, tag='.p'); t0 = time.time()
allp = list(partitions(n - 1, n - 1, exact=False)); keep = w.enc.keep(allp)
for i, rg in enumerate(allp):
    s = ''.join(map(str, rg))
    if s in want:
        assert keep[i], 'piece not in the cover'
        models, cpu = w.run_piece(i, rg)
        print(f'piece {i} {s}: {models} models, cpu {cpu:.1f}s; {w.stats}; wall {time.time() - t0:.0f}s', flush=True)
print('DONE', w.stats, flush=True)
