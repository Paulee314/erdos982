#!/usr/bin/env python3
"""Double check (22 Nov 2026): run m1_sat unchanged but with a different SAT solver (Glucose 4.1 instead of CaDiCaL 1.5.3).
usage: m1_sat_alt.py n T0 outdir [--mode M1|M2]   (same arguments as m1_sat.py)"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib')); sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import iconv_sat
from pysat.solvers import Glucose4
iconv_sat.Cadical153 = Glucose4
import m1_sat
print('solver:', iconv_sat.Cadical153.__name__, flush=True)
m1_sat.main()
