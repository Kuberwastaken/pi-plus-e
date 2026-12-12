"""Scale fit for Design B (p = d = n) at larger n, via the 2n x 2n block determinant
     det [[K1, R1], [-K2, R2 + x K2]]  (same primitive polynomial as the lattice determinant; checked for n <= 10 in designB.py).
   chi_n = monic normalisation = det(x - X), X = X_1 + X_2 rational n x n;   lead = denominator of chi_n.
   R_n = -log|chi_n(theta)| / log(lead):   the Catalan-type argument needs R_n > 1 (with room for b^n)."""
import sys, math, time
from common import *
from designB import block_det_poly, MODES, FAM

def hankel_baseline(fam, x_fn, n):
    K, R = FAM[fam]
    Rm = [[R(i + j) for j in range(n)] for i in range(n)]
    Qm = [[K(i + j) for j in range(n)] for i in range(n)]
    return report_poly(det_poly(Rm, Qm), x_fn)

import os
ns = [int(v) for v in os.environ.get('NS', '4,8,12,16,20,24,28,32').split(',')]
which = sys.argv[1:] or ['eg', 'ee', 'gg', 'base:E1', 'base:G1']
for mode in which:
    print(f"# {mode}:  n deg  log10|lead|  log10|chi(x)|  R   log10|p(x)|  S=-log10|p|/deg   chi/n^2  chi/(n^2 log10 n)  lead/n^2  lead/(n^2 log10 n)")
    for n in ns:
        t0 = time.time()
        if mode.startswith('base:'):
            fam = mode[5:]
            x_fn = {'Em': (lambda: 1 / mp.e), 'E2x': (lambda: mp.e ** 2), 'L3': (lambda: mp.log(2))}.get(fam, (lambda: mp.e) if fam.startswith('E') else (lambda: mp.pi))
            r = hankel_baseline(fam, x_fn, n)
        else:
            r = report_poly(block_det_poly(mode, n), MODES[mode][2])
        lead = log10_int(r['prim'][-1])
        chi = r['logv'] - lead
        l = n * n * math.log10(n)
        print(f"{n:3d} {r['deg']:3d} {lead:9.2f} {chi:10.2f} {(-chi/lead) if lead > 0 else float('nan'):6.3f} {r['logv']:10.2f} {-r['logv']/r['deg']:8.3f} "
              f"{chi/n**2:8.4f} {chi/l:8.4f} {lead/n**2:8.4f} {lead/l:8.4f}   [{time.time()-t0:.1f}s]", flush=True)
