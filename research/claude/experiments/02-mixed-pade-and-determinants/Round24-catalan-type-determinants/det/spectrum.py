"""Spectral diagnostic for Design B.  The determinant polynomial is, up to a constant,
   chi_n(x) = det(x*I - X),   X = X_1 + X_2,  X_k = -K_k^{-1} R_k   (rational n x n matrices acting on the column space)
so 'small determinant' = 'the spectrum of X clusters at theta'.  We print the monic value chi_n(theta),
the denominator of chi_n (= leading coefficient of the primitive form), and where the roots are."""
import sys
from common import *
from designB import build, MODES

def roots_of(prim):
    mp.mp.dps = max(60, 3 * max(len(str(abs(v))) for v in prim) // max(len(prim) - 1, 1) + 80)
    return mp.polyroots([mp.mpf(c) for c in reversed(prim)], maxsteps=5000, extraprec=8000)

for mode in sys.argv[1:] or ['eg', 'ee', 'gg', 'ebg']:
    print(f"# mode {mode}:  n  log10|lead|  log10|chi(theta)|  log10|chi|/n^2  log10|lead|/(n^2 log10 n) | #roots within 1, 0.1, 0.01, 1e-4 of theta | log10 of the 4 smallest |root-theta|")
    for n in range(2, 13):
        L, R, Q, x_fn = build(mode, n)
        co = det_poly(R, Q)
        r = report_poly(co, x_fn)
        prim = r['prim']
        lead = log10_int(prim[-1])
        chi = r['logv'] - lead
        rts = roots_of(prim)
        x = x_fn()
        ds = sorted(abs(z - x) for z in rts)
        cnt = [sum(1 for d in ds if d < t) for t in (1, mp.mpf('0.1'), mp.mpf('0.01'), mp.mpf('1e-4'))]
        import math
        print(f"{n:3d} {lead:9.2f} {chi:9.2f} {chi/n**2:8.4f} {lead/(n*n*math.log10(n)):8.4f} | {cnt} | " + " ".join(f"{float(mp.log10(d)):7.2f}" for d in ds[:4]), flush=True)
