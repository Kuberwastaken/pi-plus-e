"""Factor the primitive determinant polynomials of Design B over Q (small n)."""
import sys
import sympy as sp
from common import *
from designB import build, MODES
x = sp.symbols('x')
for mode in ('ee', 'eg', 'gg'):
    for n in range(2, 7):
        L, R, Q, x_fn = build(mode, n)
        co = det_poly(R, Q)
        r = report_poly(co, x_fn)
        poly = sum(sp.Integer(c) * x ** k for k, c in enumerate(r['prim']))
        fac = sp.factor_list(poly)
        degs = sorted([(sp.degree(f, x), m) for f, m in fac[1]])
        lin = [sp.solve(f, x)[0] for f, m in fac[1] if sp.degree(f, x) == 1]
        mp.mp.dps = 30
        print(mode, n, "factor degrees:", degs, "rational roots:", lin, " value at target:", mp.nstr(mp.mpf(10) ** r['logv'] * r['sign'], 8))
