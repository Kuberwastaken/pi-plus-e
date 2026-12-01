"""Baselines (no contact condition): plain Hankel determinants of one positive measure.
  e :  det[ int_0^1 t^(i+j) e^t dt ]            = det[ e*alpha - beta ]       in Z[e],  degree n
  pi:  det[ int_0^1 t^(i+j) dt/sqrt(1-t^2) ]    = det[ pi*C + r ]             in Q[pi], degree n
These are the Zudilin-2017-type determinants.  Success criterion for irrationality of x:
   S_n = -log10|p_n(x)| / deg  ->  +infinity   (p_n primitive integer polynomial).
"""
import sys
from common import *

def run(name, Rf, Qf, x_fn, ns):
    print(f"# baseline {name}")
    print("# n deg log10H log10|p(x)| S=-log10|p|/deg  log10|Delta| log10 D  log10|Delta|/n^2  log10D/n^2")
    for n in ns:
        R = [[Rf(i + j) for j in range(n)] for i in range(n)]
        Q = [[Qf(i + j) for j in range(n)] for i in range(n)]
        co = det_poly(R, Q)
        r = report_poly(co, x_fn)
        print(f"{n:3d} {r['deg']:3d} {r['logH']:10.2f} {r['logv']:10.2f} {-r['logv']/r['deg']:8.3f} "
              f"{r['lograw']:10.2f} {r['logD']:8.2f} {r['lograw']/n**2:8.4f} {r['logD']/n**2:8.4f}", flush=True)

if __name__ == "__main__":
    ns = [2, 3, 4, 6, 8, 10, 12, 14, 16, 20, 24]
    run("e (Hankel of e^t on [0,1])", lambda k: fmpq(-beta(k)), lambda k: fmpq(alpha(k)), lambda: mp.e, ns)
    run("pi (Hankel of dt/sqrt(1-t^2) on [0,1])", lambda k: rk(k), lambda k: Ck(k), lambda: mp.pi, ns)
