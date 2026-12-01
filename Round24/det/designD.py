"""Design D (mirror of Design A): the e-family with a RANK-ONE e-kernel, pi-family with a positive definite kernel.

  e : T(t^k) = sum_{m>=k} 1/m! = e - s_k                 (e-kernel == 1 = 'evaluation at 1'; factorials sit in the denominators of s_k)
  pi: G1(t^k) = int_0^1 t^k dt/sqrt(1-t^2) = pi*C_k + r_k (C = even arcsine functional, positive definite)
  rows (P, D), deg P < p, deg D < d, p + d = 2n; columns t^j, j < n
  contact: P(1) = C(D t^j) for all j < n      (D - P(1) K_n(.,1) is Chebyshev-orthogonal to degree < n: geometric, not factorial)
  entry = theta * P(1) - S(P t^j) + r(D t^j);   theta-matrix has rank one, so Delta_n = A*theta + B.

Pure-e control: Hankel determinant of the Taylor tails det[e - s_(i+j)]_{i,j<n} (also linear in e).
"""
import sys
from common import *
from designB import build

def linear_report(co, x_fn, cvset, cv):
    r = report_poly(co, x_fn)
    if r.get('zero') or r['deg'] != 1:
        return r, None
    prim = r['prim']
    m_, q_ = -prim[0], prim[1]
    if q_ < 0:
        m_, q_ = -m_, -q_
    isconv = (cvset.get(q_) == m_)
    best = max((q for p, q in cv if q <= q_), default=1)
    mp.mp.dps = 2 * len(str(q_)) + 60
    bestform = float(mp.log10(abs(best * x_fn() - cvset[best])))
    return r, (isconv, bestform, q_, m_)

if __name__ == "__main__":
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    split = sys.argv[2] if len(sys.argv) > 2 else 'n,n'
    cv = convergents(theta, 900)
    cvset = {q: p for p, q in cv}
    cve = convergents(lambda: mp.e, 900)
    cveset = {q: p for p, q in cve}
    print(f"# Design D split={split}")
    print("# n p d  log10 q  log10|q*theta-m|  exponent=-log|form|/log q  log10|Delta|  log10 D  convergent? (best convergent below q) | control det[e-s_(i+j)]: log10 q, log10|q e - m|, exponent, convergent of e?")
    for n in range(2, nmax + 1):
        if split == 'n,n':
            p = d = n
        else:
            num, den = split.split('/')
            p = max(1, (2 * n * int(num)) // int(den))
            d = 2 * n - p
        L, R, Q, x_fn = build('etg', n, p, d, 0)
        co = det_poly(R, Q, degbound=2)
        r, info = linear_report(co, theta, cvset, cv)
        # control
        Rc = [[-spart(i + j) for j in range(n)] for i in range(n)]
        Qc = [[fmpq(1)] * n for i in range(n)]
        cc_ = det_poly(Rc, Qc, degbound=2)
        rc, infoc = linear_report(cc_, lambda: mp.e, cveset, cve)
        if r.get('zero'):
            print(n, p, d, "ZERO")
            continue
        s1 = (f"{r['logH']:9.2f} {r['logv']:9.2f} {-r['logv']/r['logH']:7.3f} {r['lograw']:9.2f} {r['logD']:8.2f} "
              f"{str(info[0]):5s} ({info[1]:8.2f})") if info else f"deg={r['deg']}"
        s2 = (f"{rc['logH']:9.2f} {rc['logv']:9.2f} {-rc['logv']/rc['logH'] if rc['logH'] else float('nan'):7.3f} {str(infoc[0]):5s}") if infoc else f"deg={rc.get('deg')}"
        print(f"{n:3d} {p:2d} {d:2d} {s1} | {s2}", flush=True)
