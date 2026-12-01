"""Design A: direct-sum weight w(t) = e^t + 4/(1+t^2) on [0,1], product spaces F x G.

  int_0^1 P w = e*L1(P) - L0(P) + pi*Re P(i) + 2 log2 * Im P(i) + rat(P)
  F_n = { f in Z[t], deg <= n, f(i) real }           (rank n; basis 1, (1+t^2) t^k)
  G_n = { g in Z[t], deg <= 2n, g(i) real, L1(f g) = f(i) g(i) for all f in F_n }   (saturated lattice, rank n)
  entry(f,g) = theta * f(i) g(i) - L0(f g) + 4 int_0^1 (f g - f(i) g(i))/(1+t^2) dt  in Q + Q theta
  Delta_n = det over Z-bases of F_n and G_n  (canonical up to sign) = A*theta + B.

Pure-e control (weight e^t only): F = Z[t]_{<n}, G = {g in Z[t]_{<2n}: L1(t^k g) = 0, k<n};
  entries -L0(f g) are integers, so the determinant is an integer.

Optional variant 'shift a': F_n multiplied by (t(1-t))^a  (rows vanish at the endpoints).
"""
import sys
from common import *

ONE_PLUS_T2 = [fmpq(1), fmpq(0), fmpq(1)]

def L1(P):
    return functional(lambda k: fmpq(alpha(k)), P)

def L0(P):
    return functional(lambda k: fmpq(beta(k)), P)

def divmod_1pt2(P):
    """P = (1+t^2) Q + a + b t ; returns (Q, a, b)."""
    P = list(P) + [fmpq(0)] * 2
    Q = [fmpq(0)] * max(len(P) - 2, 1)
    for k in range(len(P) - 1, 1, -1):
        c = P[k]
        if c != 0:
            Q[k - 2] += c
            P[k - 2] -= c
            P[k] = fmpq(0)
    return Q, P[0], P[1]

def int01(Q):
    return sum((c / (k + 1) for k, c in enumerate(Q)), fmpq(0))

def mono(k):
    return [fmpq(0)] * k + [fmpq(1)]

def build(n, a=0):
    pre = [fmpq(1)]
    for _ in range(a):
        pre = pmul(pre, [fmpq(0), fmpq(1), fmpq(-1)])   # t(1-t)
    # F basis: need f(i) real.  With prefactor u=(t(1-t))^a, u(i) = (1+i)^a.  For simplicity
    # the prefactor variant uses a multiple of 4 so that u(i) = (-4)^(a/4) is real.
    assert a % 4 == 0
    F = [pre] + [pmul(pre, pmul(ONE_PLUS_T2, mono(k))) for k in range(n - 1)]
    fi = []
    for f in F:
        _, re, im = divmod_1pt2(f)
        assert im == 0
        fi.append(re)
    # G unknowns: g = c + (1+t^2) h,  h of degree <= m-2 where number of unknowns m = n + (#conditions) = 2n
    m = 2 * n
    Gbasis_raw = [[fmpq(1)]] + [pmul(ONE_PLUS_T2, mono(k)) for k in range(m - 1)]
    gi_raw = [fmpq(1)] + [fmpq(0)] * (m - 1)
    # conditions: for each f in F:  L1(f g) - f(i) g(i) = 0
    C = [[L1(pmul(f, g)) - fi[r] * gi_raw[u] for r, f in enumerate(F)] for u, g in enumerate(Gbasis_raw)]
    K = left_kernel_lattice(C)
    assert len(K) == n, (len(K), n)
    G = []
    gi = []
    for row in K:
        g = [fmpq(0)] * (2 * m + 2)
        for u, c in enumerate(row):
            if c:
                for k, x in enumerate(Gbasis_raw[u]):
                    g[k] += c * x
        while len(g) > 1 and g[-1] == 0:
            g.pop()
        G.append(g)
        gi.append(fmpq(row[0]))
    R = [[None] * n for _ in range(n)]
    Qm = [[None] * n for _ in range(n)]
    for r, f in enumerate(F):
        for s, g in enumerate(G):
            P = pmul(f, g)
            q, re, im = divmod_1pt2(P)
            assert im == 0 and re == fi[r] * gi[s]
            assert L1(P) == re
            Qm[r][s] = re
            R[r][s] = -L0(P) + 4 * int01(q)
    return F, G, R, Qm

def control_pure_e(n):
    """integer determinant det[-L0(t^i g_j)], g_j basis of {g deg<2n : L1(t^k g)=0, k<n}."""
    m = 2 * n
    C = [[fmpq(alpha(u + k)) for k in range(n)] for u in range(m)]
    K = left_kernel_lattice(C)
    assert len(K) == n
    M = fmpq_mat(n, n, [sum((fmpq(-beta(i + u)) * K[j][u] for u in range(m)), fmpq(0)) for i in range(n) for j in range(n)])
    d = M.det()
    hmax = max(abs(x) for row in K for x in row)
    return d, hmax

def numeric_check(n=3):
    """compare one entry with numerical quadrature."""
    F, G, R, Qm = build(n)
    mp.mp.dps = 40
    f, g = F[1], G[0]
    fn = lambda t: sum(float(c.p) / float(c.q) * t ** k for k, c in enumerate(f))
    val = mp.quad(lambda t: mp.polyval([mp.mpf(int(c.p)) / int(c.q) for c in reversed(f)], t)
                  * mp.polyval([mp.mpf(int(c.p)) / int(c.q) for c in reversed(g)], t)
                  * (mp.exp(t) + 4 / (1 + t * t)), [0, 1])
    ex = mp.mpf(int(R[1][0].p)) / int(R[1][0].q) + (mp.pi + mp.e) * mp.mpf(int(Qm[1][0].p)) / int(Qm[1][0].q)
    return val, ex

if __name__ == "__main__":
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    a = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    v, ex = numeric_check(3)
    print("# quadrature check (n=3, entry[1][0]):", mp.nstr(v, 25), mp.nstr(ex, 25))
    print(f"# Design A, prefactor (t(1-t))^{a}")
    print("# n deg log10|q|  log10|q*theta-m|  exponent=-log|form|/log q   log10|Delta| log10 D  log10 g  max log10 coef(G)  convergent?  | control: log10|pure-e det|  max log10 coef(G_e)")
    cv = convergents(theta, 700)
    cvset = {q: p for p, q in cv}
    for n in range(2, nmax + 1):
        F, G, R, Qm = build(n, a)
        co = det_poly(R, Qm, degbound=2)
        r = report_poly(co)
        if r.get('zero'):
            print(n, "ZERO")
            continue
        prim = r['prim']
        gmax = max(log10_int(int(c.p)) for g in G for c in g if c != 0)
        if r['deg'] == 1:
            m_, q_ = -prim[0], prim[1]
            if q_ < 0:
                m_, q_ = -m_, -q_
            isconv = (cvset.get(q_) == m_)
            # best convergent denominator below q, for comparison
            best = max((q for p, q in cv if q <= q_), default=1)
            mp.mp.dps = 800
            bestform = float(mp.log10(abs(best * theta() - cvset[best])))
            expo = -r['logv'] / r['logH'] if r['logH'] > 0 else float('nan')
        else:
            isconv, bestform, expo = None, float('nan'), float('nan')
        d, hmax = control_pure_e(n) if a == 0 else (fmpq(0), 1)
        print(f"{n:3d} {r['deg']:2d} {r['logH']:9.2f} {r['logv']:9.2f} {expo:8.3f} {r['lograw']:10.2f} {r['logD']:7.2f} {r['logg']:7.2f} "
              f"{gmax:7.2f} {str(isconv):5s} (best convergent below q gives {bestform:8.2f}) | {log10_int(int(d.p)) if d != 0 else float('-inf'):9.2f} {log10_int(hmax):7.2f}", flush=True)
        if n <= 4:
            print("     primitive form coefficients (const, theta):", prim)
