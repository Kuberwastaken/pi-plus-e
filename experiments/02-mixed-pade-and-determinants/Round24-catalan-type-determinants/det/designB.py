"""Design B: two single-variable moment families with Hankel-type contact (mixed Hermite-Pade).

  family 1:  m1(k) = x1*K1(k) + R1(k)      family 2:  m2(k) = x2*K2(k) + R2(k),      target theta = x1 + x2
  rows (P, D), deg P < p, deg D < d, p + d = 2n; columns t^(a+j), j < n.
  contact:  sum_i P_i K1(i+a+j) = sum_i D_i K2(i+a+j)   for all j < n
  entry  :  m1(P t^(a+j)) + m2(D t^(a+j)) = theta * sum_i D_i K2(i+a+j) + sum_i P_i R1(i+a+j) + sum_i D_i R2(i+a+j)
  Delta_n = det over a Z-basis of the saturated lattice of contact solutions (canonical up to sign);
  it is a polynomial in theta of degree <= n with rational coefficients.

modes:
  eg : E1 = int_0^1 t^k e^t dt (e*alpha - beta),  G1 = int_0^1 t^k dt/sqrt(1-t^2) (pi*C + r)   theta = e + pi   (TARGET)
  ee : E1 and E2 = int_1^2 t^k e^(t-1) dt (e*lam2 - alpha)                                      theta = 2e      (pure-e control)
  gg : G3 = int_0^1 t^k arcsin(t) dt and G1                                                     theta = 2pi     (pure-pi control)
  ge : same as eg with the roles of P and D exchanged in the degree split (use p,d arguments)
"""
import sys
from common import *

@lru_cache(None)
def lam2(k):
    return 1 if k == 0 else 2 ** k - k * lam2(k - 1)

@lru_cache(None)
def _em(k):
    """int_0^1 t^k e^(-t) dt = (1/e)*K + R : returns (K, R)."""
    if k == 0:
        return (fmpq(-1), fmpq(1))
    K, R = _em(k - 1)
    return (fmpq(-1) + k * K, k * R)

@lru_cache(None)
def _e2(k):
    """int_0^1 t^k e^(2t) dt = e^2*K + R : returns (K, R)."""
    if k == 0:
        return (fmpq(1, 2), fmpq(-1, 2))
    K, R = _e2(k - 1)
    return (fmpq(1, 2) - fmpq(k, 2) * K, -fmpq(k, 2) * R)

def _altharm(j):
    return sum((fmpq((-1) ** (m - 1), m) for m in range(1, j + 1)), fmpq(0))

FAM = {
    # G-world family for log 2 with a full-rank kernel: int_0^1 t^k log(1+t) dt = log2*(1+(-1)^k)/(k+1) + (-1)^(k+1) A_(k+1)/(k+1)
    'L3': (lambda k: fmpq(1 + (-1) ** k, k + 1), lambda k: (-1) ** (k + 1) * _altharm(k + 1) / (k + 1)),
    # E-world families for a second, different E-value (controls for 'sum of two different constants')
    'Em': (lambda k: _em(k)[0], lambda k: _em(k)[1]),
    'E2x': (lambda k: _e2(k)[0], lambda k: _e2(k)[1]),
    'E1': (lambda k: fmpq(alpha(k)), lambda k: fmpq(-beta(k))),
    'E2': (lambda k: fmpq(lam2(k)), lambda k: fmpq(-alpha(k))),
    'G1': (Ck, rk),
    'G3': (lambda k: (fmpq(1, 2) - Ck(k + 1)) / (k + 1), lambda k: -rk(k + 1) / (k + 1)),
    # Borel-normalised families: moment(k) = (original moment)/k!   (NOT a row/column rescaling of a Hankel matrix)
    'E1b': (lambda k: fmpq(alpha(k), fact(k)), lambda k: fmpq(-beta(k), fact(k))),
    'G1b': (lambda k: Ck(k) / fact(k), lambda k: rk(k) / fact(k)),
    # Taylor tails: sum_{m>=k} 1/m! = e - s_k   (e-kernel identically 1, rank one)
    'ET': (lambda k: fmpq(1), lambda k: -spart(k)),
}
MODES = {
    'eg': ('E1', 'G1', lambda: mp.e + mp.pi),
    'ee': ('E1', 'E2', lambda: 2 * mp.e),
    'gg': ('G3', 'G1', lambda: 2 * mp.pi),
    'ebg': ('E1b', 'G1', lambda: mp.e + mp.pi),
    'ebgb': ('E1b', 'G1b', lambda: mp.e + mp.pi),
    'etg': ('ET', 'G1', lambda: mp.e + mp.pi),
    'ebe': ('E1b', 'E2', lambda: 2 * mp.e),
    'eem': ('E1', 'Em', lambda: mp.e + 1 / mp.e),
    'gl': ('L3', 'G1', lambda: mp.log(2) + mp.pi),
    'el': ('E1', 'L3', lambda: mp.e + mp.log(2)),
    'egb': ('E1', 'G1b', lambda: mp.e + mp.pi),
    'ee2': ('E1', 'E2x', lambda: mp.e + mp.e ** 2),
}

def numeric_family_check():
    """every family: exact x*K(k)+R(k) against numerical quadrature / summation."""
    mp.mp.dps = 30
    num = {
        'E1': lambda k: mp.quad(lambda t: t ** k * mp.exp(t), [0, 1]),
        'E2': lambda k: mp.quad(lambda t: t ** k * mp.exp(t - 1), [1, 2]),
        'G1': lambda k: mp.quad(lambda t: t ** k / mp.sqrt(1 - t * t), [0, 1]),
        'G3': lambda k: mp.quad(lambda t: t ** k * mp.asin(t), [0, 1]),
        'E1b': lambda k: mp.quad(lambda t: t ** k * mp.exp(t), [0, 1]) / mp.factorial(k),
        'G1b': lambda k: mp.quad(lambda t: t ** k / mp.sqrt(1 - t * t), [0, 1]) / mp.factorial(k),
        'ET': lambda k: mp.nsum(lambda m: 1 / mp.factorial(m), [k, mp.inf]),
        'Em': lambda k: mp.quad(lambda t: t ** k * mp.exp(-t), [0, 1]),
        'L3': lambda k: mp.quad(lambda t: t ** k * mp.log(1 + t), [0, 1]),
        'E2x': lambda k: mp.quad(lambda t: t ** k * mp.exp(2 * t), [0, 1]),
    }
    xs = {'E1': mp.e, 'E2': mp.e, 'G1': mp.pi, 'G3': mp.pi, 'E1b': mp.e, 'G1b': mp.pi, 'ET': mp.e, 'Em': 1 / mp.e, 'E2x': mp.e ** 2, 'L3': mp.log(2)}
    ok = True
    for name, (K, R) in FAM.items():
        for kk in (0, 3, 4, 5):
            ex = xs[name] * mp.mpf(int(K(kk).p)) / int(K(kk).q) + mp.mpf(int(R(kk).p)) / int(R(kk).q)
            if abs(num[name](kk) - ex) > mp.mpf(10) ** (-12):
                ok = False
                print("FAMILY CHECK FAILED", name, kk, num[name](kk), ex)
    return ok

def build(mode, n, p=None, d=None, a=0):
    f1, f2, x_fn = MODES[mode]
    K1, R1 = FAM[f1]
    K2, R2 = FAM[f2]
    if p is None:
        p = d = n
    assert p + d == 2 * n
    C = [[K1(i + a + j) for j in range(n)] for i in range(p)] + \
        [[-K2(i + a + j) for j in range(n)] for i in range(d)]
    L = left_kernel_lattice(C)
    assert len(L) == n, (len(L), n)
    R = [[None] * n for _ in range(n)]
    Q = [[None] * n for _ in range(n)]
    for r, row in enumerate(L):
        P, D = row[:p], row[p:]
        for j in range(n):
            q = sum((D[i] * K2(i + a + j) for i in range(d) if D[i]), fmpq(0))
            q1 = sum((P[i] * K1(i + a + j) for i in range(p) if P[i]), fmpq(0))
            assert q == q1
            Q[r][j] = q
            R[r][j] = sum((P[i] * R1(i + a + j) for i in range(p) if P[i]), fmpq(0)) + \
                      sum((D[i] * R2(i + a + j) for i in range(d) if D[i]), fmpq(0))
    return L, R, Q, x_fn

def block_det_poly(mode, n, a=0):
    """cross-check for p=d=n: det [[K1, R1],[-K2, R2 + x K2]] (2n x 2n) is proportional to Delta_n."""
    f1, f2, x_fn = MODES[mode]
    K1, R1 = FAM[f1]
    K2, R2 = FAM[f2]
    N = 2 * n
    Rm = [[fmpq(0)] * N for _ in range(N)]
    Qm = [[fmpq(0)] * N for _ in range(N)]
    for i in range(n):
        for j in range(n):
            Rm[i][j] = K1(i + a + j)
            Rm[i][n + j] = R1(i + a + j)
            Rm[n + i][j] = -K2(i + a + j)
            Rm[n + i][n + j] = R2(i + a + j)
            Qm[n + i][n + j] = K2(i + a + j)
    return det_poly(Rm, Qm, degbound=n)

def nearest_root_distance(prim, x_fn, dps=60):
    """distance from x to the nearest complex root of prim (numerical, low degree only)."""
    try:
        mp.mp.dps = max(dps, 2 * max(len(str(abs(v))) for v in prim) // max(len(prim) - 1, 1) + 60)
        roots = mp.polyroots([mp.mpf(c) for c in reversed(prim)], maxsteps=2000, extraprec=4000)
        x = x_fn()
        return float(mp.log10(min(abs(r - x) for r in roots)))
    except Exception as ex:
        return float('nan')

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else 'eg'
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    split = sys.argv[3] if len(sys.argv) > 3 else 'n,n'
    a_mult = int(sys.argv[4]) if len(sys.argv) > 4 else 0   # column shift a = a_mult * n
    assert numeric_family_check()
    print(f"# Design B mode={mode} split(p,d)={split} column shift a={a_mult}*n")
    print("# n deg log10H  log10|p(theta)|  S=-log10|p|/deg  omega=-log|p|/logH  log10|Delta| log10D  log10g  log10|Delta|/n^2  log10D/n^2  log10 dist(theta, nearest root)  log10|lead|  log10|chi(theta)|  R=-log|chi|/log|lead|  blockcheck")
    for n in range(2, nmax + 1):
        if split == 'n,n':
            p = d = n
        elif split.startswith('d='):
            d = int(split[2:]); p = 2 * n - d
            if p < 1: continue
        elif split.startswith('p='):
            p = int(split[2:]); d = 2 * n - p
            if d < 1: continue
        else:
            num, den = split.split('/')
            p = max(1, (2 * n * int(num)) // int(den))
            d = 2 * n - p
        a = a_mult * n
        L, R, Q, x_fn = build(mode, n, p, d, a)
        co = det_poly(R, Q)
        r = report_poly(co, x_fn)
        if r.get('zero'):
            print(n, "ZERO POLYNOMIAL")
            continue
        chk = ''
        if p == d == n and n <= 10:
            co2 = block_det_poly(mode, n, a)
            pr2, _, _ = primitive(co2)
            chk = 'ok' if (pr2 == r['prim'] or pr2 == [-v for v in r['prim']]) else 'MISMATCH'
        nd = nearest_root_distance(r['prim'], x_fn) if r['deg'] <= 14 else float('nan')
        S = -r['logv'] / r['deg'] if r['deg'] > 0 else float('nan')
        om = -r['logv'] / r['logH'] if r['logH'] > 0 else float('nan')
        lead = log10_int(r['prim'][-1])
        print(f"{n:3d} {r['deg']:3d} {r['logH']:9.2f} {r['logv']:9.2f} {S:8.3f} {om:7.3f} {r['lograw']:10.2f} {r['logD']:8.2f} {r['logg']:8.2f} "
              f"{r['lograw']/n**2:8.4f} {r['logD']/n**2:8.4f} {nd:8.2f} {lead:8.2f} {r['logv']-lead:9.2f} {(-(r['logv']-lead)/lead) if lead > 0 else float('nan'):6.3f} {chk}", flush=True)
        if n == 2:
            print("     primitive polynomial (ascending):", r['prim'])
