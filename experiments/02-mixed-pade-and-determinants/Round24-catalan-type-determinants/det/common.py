"""Shared exact-arithmetic helpers for the determinant designs (theta = pi + e).

Everything is exact (python-flint fmpq / fmpz) until the final evaluation,
which uses mpmath at a precision chosen from the height of the polynomial.
"""
from math import gcd
from functools import lru_cache
from flint import fmpz, fmpq, fmpz_mat, fmpq_mat, fmpq_poly
import mpmath as mp
import sys as _sys
_sys.set_int_max_str_digits(0)

# ----------------------------------------------------------------------------
# exact sequences
# ----------------------------------------------------------------------------

@lru_cache(None)
def alpha(k):
    """Lambda_1(t^k) = sum_m (-1)^m k!/(k-m)!  (e-coefficient of int_0^1 t^k e^t)."""
    return 1 if k == 0 else 1 - k * alpha(k - 1)

@lru_cache(None)
def beta(k):
    """Lambda_0(t^k) = (-1)^k k!;   int_0^1 t^k e^t dt = e*alpha(k) - beta(k)."""
    return 1 if k == 0 else -k * beta(k - 1)

@lru_cache(None)
def fact(k):
    return 1 if k == 0 else k * fact(k - 1)

def binom(n, k):
    if k < 0 or k > n:
        return 0
    return fact(n) // (fact(k) * fact(n - k))

def cc(l):
    """c_l = binom(2l,l)/4^l."""
    return fmpq(binom(2 * l, l), 4 ** l)

def Ck(k):
    """pi-coefficient of int_0^1 t^k dt/sqrt(1-t^2):  c_{k/2}/2 for even k, else 0."""
    return cc(k // 2) / 2 if k % 2 == 0 else fmpq(0)

def rk(k):
    """rational part of int_0^1 t^k dt/sqrt(1-t^2): 4^m/((2m+1) binom(2m,m)) for k=2m+1, else 0."""
    if k % 2 == 0:
        return fmpq(0)
    m = k // 2
    return fmpq(4 ** m, (2 * m + 1) * binom(2 * m, m))

@lru_cache(None)
def spart(k):
    """s_k = sum_{m<k} 1/m!   (so sum_{m>=k} 1/m! = e - s_k)."""
    return fmpq(0) if k == 0 else spart(k - 1) + fmpq(1, fact(k - 1))

def eps(i):
    """Re(i^i): pi-coefficient of int_0^1 4 x^i/(1+x^2) dx."""
    return (1, 0, -1, 0)[i % 4]

def eta(i):
    """Im(i^i): coefficient of 2 log 2 in int_0^1 4 x^i/(1+x^2) dx."""
    return (0, 1, 0, -1)[i % 4]

@lru_cache(None)
def rho(i):
    """rational part of int_0^1 4 x^i/(1+x^2) dx."""
    if i < 2:
        return fmpq(0)
    return fmpq(4, i - 1) - rho(i - 2)

# ----------------------------------------------------------------------------
# polynomials as python lists of fmpq (index = degree)
# ----------------------------------------------------------------------------

def pmul(a, b):
    out = [fmpq(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out

def functional(seq, P):
    """sum_k P[k]*seq(k)."""
    s = fmpq(0)
    for k, c in enumerate(P):
        if c != 0:
            s += c * seq(k)
    return s

# ----------------------------------------------------------------------------
# lattices
# ----------------------------------------------------------------------------

def left_kernel_lattice(C):
    """C: list of m rows, each a list of k fmpq.  Returns a Z-basis (list of
    integer rows of length m) of the saturated lattice {x in Z^m : x C = 0}."""
    m = len(C)
    k = len(C[0])
    # clear denominators column by column (does not change the kernel)
    cols = []
    for j in range(k):
        den = 1
        for i in range(m):
            d = int(fmpq(C[i][j]).q)
            den = den * d // gcd(den, d)
        cols.append([int((fmpq(C[i][j]) * den).p) for i in range(m)])
    A = fmpz_mat(m, k + m)
    for i in range(m):
        for j in range(k):
            A[i, j] = cols[j][i]
        A[i, k + i] = 1
    H = A.hnf()
    basis = []
    for i in range(m):
        if all(H[i, j] == 0 for j in range(k)):
            basis.append([int(H[i, k + j]) for j in range(m)])
    if basis:
        B = fmpz_mat(basis).lll()
        basis = [[int(B[i, j]) for j in range(m)] for i in range(B.nrows())]
    return basis

# ----------------------------------------------------------------------------
# determinant of R + x*Q as a polynomial in x
# ----------------------------------------------------------------------------

def det_poly(R, Q, degbound=None):
    """R, Q: n x n lists of fmpq.  Returns fmpq_poly det(R + x Q)."""
    n = len(R)
    if degbound is None:
        degbound = n
    Rm = fmpq_mat(n, n, [x for row in R for x in row])
    Qm = fmpq_mat(n, n, [x for row in Q for x in row])
    xs = list(range(degbound + 1))
    ys = []
    for x in xs:
        M = fmpq_mat(n, n, [Rm[i, j] + x * Qm[i, j] for i in range(n) for j in range(n)])
        ys.append(M.det())
    # Lagrange interpolation, exact
    V = fmpq_mat(len(xs), len(xs), [fmpq(x) ** j for x in xs for j in range(len(xs))])
    Y = fmpq_mat(len(xs), 1, ys)
    sol = V.solve(Y)
    coeffs = [sol[i, 0] for i in range(len(xs))]
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs  # list of fmpq, index = power of x

def primitive(coeffs):
    """coeffs: list of fmpq.  Returns (int list prim, D, g) with
    poly = (g/D) * prim,  prim primitive integer."""
    if not coeffs:
        return [], 1, 0
    D = 1
    for c in coeffs:
        d = int(c.q)
        D = D * d // gcd(D, d)
    ints = [int((c * D).p) for c in coeffs]
    g = 0
    for v in ints:
        g = gcd(g, abs(v))
    if g == 0:
        return [], D, 0
    return [v // g for v in ints], D, g

def log10_int(v):
    v = abs(int(v))
    if v == 0:
        return float('-inf')
    return float(mp.log10(mp.mpf(v)))

def eval_prim(prim, x_fn, extra=200):
    """Evaluate integer polynomial prim at x = x_fn() with enough precision.
    x_fn is called after setting mp.mp.dps."""
    if not prim:
        return mp.mpf(0), 0
    hdig = max(len(str(abs(v))) for v in prim)
    dps = hdig + 2 * len(prim) + extra
    while True:
        mp.mp.dps = dps
        x = x_fn()
        val = mp.mpf(0)
        for c in reversed(prim):
            val = val * x + c
        # reliability check: recompute at double precision
        mp.mp.dps = 2 * dps
        x2 = x_fn()
        val2 = mp.mpf(0)
        for c in reversed(prim):
            val2 = val2 * x2 + c
        if val2 == 0 or abs(val - val2) <= abs(val2) * mp.mpf(10) ** (-20):
            return val2, dps
        dps *= 2

def theta():
    return mp.pi + mp.e

def convergents(x_fn, qmax_digits, dps=None):
    """Continued-fraction convergents (p,q) of x with q up to 10^qmax_digits."""
    mp.mp.dps = dps or (2 * qmax_digits + 60)
    x = x_fn()
    out = []
    p0, q0, p1, q1 = 0, 1, 1, 0
    y = x
    while True:
        a = int(mp.floor(y))
        p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
        out.append((p1, q1))
        if len(str(q1)) > qmax_digits:
            break
        fr = y - a
        if fr == 0:
            break
        y = 1 / fr
    return out

def report_poly(coeffs, x_fn=theta):
    """Return dict with degree, log10 height, log10 |value| of primitive form,
    log10 D (denominator of the raw coefficients), log10 g, log10 |raw value|."""
    prim, D, g = primitive(coeffs)
    if not prim:
        return dict(deg=-1, zero=True)
    val, dps = eval_prim(prim, x_fn)
    deg = len(prim) - 1
    logH = max(log10_int(v) for v in prim)
    logv = float(mp.log10(abs(val))) if val != 0 else float('-inf')
    return dict(deg=deg, logH=logH, logv=logv, logD=log10_int(D), logg=log10_int(g),
                lograw=logv + log10_int(g) - log10_int(D), prim=prim, sign=int(mp.sign(val)), dps=dps)
