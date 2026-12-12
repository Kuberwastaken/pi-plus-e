"""Exact functionals for the two-kernel setting.

Lambda(A, P0) = int_0^1 e^t A(t) dt + int_0^1 P0(t)/(1+t^2) dt     (P0 = 4B)
             = X*e + beta + (s0/4)*pi + (s1/2)*ln2 + rho
with  X = alpha(A) = Bp(1),  beta = -Bp(0),  Bp = sum_k (-1)^k A^(k)   (Bp + Bp' = A),
      P0 = (1+t^2)*C + s0 + s1*t,   rho = int_0^1 C.
Polynomials are python lists of Fractions / ints, lowest degree first.
"""
from fractions import Fraction as Fr
from math import factorial, comb, gcd
import mpmath as mp


def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def pscale(a, c):
    return [c * x for x in a]


def pmul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def pder(a):
    return [i * a[i] for i in range(1, len(a))]


def peval(a, x):
    r = 0
    for c in reversed(a):
        r = r * x + c
    return r


def ptrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def pdivmod_1pt2(p):
    """p = (1+t^2)*C + s0 + s1*t  ->  (C, s0, s1)."""
    p = list(p) + [0, 0]
    n = len(p)
    C = [0] * max(n - 2, 0)
    r = list(p)
    for k in range(n - 1, 1, -1):
        C[k - 2] = r[k]
        r[k - 2] -= r[k]
        r[k] = 0
    return ptrim(C), r[0], r[1]


def Bp_of(A):
    """Bp = sum (-1)^k A^(k), so that (e^t Bp)' = e^t A."""
    res, d, s = [], list(A), 1
    while d:
        res = padd(res, pscale(d, s))
        d = pder(d)
        s = -s
    return res


def e_part(A):
    """int_0^1 e^t A = X e + beta, returns (X, beta)."""
    Bp = Bp_of(A)
    return peval(Bp, 1), -peval(Bp, 0)


def pint01(C):
    return sum(Fr(c, 1) / (k + 1) for k, c in enumerate(C))


def pi_part(P0):
    """int_0^1 P0/(1+t^2) = (s0/4) pi + (s1/2) ln2 + rho ; returns (s0, s1, rho)."""
    C, s0, s1 = pdivmod_1pt2(P0)
    return s0, s1, pint01(C)


def form(A, P0):
    """Returns exact data (X, beta, s0, s1, rho)."""
    X, beta = e_part(A)
    s0, s1, rho = pi_part(P0)
    return X, beta, s0, s1, rho


def value(X, Y, Z, tau=0, dps=None):
    """X e + Y pi + Z + tau*2ln2 with enough precision (X,Y,Z exact rationals/ints)."""
    big = max(abs(X), abs(Y), abs(Z), 1) * max(Fr(X).denominator, Fr(Y).denominator, Fr(Z).denominator)
    digits = 2 * len(str(int(big))) + 60
    with mp.workdps(max(digits, dps or 0)):
        def m(q):
            q = Fr(q)
            return mp.mpf(q.numerator) / q.denominator
        return m(X) * mp.e + m(Y) * mp.pi + m(Z) + m(tau) * 2 * mp.log(2)


def log10abs(x):
    if x == 0:
        return float('-inf')
    if isinstance(x, (int,)):
        return float(mp.log10(abs(x)))
    if isinstance(x, Fr):
        return float(mp.log10(abs(x.numerator)) - mp.log10(x.denominator))
    return float(mp.log10(abs(x)))


# ---- diagonal Pade approximants of e^t:  Q_n(t) e^t - P_n(t) = (-1)^n t^(2n+1)/n! * int_0^1 x^n(1-x)^n e^(tx) dx
def pade_Q(n):
    return [(-1) ** k * factorial(2 * n - k) // (factorial(k) * factorial(n - k)) for k in range(n + 1)]


def pade_P(n):
    return [factorial(2 * n - k) // (factorial(k) * factorial(n - k)) for k in range(n + 1)]
