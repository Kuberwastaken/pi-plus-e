"""Task 2(a), rigid version: Hermite-Pade type I for (1, e^t) with the conditions at +-i built in.

Unknown A (deg <= p), P0 (deg <= q) in Z[t]:
    R(t) = e^t (1+t^2) A(t) + P0(t) = O(t^(p+q)),     Im P0(i) = 0.
(p+q+2 unknowns, p+q+1 real conditions: unique up to scaling, no search.)
Optional multiplier (1-t)^(4b): keeps both conditions, multiplies P0(i) by (-4)^b.
Lambda = int_0^1 R/(1+t^2) = X e + (s0/4) pi + beta + rho.
"""
import sys
from fractions import Fraction as Fr
from math import factorial, gcd, comb
import mpmath as mp
from flint import fmpz_mat, fmpz
from core import *


def rigid(p, q):
    M = p + q
    # w_k = [t^k] (1+t^2) e^t  times k!  -> use exact fractions
    def w(k):
        if k < 0:
            return Fr(0)
        r = Fr(1, factorial(k))
        if k >= 2:
            r += Fr(1, factorial(k - 2))
        return r
    rows = []
    for k in range(q + 1, M):
        rows.append([w(k - j) * factorial(k) for j in range(p + 1)])
    # Im P0(i): P0 = -sum_{k<=q} t^k sum_j A_j w(k-j)
    row = []
    for j in range(p + 1):
        s = Fr(0)
        for k in range(q + 1):
            if k % 2 == 1:
                s += (1 if k % 4 == 1 else -1) * w(k - j)
        row.append(-s * factorial(q))
    rows.append(row)
    assert all(x.denominator == 1 for r in rows for x in r)
    Mx = fmpz_mat([[int(x) for x in r] for r in rows])
    N, nullity = Mx.nullspace()
    assert nullity == 1, nullity
    A = [int(N[j, 0]) for j in range(p + 1)]
    # P0 = -truncation; clear denominators
    P0 = []
    for k in range(q + 1):
        P0.append(-sum(A[j] * w(k - j) for j in range(p + 1)))
    den = 1
    for x in P0:
        den = den * x.denominator // gcd(den, x.denominator)
    A = [a * den for a in A]
    P0 = [int(x * den) for x in P0]
    g = 0
    for x in A + P0:
        g = gcd(g, x)
    A = [a // g for a in A]
    P0 = [x // g for x in P0]
    return A, P0


def data(A, P0):
    X, beta, s0, s1, rho = form(A, P0)
    assert s1 == 0
    Y = Fr(s0, 4)
    Z = beta + rho
    D = 1
    for qq in (Y, Z):
        qq = Fr(qq)
        D = D * qq.denominator // gcd(D, qq.denominator)
    lam = value(X, Y, Z)
    return X, Y, Z, D, lam


def scores(X, Y, D, lam):
    d = D * (X - Y)
    L = abs(lam * D)
    H = max(abs(D * X), abs(D * Y))
    c3 = float(mp.log(L) / mp.log(abs(d))) if abs(d) > 1 else float('nan')
    prod = float(mp.log10(L) + mp.log10(abs(d)) + mp.log10(mp.log(abs(d)))) if abs(d) > 1 else float('nan')
    return c3, prod


def law(p, q):
    """log10 of (p+q)!^2/(p! q!)"""
    return float(2 * mp.log10(mp.factorial(p + q)) - mp.log10(mp.factorial(p)) - mp.log10(mp.factorial(q)))


def verify(p, q):
    """G := (1+D)^(q+1)[(1+t^2)A] equals t^(p-1)*g(t), deg g <= 3, and
    R(t) = t^(p+q)/q! * int_0^1 (1-x)^q x^(p-1) g(tx) e^(tx) dx."""
    A, P0 = rigid(p, q)
    P1 = pmul(A, [1, 0, 1])
    G = list(P1)
    for _ in range(q + 1):
        G = padd(G, pder(G))
    G = ptrim(G)
    low = [k for k, c in enumerate(G) if c != 0][0]
    g = G[p - 1:]
    mp.mp.dps = 40
    t = mp.mpf(7) / 10
    lhs = mp.e ** t * peval(P1, t) + peval(P0, t)
    rhs = t ** (p + q) / mp.factorial(q) * mp.quad(lambda x: (1 - x) ** q * x ** (p - 1) * peval(g, t * x) * mp.e ** (t * x), [0, 1])
    ti = mp.mpc(0, 1)
    Ri = t_i = ti ** (p + q) / mp.factorial(q) * mp.quad(lambda x: (1 - x) ** q * x ** (p - 1) * peval(g, ti * x) * mp.e ** (ti * x), [0, 1])
    print(f"p={p} q={q}: lowest degree of G = {low} (expected p-1 = {p-1}), deg g = {len(g)-1}, |R(0.7) - integral| = {float(abs(lhs-rhs)):.2e}, R(i) from integral = {mp.nstr(Ri, 12)}, P0(i) exact = {pi_part(P0)[0]}")


def one_minus_t_pow(m):
    return [(-1) ** k * comb(m, k) for k in range(m + 1)]


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'diag'
    hdr = f"{'p':>3} {'q':>3} {'b':>3} {'log10|X|':>9} {'log10|Y|':>9} {'log10|X/Y|':>10} {'law resid':>9} {'log10 D':>8} {'log10|Lam|':>10} {'log10|Lam/Y|':>12} {'C3 score':>9} {'log10(|DL||d|log|d|)':>21}"
    print(hdr)
    def line(p, q, b):
        A, P0 = rigid(p, q)
        if b:
            m = one_minus_t_pow(4 * b)
            A, P0 = pmul(A, m), pmul(P0, m)
        X, Y, Z, D, lam = data(A, P0)
        c3, prod = scores(X, Y, D, lam)
        print(f"{p:>3} {q:>3} {b:>3} {log10abs(X):>9.2f} {log10abs(Y):>9.2f} {log10abs(X)-log10abs(Y):>10.2f} {(log10abs(X)-log10abs(Y)-law(p,q)) if not b else float('nan'):>9.2f} {log10abs(D):>8.2f} {float(mp.log10(abs(lam))):>10.3f} {float(mp.log10(abs(lam)))-log10abs(Y):>12.3f} {c3:>9.4f} {prod:>21.2f}", flush=True)
    if mode == 'diag':
        for n in list(range(2, 13)) + [16, 20, 24, 32, 40]:
            line(n, n + 2, 0)
    elif mode == 'b':
        for n in [4, 8, 12, 16, 20, 24]:
            for b in [0, n // 4, n // 2, n]:
                line(n, n + 2, b)
    elif mode == 'verify':
        for (p, q) in [(4, 6), (7, 9), (10, 5), (5, 12)]:
            verify(p, q)
    elif mode == 'ratio':
        for (p, q) in [(4, 20), (8, 40), (12, 60), (20, 4), (40, 8), (60, 12), (2, 30), (2, 60), (30, 2), (60, 2)]:
            line(p, q, 0)
