"""Task 2(c)/(d): residue version with a pole of order c+1 at +-i.

R(t) = e^t (1+t^2)^(c+1) A(t) + P0(t) = O(t^(p+q)),  deg A <= p, deg P0 <= q,  ln2-coefficient of int_0^1 P0/(1+t^2)^(c+1) = 0.
Lam = int_0^1 R/(1+t^2)^(c+1) = X e + Y pi + Z,  X = alpha(A), Y = -Im Res_{t=i}[R/(1+t^2)^(c+1)]/2:
the pi-coefficient now sees the c-jet of R at i ("large coefficient" through the residue).
"""
import sys
from fractions import Fraction as Fr
from math import factorial, gcd, comb
import mpmath as mp
from flint import fmpz_mat
from core import *
from pik import kint, digits


def one_plus_t2_pow(m):
    r = [0] * (2 * m + 1)
    for k in range(m + 1):
        r[2 * k] = comb(m, k)
    return r


def rigidc(p, q, c):
    M = p + q
    w0 = one_plus_t2_pow(c + 1)
    # w_k = [t^k] (1+t^2)^(c+1) e^t
    wc = {}
    def w(k):
        if k < 0:
            return Fr(0)
        if k not in wc:
            wc[k] = sum(Fr(w0[m], factorial(k - m)) for m in range(0, min(k, 2 * c + 2) + 1))
        return wc[k]
    rows = []
    for k in range(q + 1, M):
        rows.append([w(k - j) * factorial(k) for j in range(p + 1)])
    # ln2 condition: v_c of P0, linear in A: compute for each basis vector A = t^j
    row = []
    for j in range(p + 1):
        P0j = [-w(k - j) * factorial(q) for k in range(q + 1)]
        ds, _ = digits(P0j, c + 1)
        row.append(ds[c][1])
    rows.append(row)
    den = 1
    for r in rows:
        for x in r:
            den = den * Fr(x).denominator // gcd(den, Fr(x).denominator)
    Mx = fmpz_mat([[int(x * den) for x in r] for r in rows])
    N, nullity = Mx.nullspace()
    assert nullity == 1, nullity
    A = [int(N[j, 0]) for j in range(p + 1)]
    P0 = [-sum(A[j] * w(k - j) for j in range(p + 1)) for k in range(q + 1)]
    den = 1
    for x in P0:
        den = den * x.denominator // gcd(den, x.denominator)
    A = [a * den for a in A]
    P0 = [int(x * den) for x in P0]
    g = 0
    for x in A + P0:
        g = gcd(g, x)
    return [a // g for a in A], [x // g for x in P0]


if __name__ == '__main__':
    print(f"{'p':>3} {'q':>3} {'c':>3} {'log10|X|':>9} {'log10|Y|':>9} {'log10|X/Y|':>10} {'log10 D':>8} {'log10|Lam|':>10} {'log10|Lam/Y|':>12} {'C3 score':>9}")
    for n in [4, 8, 12, 16, 20, 24]:
        for c in [0, n // 4, n // 2, n]:
            p, q = n, n + 2 + 2 * c
            A, P0 = rigidc(p, q, c)
            X, beta = e_part(A)
            rat, ypi, yln = kint(P0, c)
            assert yln == 0
            Y, Z = ypi, beta + rat
            D = 1
            for qq in (Y, Z):
                D = D * Fr(qq).denominator // gcd(D, Fr(qq).denominator)
            lam = value(X, Y, Z)
            d = D * (X - Y)
            sc = float(mp.log(abs(D * lam)) / mp.log(abs(d)))
            print(f"{p:>3} {q:>3} {c:>3} {log10abs(X):>9.2f} {log10abs(Y):>9.2f} {log10abs(X)-log10abs(Y):>10.2f} {log10abs(D):>8.2f} {float(mp.log10(abs(lam))):>10.3f} {float(mp.log10(abs(lam)))-log10abs(Y):>12.3f} {sc:>9.4f}", flush=True)
