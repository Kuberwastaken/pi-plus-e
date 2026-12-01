"""Tasks 2(b), 2(c): explicit kernels t^a (1-t)^b / (1+t^2)^(c+1).

(b1) single kernel K = t^a(1-t)^b against e^t + 4/(1+t^2):   X = alpha(K), Y = Re K(i).
(b2) Hermite kernel for e (t^n(1-t)^n / n!) paired with the best ln2-free pi-kernel: growth laws.
(c)  higher-order poles: pi-coefficient = -Im Res_{t=i} / 2 ; scan of ln2-free shapes and their quality.
"""
import sys
from fractions import Fraction as Fr
from math import comb, factorial, gcd, log, log10
import mpmath as mp
from core import *
from pik import kint

mp.mp.dps = 50


def mono(a, b):
    return pmul([0] * a + [1], [(-1) ** k * comb(b, k) for k in range(b + 1)])


def lcmden(*qs):
    D = 1
    for q in qs:
        q = Fr(q)
        D = D * q.denominator // gcd(D, q.denominator)
    return D


def fl(q):
    q = Fr(q)
    return mp.mpf(q.numerator) / q.denominator


def b1():
    print("(b1) K = t^a (1-t)^b, Lam = int K (e^t + 4/(1+t^2)) = X e + Y pi + Z   [needs Im K(i) = 0: b = 0 mod 4, a even]")
    print(f"{'a':>4} {'b':>4} {'log10|X|':>9} {'log10|Y|':>9} {'log10 D':>8} {'log10|Lam|':>10} {'log10|D Lam|':>12} {'C3 score':>9}")
    for n in [4, 8, 12, 16, 20, 24, 32, 40]:
        a = b = n
        K = mono(a, b)
        X, beta = e_part(K)
        rat, ypi, yln = kint(pscale(K, 4), 0)
        assert yln == 0
        Y, Z = ypi, beta + rat
        D = lcmden(Y, Z)
        lam = value(X, Y, Z)
        d = D * (X - Y)
        sc = float(mp.log(abs(D * lam)) / mp.log(abs(d)))
        print(f"{a:>4} {b:>4} {log10abs(X):>9.2f} {log10abs(Y):>9.2f} {log10abs(D):>8.2f} {float(mp.log10(abs(lam))):>10.2f} {float(mp.log10(abs(D*lam))):>12.2f} {sc:>9.4f}")


def scan(maxn=24):
    """ln2-free shapes (a,b,c): Re Res = 0."""
    print("(c) ln2-free kernels t^a(1-t)^b/(1+t^2)^(c+1), 1 <= a,b <= %d, 0 <= c <= %d:  I = rat + ypi*pi" % (maxn, maxn))
    found = {}
    for a in range(1, maxn + 1):
        for b in range(1, maxn + 1):
            P = mono(a, b)
            for c in range(0, maxn + 1):
                rat, ypi, yln = kint(P, c)
                if yln == 0 and ypi != 0:
                    found[(a, b, c)] = (rat, ypi)
    return found


def quality(rat, ypi):
    D = lcmden(rat, ypi)
    I = value(0, ypi, rat)
    Yint = abs(D * ypi)
    if Yint <= 1:
        return None
    return float(-mp.log(abs(D * I)) / mp.log(Yint)), log10abs(D), log10abs(Yint), float(mp.log10(abs(I)))


def cscan():
    found = scan(24)
    print("number of ln2-free shapes:", len(found))
    # classify by residue pattern
    from collections import Counter
    cnt = Counter()
    for (a, b, c) in found:
        cnt[(a % 4, b % 4, 'c=0' if c == 0 else 'c>0')] += 1
    print("pattern (a mod 4, b mod 4, c):", sorted(cnt.items()))
    rows = []
    for (a, b, c), (rat, ypi) in found.items():
        q = quality(rat, ypi)
        if q:
            rows.append((q[0], a, b, c) + q[1:])
    rows.sort(reverse=True)
    print("best 15 by kappa = -log|D I| / log|D ypi|  (a pi-form D*I = Y pi + Z with |D I| = |Y|^(-kappa); kappa > 0 means D*I < 1):")
    print(f"{'kappa':>8} {'a':>3} {'b':>3} {'c':>3} {'log10 D':>8} {'log10|Y|':>9} {'log10|I|':>9}")
    for r in rows[:15]:
        print(f"{r[0]:>8.4f} {r[1]:>3} {r[2]:>3} {r[3]:>3} {r[4]:>8.2f} {r[5]:>9.2f} {r[6]:>9.2f}")
    return found


def family(shape, ns):
    """shape = (a,b,c) per unit n; prints growth law of ln2-free members."""
    print(f"family (a,b,c) = n*{shape}:")
    print(f"{'n':>4} {'yln':>6} {'log10 D':>8} {'log10|Y|':>9} {'log10|I|':>9} {'log10|D I|':>10} {'kappa':>8}")
    for n in ns:
        a, b, c = (shape[0] * n, shape[1] * n, shape[2] * n)
        rat, ypi, yln = kint(mono(a, b), c)
        D = lcmden(rat, ypi, yln)
        I = value(0, ypi, rat, tau=yln / 2)
        Yint = abs(D * ypi)
        kap = float(-mp.log(abs(D * I)) / mp.log(Yint)) if Yint > 1 else float('nan')
        print(f"{n:>4} {'0' if yln == 0 else 'ne0':>6} {log10abs(D):>8.2f} {log10abs(Yint):>9.2f} {float(mp.log10(abs(I))):>9.2f} {float(mp.log10(abs(D*I))):>10.2f} {kap:>8.4f}")


def b2():
    """Hermite e-form (A = t^n(1-t)^n/n!) + pi-form from t^(4m)(1-t)^(4m)/(1+t^2)^(c+1) with the best ln2-free shape found."""
    print("(b2) e-side alone: A_n = t^n(1-t)^n/n!  ->  X_n e + beta_n")
    print(f"{'n':>4} {'log10|X_n|':>10} {'log10|Lam_e|':>12} {'-log|Lam_e|/log|X_n|':>20}")
    for n in [2, 4, 8, 16, 32, 64]:
        K = mono(n, n)
        X, beta = e_part(K)
        f = factorial(n)
        assert X % f == 0 and beta % f == 0
        X //= f; beta //= f
        lam = value(X, 0, beta)
        print(f"{n:>4} {log10abs(X):>10.2f} {float(mp.log10(abs(lam))):>12.2f} {float(-mp.log(abs(lam))/mp.log(abs(X))):>20.4f}")


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'b1':
        b1()
    elif mode == 'b2':
        b2()
    elif mode == 'cscan':
        cscan()
    elif mode == 'fam':
        for shape in [(4, 4, 0), (1, 1, 1), (2, 4, 3), (4, 2, 3), (1, 3, 2), (3, 1, 2)]:
            family(shape, [4, 8, 12, 16, 24, 32, 48] if shape != (4, 4, 0) else [1, 2, 4, 8, 12, 16, 24])
