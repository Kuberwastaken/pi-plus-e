"""(a) first failing multiplier m vs eps^{-1/2};  (b) the rational-denominator lower bound for ||N e||:
   N e = N*A_T/T! + N*r_T/T!,  A_T = floor(T! e);  ||N A_T/T!|| >= gcd(T!, N A_T)/T! unless it is an integer;
   (c) factorial content of N_k."""
import sys
from math import gcd, factorial, log10
import mpmath as mp
from families import F1, F2, form

def first_fail(N, aeps, mmax):
    dig = int(log10(N)) + 60
    mp.mp.dps = dig + 40
    P = int((dig + 30) * 3.33)
    X = int(mp.floor(mp.frac(N * mp.e) * mp.mpf(2) ** P)); MOD = 1 << P; HALF = MOD >> 1
    E = int(mp.floor(aeps * mp.mpf(2) ** P))
    y = 0; mE = 0
    for m in range(1, mmax + 1):
        y += X
        if y >= MOD: y -= MOD
        mE += E
        d = y if y < HALF else MOD - y
        if d <= mE:
            return m
    return None

print("(a) Zeilberger-Zudilin forms: first m with ||m N e|| <= m*eps, against eps^(-1/2)")
for n in (1, 2, 3, 4, 5):
    N, M, D = form(F2, n, A=2, B=3)
    mp.mp.dps = int(log10(N)) + 120
    aeps = abs(N * mp.pi - M)
    ff = first_fail(N, aeps, 6 * 10 ** 6)
    print(f"  n={n} eps=1e{float(mp.log10(aeps)):.2f}  eps^-1/2=1e{float(-mp.log10(aeps)/2):.2f}  first failing m = {ff}")
    sys.stdout.flush()

print("\n(b) rational lower bound  ||N e|| >= gcd(T!, N*A_T)/T! - N/(T*T!)   (T minimal with N/(T*T!) < eps/4)")
print(" fam n | log10 N  log10 eps | T  log10 T!  log10 gcd(T!,N)  log10 gcd(T!,N*A_T) | log10 LB   needed: log10 eps | deficit (orders) | actual log10 ||N e||")
for name, fam, ns, kw in (("F1", F1, [5, 10, 20, 40], {}), ("ZZ", F2, [5, 10, 20, 40, 60], dict(A=2, B=3)), ("Sal", F2, [5, 10, 20, 30], dict(A=3, B=5))):
    for n in ns:
        N, M, D = form(fam, n, **kw)
        mp.mp.dps = int(log10(N)) + 200
        aeps = abs(N * mp.pi - M)
        T = 1
        while mp.mpf(N) / (T * factorial(T)) >= aeps / 4: T += 1
        Tf = factorial(T)
        A = sum(Tf // factorial(j) for j in range(T + 1))
        g1 = gcd(Tf, N); g2 = gcd(Tf, N * A)
        x = mp.frac(N * mp.e); dist = min(x, 1 - x)
        LB = mp.mpf(g2) / Tf
        print(f" {name:3s} {n:3d} | {float(mp.log10(N)):7.1f} {float(mp.log10(aeps)):8.1f} | {T:4d} {float(mp.log10(Tf)):8.1f} {float(mp.log10(g1)):8.1f} {float(mp.log10(g2)):8.1f} | {float(mp.log10(LB)):8.1f}  {float(mp.log10(aeps)):8.1f} | {float(mp.log10(aeps)-mp.log10(LB)):8.1f} | {float(mp.log10(dist)):6.2f}")
        sys.stdout.flush()

print("\n(c) factorial content: largest J with J! | N (primitive form), and with J! | N*2^s*3^s (free 2,3-power), s=10^6")
for name, fam, ns, kw in (("F1", F1, [10, 20, 40, 80], {}), ("ZZ", F2, [10, 20, 40, 60], dict(A=2, B=3))):
    for n in ns:
        N, M, D = form(fam, n, **kw)
        J0 = 1
        while N % factorial(J0 + 1) == 0: J0 += 1
        N2 = N * 2 ** 2000 * 3 ** 2000
        J1 = 1
        while N2 % factorial(J1 + 1) == 0: J1 += 1
        print(f" {name} n={n}: log10 N = {log10(N):.1f}; J0 = {J0} (log10 J0! = {log10(factorial(J0)):.1f}); with free 2,3-powers J = {J1} (log10 J! = {log10(factorial(J1)):.1f})")
