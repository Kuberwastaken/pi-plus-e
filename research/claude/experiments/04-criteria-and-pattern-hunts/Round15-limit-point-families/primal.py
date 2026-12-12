"""Task 4 (primal): series for pi whose partial sums have denominator dividing n!; n!*tail against 1/n.
   Also: frac(n! pi) statistics, and L3 metric for LLL forms / explicit forms."""
import sys
from fractions import Fraction
from math import factorial, log10, comb
import mpmath as mp
from flint import fmpz_mat

mp.mp.dps = 700

def greedy(termf, n, kmax=4000):
    """largest K such that every partial sum S_0..S_K has denominator dividing n!; returns K, tail=pi - S_K"""
    F = factorial(n); S = Fraction(0); K = -1; best = None
    for k in range(kmax):
        S2 = S + termf(k)
        if F % S2.denominator != 0:
            break
        S = S2; K = k
    tail = mp.pi - mp.mpf(S.numerator) / S.denominator
    return K, tail

series = {
 "Leibniz 4*sum (-1)^k/(2k+1)": lambda k: Fraction(4 * (-1) ** k, 2 * k + 1),
 "Euler 2*sum 2^k k!^2/(2k+1)!": lambda k: Fraction(2 ** (k + 1) * factorial(k) ** 2, factorial(2 * k + 1)),
 "4atan(1/2)+4atan(1/3)": lambda k: Fraction(4 * (-1) ** k, (2 * k + 1) * 2 ** (2 * k + 1)) + Fraction(4 * (-1) ** k, (2 * k + 1) * 3 ** (2 * k + 1)),
 "BBP base 16": lambda k: Fraction(1, 16 ** k) * (Fraction(4, 8 * k + 1) - Fraction(2, 8 * k + 4) - Fraction(1, 8 * k + 5) - Fraction(1, 8 * k + 6)),
 "arcsin: 6*sum C(2k,k)/(16^k (2k+1) 2)": lambda k: Fraction(3 * comb(2 * k, k), 16 ** k * (2 * k + 1)),
}
print("series | n | K(n) | log10(n! * |tail|) | needed < log10(1/n) | log10 n!")
for name, f in series.items():
    for n in (20, 50, 100, 200, 400):
        K, tail = greedy(f, n)
        print(f" {name:38s} n={n:4d} K={K:4d}  {float(mp.log10(abs(tail)) + mp.log10(mp.factorial(n))):9.1f}   {-log10(n):6.2f}   {float(mp.log10(mp.factorial(n))):7.1f}")
sys.stdout.flush()

# factorial digits of pi
mp.mp.dps = 9600
NMAX = 3000
pi_ = +mp.pi
cnt = 0; near = []; hits = []
f = mp.mpf(1)
fr_prev = mp.frac(pi_)   # 1! pi
for n in range(2, NMAX + 1):
    v = n * fr_prev
    c = int(mp.floor(v)); fr_prev = v - c          # c_n = floor(n * frac((n-1)! pi)), frac(n! pi)
    if c == n - 2:
        cnt += 1; hits.append(n)
    s = n * (1 - fr_prev)                          # under H -> 1
    if 0.5 < s < 1.5: near.append(n)
print(f"\nfactorial digits c_n of pi, 2<=n<={NMAX}: c_n = n-2 for {cnt} values of n: {hits}")
print(f"   (H predicts c_n = n-2 for ALL n > b; random model predicts ~ sum 1/n = {sum(1/n for n in range(2,NMAX+1)):.1f})")
print(f"   n with n*(1-frac(n! pi)) in (0.5,1.5) (H: all large n): {near}")

# L3 metric for LLL forms with X != Y
print("\nL3 metric  |Lambda| * |X-Y| * log|X-Y|   (must -> 0 with X != Y; needs an EXPLICIT family)")
mp.mp.dps = 200
for d in (6, 10, 20, 30, 40):
    C = 10 ** (3 * d)
    A = fmpz_mat([[1, 0, int(mp.floor(mp.e * C))], [0, 1, int(mp.floor(mp.pi * C))], [0, 0, C]])
    B = A.lll()
    for i in range(1):
        X, Y = int(B[i, 0]), int(B[i, 1])
        Z = -int(mp.nint(X * mp.e + Y * mp.pi))
        lam = abs(X * mp.e + Y * mp.pi + Z)
        D = abs(X - Y)
        print(f"  LLL scale 1e{3*d}: X={X} Y={Y}  |Lambda|=1e{float(mp.log10(lam)):.1f}  |X-Y|=1e{log10(D):.1f}  eta=-log|L|/log|X-Y|={float(-mp.log(lam)/mp.log(D)):.3f}  metric={mp.nstr(lam*D*mp.log(D),4)}")
