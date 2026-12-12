"""Exact pi-approximation families.  Each returns (N, M, eps) with N*pi - M = eps exactly
(N, M integers, primitive), eps as an mpmath number computed from N*pi - M at high precision
AND cross-checked against direct quadrature of the integral for small n."""
from fractions import Fraction
from math import gcd, comb
import mpmath as mp
from flint import fmpz_poly, fmpq_poly, fmpq, fmpz

def primitive(a, b):
    """a + b*pi with a,b Fractions  ->  primitive integer form N*pi - M, scale D (D*(a+b*pi) = N*pi - M)."""
    D = a.denominator * b.denominator // gcd(a.denominator, b.denominator)
    A, B = a * D, b * D
    g = gcd(int(A), int(B))
    return int(B) // g, -int(A) // g, Fraction(D, g)

# ---------- F1: int_0^1 t^{4n}(1-t)^{4n}/(1+t^2) dt = rho + (-4)^n pi/4 -------------
def F1(n):
    P = fmpz_poly([0, 1]) ** (4 * n) * fmpz_poly([1, -1]) ** (4 * n)
    P = P - fmpz_poly([(-4) ** n])
    Q, R = divmod(P, fmpz_poly([1, 0, 1]))
    assert R == 0
    rho = Fraction(0)
    for j, c in enumerate(Q.coeffs()):
        rho += Fraction(int(c), j + 1)
    return rho, Fraction((-4) ** n, 4)          # I = rho + b*pi

# ---------- F2: Salikhov / Zeilberger-Zudilin  I_{A,B}(n) ---------------------------
# R(x) = x^{2An}(x^4+6x^2+25)^{2An} / ((5+x)(5-x))^{2Bn+1},  J = -i * int_{-1-2i}^{-1+2i} R dx  (real)
def gauss_pow(re, im, k):
    """(re + i im)^k for integer k >= 0 as exact integers (x, y)."""
    x, y = 1, 0
    for _ in range(k):
        x, y = x * re - y * im, x * im + y * re
    return x, y

def F2(n, A=2, B=3):
    a, m = 2 * A * n, 2 * B * n + 1
    num = fmpz_poly([0, 1]) ** a * fmpz_poly([25, 0, 6, 0, 1]) ** a          # degree 5a
    den = fmpz_poly([25, 0, -1]) ** m                                        # (25 - x^2)^m
    E, rem = divmod(num, den) if num.degree() >= den.degree() else (fmpz_poly([0]), num)
    # divmod over Z works since lead coeff of den is +-1
    assert E * den + rem == num
    # principal part at x = -5: y = x+5,  rem(y-5) / (y^m (10-y)^m)
    # by symmetry R(-x) = R(x) the principal part at x=5 mirrors it.
    # Laurent coefficients c_j of y^{-j}: series of rem(y-5) * (10-y)^{-m} up to y^{m-1}
    remq = fmpq_poly(rem)
    sh = remq(fmpq_poly([-5, 1]))                       # rem(y-5)
    # (10-y)^{-m} = 10^{-m} sum_k C(m-1+k,k) (y/10)^k
    ser = fmpq_poly([fmpq(comb(m - 1 + k, k), 10 ** (m + k)) for k in range(m)])
    prod = (sh * ser).coeffs()
    prod = prod + [fmpq(0)] * (m - len(prod))
    c = {j: Fraction(int(prod[m - j].p), int(prod[m - j].q)) for j in range(1, m + 1)}
    # integrate along -1-2i -> -1+2i.   -i * [F(z) - F(conj z)] = 2 Im F(z), z = -1+2i
    total = Fraction(0)          # rational part
    # polynomial part
    for k, ck in enumerate(E.coeffs()):
        if ck != 0:
            _, y = gauss_pow(-1, 2, k + 1)
            total += Fraction(int(ck) * 2 * y, k + 1)
    # c_j/(5+x)^j, j>=2 : antiderivative -c_j/((j-1)(5+x)^{j-1}); at z: 5+z = 4+2i
    # c_j/(5-x)^j, j>=2 : antiderivative +c_j/((j-1)(5-x)^{j-1}); 5-z = 6-2i
    for j in range(2, m + 1):
        if c[j] == 0:
            continue
        x1, y1 = gauss_pow(4, 2, j - 1); n1 = x1 * x1 + y1 * y1     # 1/(x+iy) = (x-iy)/n
        x2, y2 = gauss_pow(6, -2, j - 1); n2 = x2 * x2 + y2 * y2
        im1 = Fraction(-y1, n1); im2 = Fraction(-y2, n2)
        total += c[j] * 2 * (-im1 + im2) / (j - 1)
    # j = 1: c_1 [log(5+x) - log(5-x)]: Im log(4+2i) - Im log(6-2i) = atan(1/2)+atan(1/3) = pi/4
    bpi = c[1] * 2 * Fraction(1, 4)
    return total, bpi            # J = total + bpi*pi

def F2_numeric(n, A=2, B=3):
    a, m = 2 * A * n, 2 * B * n + 1
    f = lambda t: (lambda x: x ** a * (x ** 4 + 6 * x * x + 25) ** a / ((25 - x * x) ** m))(mp.mpc(-1, t))
    return mp.quad(f, [-2, 0, 2])     # dx = i dt ;  -i * i * int = int

def F1_numeric(n):
    return mp.quad(lambda t: t ** (4 * n) * (1 - t) ** (4 * n) / (1 + t * t), [0, 1])

def form(fam, n, **kw):
    a, b = fam(n, **kw)
    N, M, D = primitive(a, b)
    if N < 0:
        N, M, D = -N, -M, -D
    return N, M, D

if __name__ == "__main__":
    mp.mp.dps = 60
    for n in (1, 2, 3):
        a, b = F1(n); v = mp.mpf(a.numerator) / a.denominator + mp.mpf(b.numerator) / b.denominator * mp.pi
        print("F1", n, mp.nstr(v, 15), mp.nstr(F1_numeric(n), 15))
        for (A, B) in ((2, 3), (3, 5)):
            a, b = F2(n, A, B); v = mp.mpf(a.numerator) / a.denominator + mp.mpf(b.numerator) / b.denominator * mp.pi
            print("F2", (A, B), n, mp.nstr(v, 15), mp.nstr(F2_numeric(n, A, B), 15))
