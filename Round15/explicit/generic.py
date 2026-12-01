"""What lattice reduction gives once the family is rich enough (image = Z^3, see freemult.py): the generic forms.
These numbers always 'confirm' C2/C3 and prove nothing (the hypothetical denominator exceeds 10^250).

(i)  LLL on (1, e, pi) at height 10^k:  shortest form, d = X - Y, C3 product |Lam| |d| log|d|.
(ii) C2 with d = 1:  Y with |Y| <= 10^k minimising ||Y (pi+e) + e||  (Babai on a 2-dim lattice).
"""
import mpmath as mp
from flint import fmpz_mat

mp.mp.dps = 200
E, PI = mp.e, mp.pi
TH = E + PI


def lll_form(k):
    C = 10 ** (3 * k)
    B = fmpz_mat([[1, 0, 0, int(mp.floor(E * C))], [0, 1, 0, int(mp.floor(PI * C))], [0, 0, 1, C]])
    L = B.lll()
    best = None
    for i in range(3):
        X, Y, Z = int(L[i, 0]), int(L[i, 1]), int(L[i, 2])
        lam = X * E + Y * PI + Z
        if X != Y and (best is None or abs(lam) < abs(best[3])):
            best = (X, Y, Z, lam)
    return best


def c2_d1(k):
    """min ||Y theta + e|| for |Y| <= 10^k via Babai nearest plane in lattice rows (theta*C, 1), (C, 0), scaled."""
    H = 10 ** k
    C = 10 ** (2 * k + 5)
    # lattice vectors: Y*(round(theta*C), W) + Z*(C, 0), W = C/H ; target (-e*C, 0)
    W = C // H
    B = fmpz_mat([[int(mp.nint(TH * C)), W], [C, 0]]).lll()
    b = [[int(B[i, j]) for j in range(2)] for i in range(2)]
    t = [-(E * C), mp.mpf(0)]
    # solve t = x0 b0 + x1 b1 over reals, round
    det = b[0][0] * b[1][1] - b[0][1] * b[1][0]
    x0 = (t[0] * b[1][1] - t[1] * b[1][0]) / det
    x1 = (b[0][0] * t[1] - b[0][1] * t[0]) / det
    best = None
    for a0 in (int(mp.floor(x0)), int(mp.ceil(x0))):
        for a1 in (int(mp.floor(x1)), int(mp.ceil(x1))):
            v1 = a0 * b[0][1] + a1 * b[1][1]
            Y = v1 // W
            if Y == 0 or abs(Y) > 10 * H:
                continue
            val = Y * TH + E
            val = val - mp.nint(val)
            if best is None or abs(val) < abs(best[1]):
                best = (Y, val)
    return best


if __name__ == '__main__':
    print("(i) LLL on (1, e, pi):")
    print(f"{'k':>3} {'log10 max(|X|,|Y|)':>18} {'log10|X-Y|':>10} {'log10|Lam|':>10} {'C3 exponent log|Lam|/log|d|':>28} {'log10(|Lam||d|log|d|)':>22}")
    for k in [4, 8, 12, 16, 24, 32, 48]:
        X, Y, Z, lam = lll_form(k)
        d = abs(X - Y)
        print(f"{k:>3} {float(mp.log10(max(abs(X), abs(Y)))):>18.2f} {float(mp.log10(d)):>10.2f} {float(mp.log10(abs(lam))):>10.2f} {float(mp.log(abs(lam))/mp.log(d)):>28.3f} {float(mp.log10(abs(lam)*d*mp.log(d))):>22.2f}")
    print("(ii) C2 with d = 1:  ||Y(pi+e) + e||")
    print(f"{'k':>3} {'Y':>28} {'||Y theta + e||':>16} {'|Y| * ||.||':>12}")
    for k in [2, 4, 6, 8, 12, 16, 24]:
        r = c2_d1(k)
        if r:
            Y, val = r
            print(f"{k:>3} {Y:>28} {float(abs(val)):>16.3e} {float(abs(Y)*abs(val)):>12.3f}")
