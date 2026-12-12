"""Task 4: the classical obstruction for K_n in Z[t] approximating q*g(t),
    g(t) = e^(-t) (theta - 3 - t^2 + 4t - 4 arctan t) = e^(-t) (theta - u(t)),   u = 3 - 4t + t^2 + 4 arctan t.

Exact facts used (all checked below):
  g^(k)(0) = (-1)^k (theta - sigma_k),  sigma_k in Z   (sigma_k = sum_j C(k,j) (-1)^j u^(j)(0)).
  g(1) = 1, g'(1) = -1, g''(1) = 1,  g'''(1) = -1 - 2/e  (irrational: no integer multiple is an integer).
Taylor at 0, degree N:  q*g_k = q (-1)^k (theta - sigma_k)/k!  in Z for k <= N.
  Independently of theta:  k! | q (sigma_{k+1} - sigma_k) ... we print the forced divisor
      T_N = lcm_{k<N} lcm(k!, (k+1)!)/gcd(., q-free part)  computed exactly as  lcm_k  k!/gcd(k!, sigma_{k+1}-sigma_k)  (lower bound, theta-free)
  and under H (theta = a/b): b | q in addition (k = 0).
"""
from fractions import Fraction as Fr
from math import factorial, gcd, comb
import mpmath as mp
import sympy as sp

mp.mp.dps = 60
theta = mp.pi + mp.e


def u_derivs(N):
    """u^(j)(0) for j <= N."""
    d = [0] * (N + 1)
    d[0] = 3
    if N >= 1:
        d[1] = 0          # -4 + 4
    if N >= 2:
        d[2] = 2
    for m in range(1, (N - 1) // 2 + 1):
        d[2 * m + 1] = 4 * (-1) ** m * factorial(2 * m)
    return d


def sigmas(N):
    ud = u_derivs(N)
    return [sum(comb(k, j) * (-1) ** j * ud[j] for j in range(k + 1)) for k in range(N + 1)]


def g(t):
    return mp.e ** (-t) * (theta - 3 - t * t + 4 * t - 4 * mp.atan(t))


def sup(f, pts=2001):
    return max(abs(f(mp.mpf(i) / (pts - 1))) for i in range(pts))


def taylor_poly(N, sig):
    return [(-1) ** k * (theta - sig[k]) / mp.factorial(k) for k in range(N + 1)]


def horner(c, t):
    r = mp.mpf(0)
    for x in reversed(c):
        r = r * t + x
    return r


def symbolic_checks():
    t, th = sp.symbols('t theta')
    gs = sp.exp(-t) * (th - 3 - t ** 2 + 4 * t - 4 * sp.atan(t))
    sig = sigmas(8)
    for k in range(9):
        v = sp.simplify(sp.diff(gs, t, k).subs(t, 0) - (-1) ** k * (th - sig[k]))
        assert v == 0, (k, v)
    vals = []
    for k in range(5):
        v = sp.simplify(sp.diff(gs, t, k).subs(t, 1).subs(th, sp.pi + sp.E))
        vals.append(v)
    print("sigma_k (k=0..12):", sigmas(12))
    print("g^(k)(1), k=0..4 (with theta = pi+e):", vals)


def bernstein(f, N):
    vals = [f(mp.mpf(k) / N) for k in range(N + 1)]
    def B(t):
        # de Casteljau
        b = list(vals)
        for r in range(1, N + 1):
            b = [(1 - t) * b[i] + t * b[i + 1] for i in range(N + 1 - r)]
        return b[0]
    return B


def hermite_err(m, sig):
    """Hermite interpolant: jets of order m at 0 (degree < m), 3 at 1.  Error sup on [0,1] (theta = pi+e numerically)."""
    T = taylor_poly(m - 1, sig)
    # g - T = t^m * h ; interpolate h at 1 to second order: h(1), h'(1), h''(1)
    def h(t):
        return (g(t) - horner(T, t)) / t ** m
    h0 = h(mp.mpf(1))
    h1 = mp.diff(h, 1, 1)
    h2 = mp.diff(h, 1, 2)
    def K(t):
        s = t - 1
        return horner(T, t) + t ** m * (h0 + h1 * s + h2 * s * s / 2)
    return sup(lambda t: g(t) - K(t), 801)


if __name__ == '__main__':
    symbolic_checks()
    NS = [4, 8, 12, 16, 24, 32, 48, 64]
    sig = sigmas(max(NS) + 2)
    print()
    print("Columns: N | Taylor at 0: log10 T_N (forced divisor of q, theta-free part; in addition b | q), sup|g - T_N g|, log10(min q * err)")
    print("         | Hermite (N-2 jets at 0, 3 jets at 1 = all the rational ones): same forced divisor at order N-3, sup error")
    print("         | Bernstein B_N: no q makes q*g(k/N) integral (transcendental nodes); sup|g - B_N g|; degree needed for q*err < 1 at q = 1e250")
    print(f"{'N':>3} | {'log10 T_N':>9} {'log10 N!':>8} {'Taylor err':>10} {'log10 q*err':>11} | {'Herm err':>9} {'log10 q*err':>11} | {'Bern err':>9} {'N*err':>7}")
    for N in NS:
        # forced divisor from consecutive Taylor conditions
        TN = 1
        for k in range(1, N):
            dk = sig[k + 1] - sig[k]
            f = factorial(k)
            need = f // gcd(f, abs(dk)) if dk != 0 else 1
            TN = TN * need // gcd(TN, need)
        T = taylor_poly(N, sig)
        et = sup(lambda t: g(t) - horner(T, t), 401)
        TNh = 1
        for k in range(1, N - 3):
            dk = sig[k + 1] - sig[k]
            f = factorial(k)
            need = f // gcd(f, abs(dk)) if dk != 0 else 1
            TNh = TNh * need // gcd(TNh, need)
        eh = hermite_err(N - 2, sig)
        B = bernstein(g, N)
        eb = sup(lambda t: g(t) - B(t), 201)
        l = lambda x: float(mp.log10(x))
        print(f"{N:>3} | {l(TN):>9.2f} {l(factorial(N)):>8.2f} {float(et):>10.2e} {l(TN)+l(et):>11.2f} | {float(eh):>9.2e} {l(TNh)+l(eh):>11.2f} | {float(eb):>9.2e} {float(N*eb):>7.4f}")
    print()
    print("endpoint defect (the only obstruction that survives rounding): K(0) in Z versus q*g(0) = q*(theta-3):  error >= dist(q*theta, Z).")
