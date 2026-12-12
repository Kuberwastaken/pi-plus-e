"""Task 1: the coordinator's baseline, reproduced exactly.

R_n = Q_n e^t - P_n (diagonal Pade).  R = c_n R_n + c_{n+1} R_{n+1}, deg c <= 1, (1+t^2) | c_n Q_n + c_{n+1} Q_{n+1},
P0 = -(c_n P_n + c_{n+1} P_{n+1}) with P0(i) real.  Lambda = int_0^1 R/(1+t^2).
"""
import sys
from fractions import Fraction as Fr
from math import factorial, gcd
import mpmath as mp
from core import *


def gauss(p):
    """value of integer poly at i as (re, im)."""
    re = im = 0
    for k, c in enumerate(p):
        m = k % 4
        if m == 0: re += c
        elif m == 1: im += c
        elif m == 2: re -= c
        else: im -= c
    return re, im


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def baseline(n, check=False):
    Qn, Qn1, Pn, Pn1 = pade_Q(n), pade_Q(n + 1), pade_P(n), pade_P(n + 1)
    qn, qn1 = gauss(Qn), gauss(Qn1)
    # (a+bi) Qn(i) + (c+di) Qn1(i) = 0 ;  c+di = u*Qn(i), a+bi = -u*Qn1(i), u in Q(i).
    # P0(i) = u*(Qn1 Pn - Qn Pn1)(i) = u*kappa*i^(2n+1); choose u to make it real and minimal.
    W = padd(pmul(Qn1, Pn), pscale(pmul(Qn, Pn1), -1))
    Wt = ptrim(W)
    assert all(c == 0 for c in Wt[:2 * n + 1]) and len(Wt) == 2 * n + 2
    kappa = Wt[2 * n + 1]
    best = None
    # u ranges over (x+iy)/g; enumerate the 4 units times 1/g for g | 2 in Z[i] and keep integral ones
    for den in (1, 2):
        for u in [(1, 0), (0, 1), (1, 1), (1, -1)]:
            uu = (Fr(u[0], den), Fr(u[1], den))
            cd = gmul(uu, qn)
            ab = gmul((-uu[0], -uu[1]), qn1)
            if any(Fr(x).denominator != 1 for x in cd + ab):
                continue
            cn, cn1 = [int(ab[0]), int(ab[1])], [int(cd[0]), int(cd[1])]
            P1 = padd(pmul(cn, Qn), pmul(cn1, Qn1))
            A, r0, r1 = pdivmod_1pt2(P1)
            assert r0 == 0 and r1 == 0
            P0 = pscale(padd(pmul(cn, Pn), pmul(cn1, Pn1)), -1)
            X, beta, s0, s1, rho = form(A, P0)
            if s1 != 0:
                continue
            cand = (abs(s0), cn, cn1, A, P0, X, beta, s0, rho)
            if best is None or cand[0] < best[0]:
                best = cand
    _, cn, cn1, A, P0, X, beta, s0, rho = best
    Y = Fr(s0, 4)
    Z = beta + rho
    lam = value(X, Y, Z)
    out = dict(n=n, kappa=kappa, cn=cn, cn1=cn1, X=X, Y=Y, Z=Z, rho=rho, lam=lam, A=A, P0=P0)
    if check:
        mp.mp.dps = 60
        f = lambda t: (mp.e ** t * peval(A, t) * (1 + t * t) + peval(P0, t)) / (1 + t * t)
        out['quad'] = mp.quad(f, [0, 1])
        # also check the Pade remainder identity at t = 1/3
        t = mp.mpf(1) / 3
        lhs = peval(pade_Q(n), t) * mp.e ** t - peval(pade_P(n), t)
        rhs = (-1) ** n * t ** (2 * n + 1) / mp.factorial(n) * mp.quad(lambda x: x ** n * (1 - x) ** n * mp.e ** (t * x), [0, 1])
        out['pade_id_err'] = abs(lhs - rhs)
    return out


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    print("Baseline: R = c_n R_n + c_{n+1} R_{n+1}.  D = denominator needed to make (X,Y,Z) integral (from Y in Z/4.. and rho).")
    print("score = log|D*Lam| / log|D*(X-Y)|   (C3 needs score < -1, strictly: |Lam||X-Y|log|X-Y| -> 0)")
    print(f"{'n':>3} {'kappa':>5} {'Y':>5} {'log10|X|':>10} {'log10 (2n)!/n!':>14} {'log10 D':>8} {'Lam (raw)':>12} {'n*Lam':>8} {'D*Lam':>11} {'C3 score':>9} {'raw score':>9} {'log10(|L||d|log|d|)':>20}")
    for n in range(1, N + 1):
        o = baseline(n, check=(n <= 6))
        X, Y, Z, lam = o['X'], o['Y'], o['Z'], o['lam']
        D = 1
        for q in (Y, Z):
            q = Fr(q)
            D = D * q.denominator // gcd(D, q.denominator)
        d = D * (X - Y)
        lamD = lam * D
        raw = float(mp.log(abs(lam)) / mp.log(abs(X - Y))) if abs(X - Y) > 1 else float('nan')
        if abs(d) <= 1:
            sc = prod = float('nan')
        else:
            sc = float(mp.log(abs(lamD)) / mp.log(abs(d)))
            prod = float(mp.log10(abs(lamD)) + mp.log10(abs(d)) + mp.log10(mp.log(abs(d))))
        extra = ''
        if 'quad' in o:
            extra = f"  [quad-check {float(abs(o['quad'] - lam)):.1e}, Pade-id {float(o['pade_id_err']):.1e}]"
        print(f"{n:>3} {o['kappa']:>5} {str(Y):>5} {log10abs(X):>10.3f} {log10abs(factorial(2*n)//factorial(n)):>14.3f} {log10abs(D):>8.3f} {float(lam):>12.4e} {float(n*lam):>8.4f} {float(lamD):>11.3e} {sc:>9.4f} {raw:>9.4f} {prod:>20.2f}{extra}")
        if n <= 3:
            print("     c_n =", o['cn'], " c_{n+1} =", o['cn1'], " X =", X, " Z =", Z)
