"""L4 dual: pi-adapted N_k (N_k*pi - M_k = eps_k exactly), test ||m N_k e|| against m*eps_k,
then structure of N_k and the factorial-lift trade-off."""
import sys, random
from math import gcd, factorial, log, log10
import mpmath as mp
from sympy import factorint
from families import F1, F2, form

MMAX = 10 ** 4

def frac_bits(Nint, const_fixed, P):
    """frac(N*const) as integer / 2^P, const_fixed = floor(const * 2^P0) with P0 >= P + bitlen(N) + 64"""
    return None

def analyse(name, fam, ns, kw):
    print(f"\n===== family {name} =====")
    print("n  log10N  log10|eps|  kappa=-log eps/log N | fails(m<=1e4) first_fail  min_m ||mNe||/(m eps)  min m*||mNe|| | J0 (J0!|N)  P+(N) | lift: J*  log10 c  depth I  I/J*")
    rows = []
    for n in ns:
        N, M, D = form(fam, n, **kw)
        dig = int(log10(N)) + 80 if N > 1 else 80
        mp.mp.dps = dig + 40
        eps = N * mp.pi - M
        aeps = abs(eps)
        P = int((dig + 30) * 3.33)
        x = mp.frac(N * mp.e)
        X = int(mp.floor(x * mp.mpf(2) ** P)); MOD = 1 << P; HALF = MOD >> 1
        E = int(mp.floor(aeps * mp.mpf(2) ** P))           # eps scaled
        fails = 0; first = None; minratio = None; minq = None
        y = 0
        for m in range(1, MMAX + 1):
            y = (y + X) % MOD
            d = y if y < HALF else MOD - y                # ||m N e|| * 2^P
            if d <= m * E:
                fails += 1
                if first is None: first = m
            r = (d, m * E)
            if minratio is None or d * minratio[1] < minratio[0] * m * E:
                minratio = (d, m * E)
            q = m * d
            if minq is None or q < minq: minq = q
        ratio = mp.mpf(minratio[0]) / minratio[1] if E > 0 else mp.inf
        mq = mp.mpf(minq) / MOD
        # structure
        J0 = 1
        while N % factorial(J0 + 1) == 0: J0 += 1
        Pplus = "-"
        if N < 10 ** 60:
            try:
                f = factorint(N, limit=10 ** 6)
                big = max(f)
                Pplus = f"{big:.3e}" + ("" if big < 10 ** 12 else "(cofactor,maybe composite)")
            except Exception as ex:
                Pplus = "?"
        # lift trade-off: N' = lcm(N, J!), eps' = eps * J!/gcd(N,J!), c = N/gcd(N,J!)
        Jstar = 0; cstar = N; 
        J = 1
        while True:
            g = gcd(N, factorial(J))
            epsp = aeps * (factorial(J) // g)
            if epsp * 2 * (J + 1) < 1:
                Jstar = J; cstar = N // g
                J += 1
            else:
                break
            if J > 5000: break
        depth = 0; prod = 1
        while prod <= cstar:
            depth += 1; prod *= (Jstar + depth)
        kappa = -mp.log(aeps) / mp.log(N)
        print(f"{n:3d} {float(mp.log10(N)):8.2f} {float(mp.log10(aeps)):9.2f} {float(kappa):7.4f} | {fails:5d} {str(first):>6} {mp.nstr(ratio,4):>12} {mp.nstr(mq,4):>10} | {J0:3d} {Pplus} | {Jstar:4d} {float(mp.log10(cstar)):8.2f} {depth:4d} {depth/max(Jstar,1):6.2f}")
        sys.stdout.flush()
        rows.append((n, N, M, aeps))
    return rows

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("F1", "all"):
        analyse("F1: t^{4n}(1-t)^{4n}/(1+t^2) on [0,1] (primitive form)", F1, [1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 30, 40], {})
    if which in ("F2", "all"):
        analyse("F2: Zeilberger-Zudilin (A,B)=(2,3)", F2, [1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 30, 40, 50, 60], dict(A=2, B=3))
    if which in ("F3", "all"):
        analyse("F3: Salikhov (A,B)=(3,5)", F2, [1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 30], dict(A=3, B=5))
