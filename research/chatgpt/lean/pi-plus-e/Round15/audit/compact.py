# Independent re-derivation of the archive's "compact mixed pencil"
#   H_k(s) = det[ C | Lam*R + s*Lam*w v^T ],  2k x 2k, affine in s.
# Own code; nothing imported from the archive.
import sys
sys.set_int_max_str_digits(0)
from math import gcd, lcm, factorial, log, log10
from fractions import Fraction as Fr
from flint import fmpz_mat, fmpz
import mpmath as mp

def build(k):
    N = 3*k  # indices up to 3k-2
    a = [1]
    for d in range(1, 2*N+2): a.append(1 - d*a[-1])
    c = [a[2*n] - (-1)**n for n in range(N)]
    rho = [Fr(0)]
    for n in range(N): rho.append(Fr(1, 2*n+1) - rho[-1])
    r = [Fr(-factorial(2*n)) + 4*rho[n] for n in range(N)]
    Lam = 1
    for o in range(1, 6*k-4, 2): Lam = lcm(Lam, o)   # 1,3,...,6k-5
    return a, c, rho, r, Lam

def Hk(k):
    a, c, rho, r, Lam = build(k)
    def M(s):
        rows = []
        for m in range(2*k):
            row = [c[m+j] for j in range(k)]
            for j in range(k):
                x = Lam*r[m+j] + s*Lam*(-1)**(m+j)
                assert x.denominator == 1
                row.append(int(x))
            rows.append(row)
        return fmpz_mat(rows)
    h0 = int(M(0).det()); h1 = int(M(1).det()) - h0
    h2 = int(M(2).det())
    assert h2 == h0 + 2*h1          # affine check
    return h0, h1, Lam, (a, c, rho, r)

def D(k1):  # prod_{r=0}^{k1-1} (r!)^2  (archive's D_{k-1} = prod_{r<=k-2})
    out = 1
    for r in range(k1): out *= factorial(r)**2
    return out

def E(k):
    Lam = 1
    for o in range(1, 6*k-4, 2): Lam = lcm(Lam, o)
    out = 1
    for j in range(k):
        L = 1
        for o in range(1, 4*k+2*j-2, 2): L = lcm(L, o)   # up to 4k+2j-3
        out *= Lam//L
    return out

def v2(n):
    n = abs(n); t = 0
    while n % 2 == 0: n //= 2; t += 1
    return t

if __name__ == "__main__":
    ks = [int(x) for x in sys.argv[1:]] or list(range(2, 21))
    print("k  dig|H1| dig(G) dig(q)  log10(ell)  log10(s0-p/q)  eta_raw   eta_reduced  DE|G  log10(G/DE) v2(G)")
    for k in ks:
        h0, h1, Lam, _ = Hk(k)
        G = gcd(abs(h0), abs(h1))
        q = abs(h1)//G
        p = -(1 if h1 > 0 else -1)*h0//G
        mp.mp.dps = int(len(str(abs(h1)))*1.2) + 80
        s0 = mp.e + mp.pi
        ell = mp.mpf(q)*s0 - mp.mpf(p)
        raw = abs(mp.mpf(h0) + mp.mpf(h1)*s0)
        hraw = max(abs(h0), abs(h1)); hred = max(q, abs(p))
        eta_raw = -mp.log(raw)/mp.log(hraw)
        eta_red = -mp.log(abs(ell))/mp.log(hred)
        DE = D(k-1)*E(k)
        div = (G % DE == 0)
        print(f"{k:2d} {len(str(abs(h1))):6d} {len(str(G)):6d} {len(str(q)):6d}  {float(mp.log10(abs(ell))):10.2f}  {float(mp.log10(abs(ell)/q)):9.3f}  {float(eta_raw):8.4f}  {float(eta_red):8.4f}  {div}  {float(mp.log10(mp.mpf(G)/DE)):8.2f} {v2(G)}  sign(ell)={'+' if ell>0 else '-'}")
        sys.stdout.flush()
