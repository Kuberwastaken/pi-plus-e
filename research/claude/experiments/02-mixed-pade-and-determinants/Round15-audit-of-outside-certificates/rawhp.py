# Independent check of archive's "raw family" (NG-04):
#  R = A + B e^z + C arctan z, deg<=n, ord_0 R >= 3n+1, endpoint C(1)=4B(1)
#  => R(1) = A(1) + B(1)(e+pi).  Claims: v2(q_n) = n + 2*floor((n+2)/4); error ~ rho^{5n}, rho=(sqrt5-1)/2
import sys
sys.set_int_max_str_digits(0)
from math import gcd, lcm, factorial, log
from fractions import Fraction as Fr
from flint import fmpz_mat
import mpmath as mp
def v2(x):
    x=abs(x); t=0
    while x%2==0: x//=2; t+=1
    return t
def run(n):
    M = 3*n
    L = 1
    for j in range(1, M+2): L = lcm(L, j)
    S = factorial(M)*L
    ex = [Fr(1, factorial(k)) for k in range(M+1)]
    at = [Fr(0)]*(M+1)
    for j in range(0, M+1):
        if j % 2 == 1: at[j] = Fr((-1)**((j-1)//2), j)
    rows = []
    for m in range(M+1):
        row = [0]*(3*n+3)
        if m <= n: row[m] = S
        for k in range(0, min(m, n)+1):
            row[n+1+k] = int(S*ex[m-k]); row[2*n+2+k] = int(S*at[m-k])
        rows.append(row)
    rows.append([0]*(n+1) + [-4]*(n+1) + [1]*(n+1))
    A = fmpz_mat(rows)
    X, nullity = A.nullspace()
    assert nullity == 1, nullity
    v = [int(X[i, 0]) for i in range(3*n+3)]
    g = 0
    for x in v: g = gcd(g, x)
    v = [x//g for x in v]
    A1 = sum(v[:n+1]); B1 = sum(v[n+1:2*n+2]); C1 = sum(v[2*n+2:])
    assert C1 == 4*B1 and B1 != 0
    G = gcd(abs(A1), abs(B1)); q = abs(B1)//G; p = -A1//G * (1 if B1 > 0 else -1)
    mp.mp.dps = len(str(q)) + 80
    s0 = mp.e + mp.pi
    ell = abs(q*s0 - p)
    hc = max(abs(x) for x in v)
    return n, v2(q), n + 2*((n+2)//4), len(str(q)), float(mp.log10(ell/q)), float(mp.log10(ell)), float(-mp.log(ell)/mp.log(max(q,abs(p)))), len(str(hc))
print("n v2(q) claimed dig(q) log10|S-p/q| log10|qS-p| eta  dig(coeff height)")
for n in [int(x) for x in sys.argv[1:]] or [1,2,3,4,5,6,7,8,9,10,12,14,16,20,24,30]:
    r = run(n); print(*[f"{x:.4f}" if isinstance(x,float) else x for x in r]); sys.stdout.flush()
