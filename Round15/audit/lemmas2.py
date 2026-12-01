import sys
sys.set_int_max_str_digits(0)
sys.path.insert(0, "/home/claude/hunch/r15/audit")
from math import gcd, lcm, factorial
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps = 1300
e = mp.e
cf = [2]; k = 1
while len(cf) < 900:
    cf += [1, 2*k, 1]; k += 1
h0, h1, k0, k1 = 1, cf[0], 0, 1
worst = 1e9; cnt = 0
for a in cf[1:]:
    h0, h1 = h1, a*h1 + h0; k0, k1 = k1, a*k1 + k0
    if k1 > 10**600: break
    d = abs(k1*e - h1); r = d*k1*(4*mp.log(k1, 2)+8); cnt += 1
    if r < worst: worst = float(r); wq = k1
print(f"V1 {cnt} convergents of e, q<1e600: min |qe-p|*q*(4log2 q+8) = {worst:.4f} at q with {len(str(wq))} digits (claim: >1)")

# V3: Theorem 9.1 of A5_turn5: tau/gcd(tau,Y) | q, Y = D(E_K - R_K)
from cheb import cheb, at_i, eta, padd, pmul, pscal
def arc(Wp, Mv):   # 4*int_0^1 (W-M)/(1+t^2)
    w = Wp[:]; w[0] -= Mv
    S = [0]*(len(w)-2)
    for k in range(len(w)-1, 1, -1):
        S[k-2] = w[k]; w[k-2] -= w[k]; w[k] = 0
    assert w[0] == 0 and w[1] == 0
    return sum(Fr(4*x, j+1) for j, x in enumerate(S))
def Eend(Wp): return sum((-1)**j*factorial(j)*x for j, x in enumerate(Wp))
allok = True
for N in list(range(3, 41)) + [48, 64]:
    C = cheb(N)
    aN, bN = at_i(C[N]); aN1, bN1 = at_i(C[N-1])
    d = aN*bN1 - aN1*bN; g = gcd(bN1, bN); al, be = bN1//g, bN//g
    F = padd(pscal(C[N], al), pscal(C[N-1], be), -1); delta = d//g
    Hh = pmul([0, 1, -1], pmul([1, 0, 1], [1, 0, 1])); K = pmul(Hh, pmul(C[N-3], C[N-3]))
    U = -eta(K); F2 = pmul(F, F); V = eta(F2) - delta*delta
    c = gcd(U, V); tau, nu = U//c, V//c
    RF, RK = arc(F2, delta*delta), arc(K, 0)
    EF, EK = Eend(F2), Eend(K)
    D = lcm(RF.denominator, RK.denominator)
    X, Y = D*(EF-RF), D*(EK-RK); assert X.denominator == 1 and Y.denominator == 1
    X, Y = int(X), int(Y)
    num, den = tau*X + nu*Y, D*tau*delta*delta
    G = gcd(num, den); q = den//G
    ok = (q % (tau//gcd(tau, Y)) == 0)
    # (9.2): Y + D U e = -D L_K, 0 < L_K < 7
    LK = -(mp.mpf(Y) + D*U*e)/D
    ok2 = 0 < LK < 7
    if not (ok and bool(ok2) and c == 4): print("  N=",N,"divis:",ok,"LK:",mp.nstr(LK,8),"c:",c)
    allok &= ok and bool(ok2) and c == 4
print("V3 Theorem 9.1 (tau/gcd(tau,Y) | q), (9.2)-(9.3), and c_N = 4 for N=3..40,48,64:", allok)
