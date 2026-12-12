import sys
sys.set_int_max_str_digits(0)
sys.path.insert(0, "/home/claude/hunch/r15/audit")
from math import gcd, factorial, log2, floor
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps = 400
# V1: |q e - p| > 1/(q (4 log2 q + 8))  (archive: growing_target..., eq (17); A5_turn5 (9.5))
worst = 1e9
e = mp.e
for q in range(1, 200001):
    p = int(mp.nint(q*e)); d = abs(q*e - p)
    r = float(d*q*(4*log2(q)+8))
    if r < worst: worst = r; wq = q
print("V1 brute q<=2e5: min of |qe-p|*q*(4log2 q+8) =", worst, "at q =", wq)
# convergents up to 10^300
cf = [2]; k = 1
while len(cf) < 700:
    cf += [1, 2*k, 1]; k += 1
h0, h1, k0, k1 = 1, cf[0], 0, 1
worst = 1e9
for a in cf[1:]:
    h0, h1 = h1, a*h1 + h0; k0, k1 = k1, a*k1 + k0
    if k1 > 10**300: break
    d = abs(k1*e - h1); r = d*k1*(4*mp.log(k1, 2)+8)
    if r < worst: worst = float(r); wq = k1
print("V1 convergents q<1e300: min ratio =", worst, "at q with", len(str(wq)), "digits")

# V4: tangent numbers: 8q(2q+1)T_q/T_{q+1} -> pi^2 with relative error (8/9)9^{-q}
import sympy
def tangent(q):  # T_q = 2^{2q}(2^{2q}-1)|B_{2q}|/(2q)
    return abs(sympy.bernoulli(2*q))*2**(2*q)*(2**(2*q)-1)/(2*q)
for q in [5, 10, 20, 40]:
    Tq, Tq1 = tangent(q), tangent(q+1)
    assert Tq.q == 1 and Tq1.q == 1
    Tq, Tq1 = int(Tq), int(Tq1)
    Q = Tq1//gcd(Tq1, 8*q*(2*q+1)*Tq); P = -8*q*(2*q+1)*Tq//gcd(Tq1, 8*q*(2*q+1)*Tq)
    val = abs(P + Q*mp.pi**2)       # C_q(i pi) = P_q + Q_q (i pi)^2 up to sign convention
    print(f"V4 q={q}: |C_q(i pi)|*9^q/Q_q = {float(val*9**q/Q):.6f} (claim 8pi^2/9 = {float(8*mp.pi**2/9):.6f}); log10 Q_q = {float(mp.log10(Q)):.1f}; log10|C_q| = {float(mp.log10(val)):.1f}")

# V5: factorial digits of e+pi: C_n = floor(n! e)+floor(n! pi), x_n in (1/(n+1), 1+1/n); c_n = d_n(pi)+1 in [1,n]
mp.mp.dps = 700
al = mp.e + mp.pi
ok = True; cs = []
Cprev = None
for n in range(1, 200):
    f = factorial(n)
    C = int(mp.floor(f*mp.e)) + int(mp.floor(f*mp.pi)); x = f*al - C
    if not (mp.mpf(1)/(n+1) < x < 1 + mp.mpf(1)/n): ok = False
    if Cprev is not None:
        c = C - n*Cprev; cs.append(c)
        if not (1 <= c <= n): ok = False
    Cprev = C
print("V5 factorial-digit bounds (n<200):", ok, " #(c_n == n-1... i.e. pi-digit = n-2):", sum(1 for i, c in enumerate(cs, start=2) if c == i-1))
# identity (25): (cQ - aT)F_{a,0} + T F_{a,1} = c a! (P,Q)
a = 7; f = factorial(a); Ca = int(mp.floor(f*mp.e)) + int(mp.floor(f*mp.pi))
Ca1 = int(mp.floor(f*(a+1)*mp.e)) + int(mp.floor(f*(a+1)*mp.pi)); c = Ca1 - (a+1)*Ca
P, Q = 193, 34; T = f*P - Q*Ca
F0 = (Ca, f); F1 = (a*Ca + c, a*f)
lhs = ((c*Q - a*T)*F0[0] + T*F1[0], (c*Q - a*T)*F0[1] + T*F1[1])
print("V5 identity (25):", lhs == (c*f*P, c*f*Q))
