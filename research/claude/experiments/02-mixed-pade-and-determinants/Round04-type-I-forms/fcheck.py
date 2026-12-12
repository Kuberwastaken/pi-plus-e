# Checks on the iterated-exponential proposal F(z) = exp(i b (e^z - 1) + i (b-a) z)
from math import comb, factorial
from fractions import Fraction as Fr
from mpmath import mp, mpf, pi, e, exp, floor, mpc, fabs
# (1) recurrence A_{n+1} = v A_n + u sum C(n,k) A_k  over Z[i], and the claimed congruence for p = 1 mod 4
def A_seq(a,b,N):
    u=(0,b); v=(0,b-a); A=[(1,0)]
    mulc=lambda x,y:(x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
    for n in range(N):
        s=(0,0)
        for k in range(n+1):
            c=comb(n,k); s=(s[0]+c*A[k][0], s[1]+c*A[k][1])
        t=mulc(v,A[n]); w=mulc(u,s); A.append((t[0]+w[0],t[1]+w[1]))
    return A
ok=True
for (a,b) in ((6,1),(41,7),(211,36)):
    A=A_seq(a,b,140)
    for p in (5,13,17,29,37,41,53,61,73,89,97):
        for n in range(0,40):
            lhs=A[n+p]; rhs=(A[n+1][0]-b*A[n][1], A[n+1][1]+b*A[n][0])   # A_{n+1} + i b A_n
            if (lhs[0]-rhs[0])%p or (lhs[1]-rhs[1])%p: ok=False
print("Touchard-type congruence A_{n+p} = A_{n+1} + i b A_n (mod p), p=1 mod 4:", "holds in all tests" if ok else "FAILS")
# F(1) from the series vs closed form (sanity)
mp.dps=60
a,b=6,1; A=A_seq(a,b,200)
F1=sum(mpc(A[n][0],A[n][1])/factorial(n) for n in range(200))
print("F(1) series vs exp(i(be-a)):", mp.nstr(fabs(F1-exp(1j*(b*e-a))),5), "  |F(1)-(-1)^b| =", mp.nstr(fabs(F1-(-1)**b),8))
# (2) the decoy: g(z) = sum c_n z^n/n! with INTEGER c_n, |c_n| <= n-1, and g(1) = a/b - pi exactly (factorial-base digits)
mp.dps=400
for (a,b) in ((6,1),(41,7)):
    gamma=mpf(a)/b-pi
    c0=int(floor(gamma)); x=gamma-c0; digs=[c0,0]
    for n in range(2,160):
        x*=n; d=int(floor(x)); x-=d; digs.append(d)
    g1=sum(mpf(d)/factorial(n) for n,d in enumerate(digs))
    print(f"a/b={a}/{b}: digits c_0..c_12 = {digs[:13]},  max c_n/n = {max(d/n for n,d in enumerate(digs) if n>1):.3f},  |g(1)-(a/b-pi)| = {mp.nstr(fabs(g1-gamma),3)},  |exp(i(b g(1)-a)) - (-1)^b| = {mp.nstr(fabs(exp(1j*(b*g1-a))-(-1)**b),3)}")
