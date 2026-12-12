# ChatGPT priority 3 (anisotropic forms, degree 0 in e): the one explicit integral family we have.
#   W(T) = sum_k (-1)^k A_k rho^(k)(T)/k!,  rho = small integer polynomial at pi (Pade of e^z at i*pi), deg m,
#   (B; A_1..A_m) = simultaneous approximation B e^k ~ A_k.  W is an integer polynomial in T = e+pi with top coefficient
#   2B (so the top-coefficient criterion applies).  Needed: |W(e+pi)| < b^(-m) with b > 10^250.
# Here the approximations are the BEST POSSIBLE ones (LLL), for many sizes of B; we report the smallest |W(e+pi)| reached.
import mpmath as mp
from math import factorial, comb
from flint import fmpz_mat
def rho(m):
    c=[factorial(2*m-k)//(factorial(k)*factorial(m-k)) for k in range(m+1)]
    # -D(i y)-N(i y) = -sum c_k[(−i y)^k+(i y)^k] : real, even powers
    co=[0]*(m+1)
    for k in range(0,m+1,2): co[k]=-2*c[k]*(-1)**(k//2)
    return co            # co[k] = coefficient of y^k
def deriv_over_fact(co,k):   # coefficients of rho^(k)/k!
    return [comb(j,k)*co[j] for j in range(k,len(co))]
print(" m   log10|rho(pi)|   best log10|W(e+pi)| over B   (log10 B there)    needed: < %d"%(-250)+"*m")
for m in [4,6,8,10,12]:
    mp.mp.dps=400
    co=rho(m); th=mp.e+mp.pi
    best=(mp.inf,None)
    for bits in range(4,260,4):
        S=mp.mpf(2)**(bits*(m+1)//m+8)
        rows=[[1]+[int(mp.nint(S*mp.e**k)) for k in range(1,m+1)]]+[[0]+[int(S) if j==k else 0 for j in range(1,m+1)] for k in range(1,m+1)]
        M=fmpz_mat(rows).lll()
        B=abs(int(M[0,0]))
        if B==0: continue
        A=[B]+[int(mp.nint(B*mp.e**k)) for k in range(1,m+1)]
        W=[0]*(m+1)
        for k in range(m+1):
            d=deriv_over_fact(co,k)
            for j,x in enumerate(d): W[j]+=(-1)**k*A[k]*x
        val=abs(mp.polyval(W[::-1],th))
        if val<best[0]: best=(val,B)
    print(f"{m:3d}     {float(mp.log10(abs(mp.polyval(co[::-1],mp.pi)))):7.2f}          {float(mp.log10(best[0])):8.2f}                 {float(mp.log10(best[1])):6.1f}              {-250*m}")
