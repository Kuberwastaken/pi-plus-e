# ChatGPT priority 2: do Artin-Hasse / Dwork-type exponentials improve integrality enough?
# AH_3(z) = exp(z + z^3/3 + z^9/9 + ...) has 3-integral Taylor coefficients; AH_3(1) = e^{3/2} (Abel).
from fractions import Fraction as Q
from math import lcm, log10
import mpmath as mp
mp.mp.dps=60
N=243
# coefficients via  n*a_n = sum_{3^k<=n} a_{n-3^k}   (from F' = F * sum z^{3^k-1})
a=[Q(1)]+[Q(0)]*N
for n in range(1,N+1):
    s=Q(0); p=1
    while p<=n: s+=a[n-p]; p*=3
    a[n]=s/n
def v3den(x):
    d=x.denominator; v=0
    while d%3==0: d//=3; v+=1
    return v
print(" N   v3(denominator)   log10(full denominator)   log10|e^{3/2} - partial sum|     [plain exp(3): log10 den, log10 err]")
ps=Q(0); den=1
from math import factorial
for n in range(N+1):
    ps+=a[n]; den=lcm(den,a[n].denominator)
    if n in (9,27,81,243):
        err=abs(mp.e**1.5-mp.mpf(ps.numerator)/ps.denominator)
        E=sum(Q(3**k,factorial(k)) for k in range(n+1))
        e2=abs(mp.e**3-mp.mpf(E.numerator)/E.denominator)
        print(f"{n:4d}   {max(v3den(x) for x in a[:n+1]):3d}              {log10(den):8.1f}                 {float(mp.log10(err)):8.2f}                 [{log10(E.denominator):7.1f}, {float(mp.log10(e2)):8.1f}]")
