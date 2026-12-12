# Audit 1: "trivial baseline is eta=+1 at every fixed total degree" (Round6 §2) -- test with pure-e
# type-I Hermite-Pade forms sum_k A_k(1) e^k, deg A_k<=n, k=0..d.  F(X,Y)=P(X) has total degree d,
# top part c*X^d nonzero at (1,-1), so it is an admissible form for the (Omega) criterion.
from fractions import Fraction as Fr
from math import factorial, comb, gcd
import mpmath as mp
def hermite(D,n):
    A=[]
    for j in range(D+1):
        ser=[Fr(1)]+[Fr(0)]*n; pref=Fr(1)
        for k in range(D+1):
            if k==j: continue
            cc=j-k; pref/=Fr(cc)**(n+1)
            f=[Fr((-1)**r*comb(n+r,r),cc**r) for r in range(n+1)]
            new=[Fr(0)]*(n+1)
            for a_ in range(n+1):
                if ser[a_]==0: continue
                for b_ in range(n+1-a_): new[a_+b_]+=ser[a_]*f[b_]
            ser=new
        A.append([pref*ser[n-m]/factorial(m) for m in range(n+1)])
    return A
print(" d   n   log10H    eta   (bar: eta>d; Round6 claims trivial baseline = 1)")
for D in [1,2,3,4]:
    for n in [10,20,40,80,160]:
        if D>=3 and n>80: continue
        A=hermite(D,n)
        vals=[sum(row) for row in A]           # A_k(1)
        L=1
        for x in vals: L=L*x.denominator//gcd(L,x.denominator)
        c=[int(x*L) for x in vals]; g=0
        for x in c: g=gcd(g,abs(x))
        c=[x//g for x in c]; H=max(abs(x) for x in c)
        mp.mp.dps=int((D+2)*len(str(H)))+60
        val=abs(sum(c[k]*mp.e**k for k in range(D+1)))
        print(f" {D}  {n:3d}  {len(str(H)):5d}   {float(-mp.log(val)/mp.log(H)):+.3f}",flush=True)
