# deepest Farey pair p1/q1 < L < U < p2/q2 with p2 q1 - p1 q2 = 1 (Stern-Brocot descent)
from fractions import Fraction as Fr
from math import factorial
import sys
def bracket(L,U):
    a,b,c,d=0,1,1,0   # left = a/b, right = c/d (1/0 = +inf); start with floor
    fl=L.numerator//L.denominator; a,b,c,d=fl,1,fl+1,1
    assert Fr(a,b)<L and U<Fr(c,d)
    while True:
        m=Fr(a+c,b+d)
        if m<=L: 
            # jump: largest k with (a+k c)/(b+k d) <= L
            lo,hi=1,1
            while Fr(a+hi*c,b+hi*d)<=L: hi*=2
            while lo<hi:
                k=(lo+hi+1)//2
                if Fr(a+k*c,b+k*d)<=L: lo=k
                else: hi=k-1
            a,b=a+lo*c,b+lo*d
            if Fr(a,b)==L: raise SystemExit("endpoint hit")
        elif m>=U:
            lo,hi=1,1
            while Fr(c+hi*a,d+hi*b)>=U: hi*=2
            while lo<hi:
                k=(lo+hi+1)//2
                if Fr(c+k*a,d+k*b)>=U: lo=k
                else: hi=k-1
            c,d=c+lo*a,d+lo*b
        else:
            return a,b,c,d
def ebounds(n):
    S=sum(Fr(1,factorial(m)) for m in range(n)); err=Fr(n+1,factorial(n)*n); return S,err
for D,n in [(20,None),(40,36),(60,50),(100,75),(200,122),(500,254)]:
    if D==20:
        plo,phi=Fr(314159265358979323846,10**20),Fr(314159265358979323847,10**20)
        ec=Fr(363916618873,133877442384); eerr=Fr(1,10**20); elo,ehi=ec-eerr,ec+eerr
    else:
        ln=[l for l in open(f"wit_{D}.txt") if l.startswith(("LO ","HI "))]
        plo=Fr(int(ln[0].split()[1]),int(ln[0].split()[2])); phi=Fr(int(ln[1].split()[1]),int(ln[1].split()[2]))
        S,err=ebounds(n); assert err<Fr(1,10**(D+1)), (D,n,float(err)); elo,ehi=S-err,S+err
    L,U=plo+elo,phi+ehi
    a,b,c,d=bracket(L,U)
    assert c*b-a*d==1
    print(f"D={D} n={n} width={float(U-L):.2e} bracket {a}/{b} .. {c}/{d}  => q >= {b+d} (~10^{len(str(b+d))-1})")
