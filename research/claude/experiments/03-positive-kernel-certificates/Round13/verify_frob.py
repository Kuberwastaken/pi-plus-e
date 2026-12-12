# Independent check of ChatGPT's Round 13 claims (own code, exact arithmetic).
import sys; sys.path.insert(0,'../Round11')
from moments import moments
from fractions import Fraction as Q
def vp(x,p):
    if x==0: return 10**9
    a,b=abs(x.numerator),x.denominator; v=0
    while a%p==0: a//=p; v+=1
    while b%p==0: b//=p; v-=1
    return v
J=260
mom=moments(J+2)
c=[Q(0)]                                  # c_j = C(t^j) = sum_{i<j} (-1)^(j-1-i) m_i
for j in range(1,J+1): c.append(sum((-1)**(j-1-i)*mom[i] for i in range(j)))
def Fcoef(p,K):                            # F = 1/(2-S) over F_p, S = sum (-1)^a X^((p^a-1)/(p-1))
    S=[0]*(K+1); a=0
    while (p**a-1)//(p-1)<=K: S[(p**a-1)//(p-1)]=(-1)**a%p; a+=1
    D=[(-x)%p for x in S]; D[0]=(2-S[0])%p
    f=[0]*(K+1); inv=pow(D[0],-1,p)
    for k in range(K+1):
        s=(1 if k==0 else 0)-sum(D[i]*f[k-i] for i in range(1,k+1))
        f[k]=s*inv%p
    return f
tot=bad=0; blocks_ok=True
for p in [5,7,11,13]:
    h=(p-1)//2; K=(J-1)//h; f=Fcoef(p,K)
    for j in range(0,J):                   # valuation bound v_p(c_{j+1}) >= -floor(j/h)
        tot+=1
        if vp(c[j+1],p) < -(j//h): bad+=1
    for k in range(2,K+1):                 # boundary residue
        x=c[h*k+1]*p**k
        tot+=1
        if x.denominator%p==0 or (x.numerator*pow(x.denominator,-1,p)-4*(-1)**(h*k)*f[k])%p: bad+=1
    a=0
    while (2*p-1)*p**a < K:
        for r in range(p**a):
            idx=(2*p-1)*p**a+r
            if idx<=K and f[idx]!=0: blocks_ok=False
        a+=1
print(f"checks: {tot}, failures: {bad}; zero blocks f_((2p-1)p^a+r)=0 within range: {blocks_ok}")
import math
for N in (50,100,200,260):
    D=1
    for j in range(1,N+1): D=math.lcm(D,c[j].denominator)
    print(f"N={N}: log D_N = {math.log(D):.1f},  2N log N = {2*N*math.log(N):.1f}")
