# Independent exact check of ChatGPT's four two-kernel certificates (own code; their script is not run).
import json, sys, math
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps=60
data=json.load(open(sys.argv[1]))
def bern_to_power(h):
    n=len(h)-1; p=[0]*(n+1)
    for j,c in enumerate(h):
        if c==0: continue
        for i in range(n-j+1):          # t^j (1-t)^(n-j)
            p[j+i]+=c*math.comb(n-j,i)*(-1)**i
    return p
def pmul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): c[i+j]+=x*y
    return c
def padd(a,b):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def der(a): return [k*a[k] for k in range(1,len(a))]
def to_bern(p,D):
    return [sum(p[k]*math.comb(D-k,j-k) for k in range(min(j,len(p)-1)+1)) for j in range(D+1)]
def ev(p,t): return sum(mp.mpf(c.numerator)/c.denominator*t**k if isinstance(c,Fr) else c*t**k for k,c in enumerate(p))
print("  q    m  degH  H(0)=m H(1)=0   delta=q(th-4)-m     ∫W (quad)      min V_low Bernstein>0   max W (numeric)  their bound")
for c in data:
    q,m,h=c['q'],c['m'],c['H_bernstein']
    H=bern_to_power(h); n=len(h)-1
    assert all(isinstance(x,int) for x in H)
    A=padd(padd([q],H),der(H))
    delta=q*(mp.pi+mp.e-4)-m
    # V = (1+t^2) A + 2q t(1-t)^2 e^{-t};  W = e^t V/(1+t^2).  Lower bound e^{-t} >= odd Taylor truncation on [0,1].
    L=[Fr((-1)**k,math.factorial(k)) for k in range(26)]          # order 25 (odd): lower bound
    B2=pmul([0,2*q,-4*q,2*q],L)                                    # 2q t(1-t)^2 * L
    Vlow=padd(pmul([1,0,1],A),B2)
    ok=False
    for D in (len(Vlow)-1, len(Vlow)+20, len(Vlow)+80):
        b=to_bern(Vlow,D)
        mn=min(Fr(b[j],math.comb(D,j)) for j in range(1,D))
        if mn>0 and b[0]>=0 and b[-1]>=0: ok=True; break
    W=lambda t: mp.e**t*ev(A,t)+2*q*t*(1-t)**2/(1+t**2)
    I=mp.quad(W,mp.linspace(0,1,41))
    mx=max(W(mp.mpf(k)/4000) for k in range(4001))
    print(f"{q:4d} {m:4d} {n:4d}   {H[0]==m!s:5} {sum(H)==0!s:5}   {mp.nstr(delta,10):>14} {mp.nstr(I,10):>14}     {str(ok):5} (deg {D}, min {float(mn):.3g})   {mp.nstr(mx,6):>10}   {float(Fr(c['upper'])):.4g}")
