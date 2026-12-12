"""Two-kernel free family: exact rational Bernstein verification.
Floating point is used ONLY to choose integer coefficients. All sign and size
certificates are established with exact integers/rationals afterwards.
"""
import math, sys
from fractions import Fraction as F
import mpmath as mp
import sympy as sp
mp.mp.dps=200

def from_power(a,n):
    return [sum(a[k]*math.comb(n-k,j-k) for k in range(min(j,len(a)-1)+1)) for j in range(n+1)]

def elev(a,n):
    m=len(a)-1
    if n==m:return a[:]
    return [sum(a[k]*math.comb(n-m,j-k) for k in range(max(0,j-(n-m)),min(j,m)+1)) for j in range(n+1)]

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def add(a,b):
    n=max(len(a),len(b))-1; a=elev(a,n);b=elev(b,n)
    return [x+y for x,y in zip(a,b)]

def derivative(a):
    n=len(a)-1
    return [(j+1)*a[j+1]-(n-j)*a[j] for j in range(n)]

def verify(h,q,m,exp_order=25):
    n=len(h)-1
    # Exact endpoint jets; h integer unnormalized Bernstein coefficients.
    assert all(isinstance(x,int) for x in h)
    hp=derivative(h)
    assert h[0]==m and h[-1]==0 and hp[0]==-q-m and hp[-1]==-q
    A=add(add(h,hp),[q]); assert A[0]==A[-1]==0
    B=[0,q//2,0,0] # (q/2)t(1-t)^2, degree 3
    # V=(1+t^2)A+4 e^(-t) B, W=e^t V/(1+t^2)
    A1=mul(A,[1,2,2])
    l=exp_order if exp_order%2 else exp_order-1
    low=from_power([F((-1)**k,math.factorial(k)) for k in range(l+1)],l)
    up=from_power([F((-1)**k,math.factorial(k)) for k in range(l+2)],l+1)
    vl=add(A1,mul([4*x for x in B],low))
    vu=add(A1,mul([4*x for x in B],up))
    # V lower has zero endpoints, every interior Bernstein coefficient positive.
    assert vl[0]==vl[-1]==0 and vu[0]==vu[-1]==0
    # The two sign bounds follow from the alternating Taylor theorem on [0,1].
    deg=len(vl)-1
    mincoef=min(F(x,math.comb(deg,j)) for j,x in enumerate(vl) if 0<j<deg)
    # Since e^t/(1+t^2)<3, this rational upper bound certifies W <= upper.
    deg=len(vu)-1
    upper=3*max(F(x,math.comb(deg,j)) for j,x in enumerate(vu))
    return mincoef,upper

def candidate(q,m,shape,fitdeg,Ns):
    assert q%4==0
    delta=q*(mp.e+mp.pi-4)-m
    if delta<=0: raise ValueError('positive form not assumed')
    s0=1 if (q-m)%2 else 2; s1=2*mp.e
    d=mp.mpf(1)/((shape+2)*(shape+3))
    eta=(delta-d*(s0+s1))/(mp.mpf(1)/6-2*d)
    assert eta>0
    t=sp.symbols('t'); a=sp.symbols('a:6'); pp=sum(a[k]*t**k for k in range(6))
    eq=[]
    for x,vals in [(0,[m,-q-m,s0-q+m]),(1,[0,-q,q-2])]:
        for k,v in enumerate(vals):eq.append(sp.diff(pp,t,k).subs(t,x)-v)
    sol=sp.solve(eq,a); base=[int(sol[x]) for x in a]; assert all(sol[x]==int(sol[x]) for x in a)
    def integW(t):
        return eta*(t*t/2-t**3/3)+(s0-eta)*(d-(1-t)**(shape+2)/(shape+2)+(1-t)**(shape+3)/(shape+3))+(s1-eta)*(t**(shape+2)/(shape+2)-t**(shape+3)/(shape+3))
    def r(t):
        if t==0: t=mp.mpf("1e-30")
        if t==1: t=1-mp.mpf("1e-30")
        H=mp.exp(-t)*(m+q+integW(t)-q*t*t+4*q*t-4*q*mp.atan(t))-q
        return (H-mp.polyval(list(reversed(base)),t))/(t*(1-t))**3
    # Approximation only, not a proof. Convert to rational for deterministic rounding.
    coeff=mp.chebyfit(r,[0,1],fitdeg)
    scale=10**150
    a=[int(mp.nint(c*scale)) for c in reversed(coeff)]
    print(f'q={q} m={m} delta≈{float(delta):.8g} shape={shape} fit={fitdeg}',flush=True)
    for N in Ns:
        num=from_power(a,N)
        R=[(2*x+scale)//(2*scale) for x in num]
        M=N+6
        h=from_power(base,M)
        for j,x in enumerate(R): h[j+3]+=x
        lo,hi=verify(h,q,m)
        print(f'  degree={M} min lower Bernstein={float(lo):.7g} upper bound={float(hi):.7g} certified={lo>0}',flush=True)
        if lo>0:
            return h,lo,hi
    return None

if __name__=='__main__':
    import json
    configs=[(4,7,12,40,[40,60,80,120,200]),(28,52,24,60,[60,80,120,160,240,320]),(64,119,36,80,[80,120,160,240,320,480]),(264,491,70,100,[100,150,200,300,450,600])]
    out=[]
    for q,m,shape,fit,Ns in configs:
        res=candidate(q,m,shape,fit,Ns)
        if res:
            h,l,u=res
            out.append({'q':q,'m':m,'H_bernstein':h,'lower_min':str(l),'upper':str(u)})
    with open('/mnt/data/round15/two-kernel-certificates.json','w') as f:json.dump(out,f)
