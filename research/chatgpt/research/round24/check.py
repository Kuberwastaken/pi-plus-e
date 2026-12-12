from fractions import Fraction
from math import log, prod

def vp(a,p):
    if not a:return float('inf')
    a=abs(a);v=0
    while a%p==0:a//=p;v+=1
    return v

def crt(rs,ms):
    M=prod(ms)
    return sum(r*(M//m)*pow(M//m,-1,m) for r,m in zip(rs,ms))%M

# Sharp local/complex interpolation construction, x=0, y3=1, y5=2.
ps=(3,5);ys=(1,2);ks=(1,1)
log_tau=sum((k+1/(p-1))*log(p) for p,k in zip(ps,ks))
fac=1;prev=0;mprev=1;vfac=[0]*len(ps);a0=0
for n in range(1,2001):
    fac*=n
    for j,p in enumerate(ps):vfac[j]+=vp(n,p)
    mod=[p**(k*n+v) for p,k,v in zip(ps,ks,vfac)]
    M=prod(mod);m=crt([fac*y for y in ys],mod)
    if 2*m>M:m-=M
    a=m-n*prev
    assert 2*abs(m)<=M
    assert 2*abs(a)<=M+n*mprev
    for p,y,k,v in zip(ps,ys,ks,vfac):
        assert vp(m-fac*y,p)>=k*n+v
        if n>=2:assert vp(a,p)>=k*(n-1)+v
    if n in (100,500,1000,2000):
        print('CRT n=%d, log(|a_n|)/n=%.8f, limiting log(tau)=%.8f, log10 bound on |r_n|=%.2f'%(n,log(abs(a))/n if a else float('-inf'),log_tau,(log(M)-log(2)-log(fac))/log(10)))
    prev=m;mprev=M

# Touchard polynomial exact finite checks: T_n(lambda) has v_p(lambda) for p|lambda.
# Stirling S(n,k) via recurrence.
S=[1]
for n in range(1,121):
    S=[0]+[(S[k] if k<len(S) else 0)*k+S[k-1] for k in range(1,len(S)+1)]
    for p in (2,3,5,7,11):
        for k in (1,2,5):
            lam=p**k
            t=sum(s*lam**j for j,s in enumerate(S))
            assert vp(t,p)==k
print('1800 exact Touchard valuation checks passed.')

# G-function counterexample: p=3, complex square root at z=1 is 4/5,
# 3-adic branch is -4/5. Verify partial sums modulo 3^N.
a=Fraction(-9,25);c=Fraction(1);s=c
for n in range(1,31):
    c*=a*(Fraction(1,2)-(n-1))/n
    s+=c
    assert vp(c.numerator,3)-vp(c.denominator,3)>=2*n
    d=s+Fraction(4,5)
    assert vp(d.numerator,3)-vp(d.denominator,3)>=2*(n+1)
print('30 exact algebraic-branch residue checks passed.')

# Kummer controls over unramified Q_p(i), p=3 mod 4.
# Modulo p^2, exp(p) = 1+p and exp(p*i) = 1+p*i.
# Their nontrivial products cannot be pth powers (in the residue-1 group).
for p in (3,7,11,19):
    mod=p*p
    def mul(x,y):return ((x[0]*y[0]-x[1]*y[1])%mod,(x[0]*y[1]+x[1]*y[0])%mod)
    def pow_g(x,k):
        y=(1,0)
        while k:
            if k%2:y=mul(y,x)
            x=mul(x,x);k//=2
        return y
    vals={mul(pow_g((1+p,0),j),pow_g((1,p),k)) for j in range(p) for k in range(p)}
    assert len(vals)==p*p
    assert all(pow_g((1+p*j,p*k),p)==(1,0) for j in range(p) for k in range(p))
    print('unramified Gaussian residue independence: p=%d, %d distinct classes'%(p,len(vals)))

import sympy as sp
X,T,U,V=sp.symbols('X T U V')
for p in (3,5):
    P=sp.resultant(X**p-U,(T-X)**p-V,X)
    assert sp.degree(P,T)==p*p
    assert sp.Poly(P,T).LC()==1
    if p==3:assert sp.expand(P-((T**3-U-V)**3-27*U*V*T**3))==0
    print('exact sum-of-roots resultant p=%d: degree %d, %d terms'%(p,sp.degree(P,T),len(sp.Poly(P,T,U,V).terms())))
