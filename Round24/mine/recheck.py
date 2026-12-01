# Independent re-implementation (no code shared with the subagent) of the two-family contact determinant.
# family k: moments m_k(i) = x_k*K_k(i) + R_k(i), rational K, R; rows (P,D) with sum P_i K1(i+j) = sum D_i K2(i+j), j<n;
# entry(r,j) = sum P_i m_1(i+j) + sum D_i m_2(i+j) = (x1+x2)*q + rational.  Output: primitive integer polynomial p_n, log10|p_n(x1+x2)|.
import sympy as sp, mpmath as mp, sys
from sympy import Rational as Q, factorial as f, binomial as C
mp.mp.dps=600
def fam(name,N):
    if name=='e':      # int_0^1 t^k e^t = e*al_k - be_k
        K=[sum((-1)**j*f(k)/f(k-j) for j in range(k+1)) for k in range(N)]; R=[-(-1)**k*f(k) for k in range(N)]; x=mp.e
    elif name=='einv': # int_0^1 t^k e^-t = -(1/e)*sum_j k!/(k-j)! + k!
        K=[-sum(f(k)/f(k-j) for j in range(k+1)) for k in range(N)]; R=[f(k) for k in range(N)]; x=1/mp.e
    elif name=='pi':   # int_0^1 t^k/sqrt(1-t^2): even k: pi*binom(k,k/2)/2^(k+1); odd k: rational
        K=[]; R=[]
        for k in range(N):
            if k%2==0: K.append(C(k,k//2)/Q(2)**(k+1)); R.append(Q(0))
            else:
                m=(k-1)//2; K.append(Q(0)); R.append(Q(4)**m*f(m)**2/f(2*m+1))
        x=mp.pi
    return K,R,x
def run(a,b,n):
    N=2*n; K1,R1,x1=fam(a,N); K2,R2,x2=fam(b,N)
    A=sp.Matrix(n,2*n,lambda j,i: K1[i+j] if i<n else -K2[i-n+j])
    ns=A.nullspace(); assert len(ns)==n
    X=sp.symbols('X'); M=sp.zeros(n,n)
    for r,v in enumerate(ns):
        for j in range(n):
            q=sum(v[i]*K1[i+j] for i in range(n)); rr=sum(v[i]*R1[i+j] for i in range(n))+sum(v[n+i]*R2[i+j] for i in range(n))
            M[r,j]=X*q+rr
    p=sp.Poly(sp.expand(M.det(method='berkowitz')),X)
    cs=p.all_coeffs(); den=sp.ilcm(*[sp.Rational(c).q for c in cs]); cs=[int(c*den) for c in cs]; g=sp.igcd(*cs); cs=[c//g for c in cs]
    th=x1+x2; val=mp.mpf(0)
    for c in cs: val=val*th+c
    return len(cs)-1, float(mp.log10(abs(cs[0]))), float(mp.log10(abs(val)))
for (a,b,label) in (('e','einv','e + 1/e'),('e','pi','pi + e')):
    for n in (4,6,8):
        d,lead,v=run(a,b,n)
        print("%-8s n=%2d degree=%2d log10|lead|=%8.2f log10|p_n(target)|=%9.2f"%(label,n,d,lead,v),flush=True)
