# Design (a): the doubly orthogonal polynomial g of degree <= 2n.
#   Lam1((1+t^2) t^r g) = 0            r = 0..n-2   (kills the e-coefficient of every row r>=1)
#   int_0^1 (1+t^2) t^r g w dt = 0     r = 0..n-2   (rows r>=1 of the determinant vanish on g)
#   Im g(i) = 0,  Lam1(g) = Re g(i)    (same coefficient for e and pi in row 0)
# Then  int_0^1 g (e^t + 4/(1+t^2)) dt = A*theta + B  with rational A, B.  Is |A theta + B| small after clearing denominators?
import sympy as sp, mpmath as mp, sys
from sympy import Rational as Q, Poly, symbols, factorial, I, re, im, ilcm, igcd
t=symbols('t')
def Lam(P,x):   # sum_k (-1)^k P^(k)(x)
    s=0; k=0; D=Poly(P,t)
    while not D.is_zero:
        s+=(-1)**k*D.eval(x); D=D.diff(t); k+=1
    return s
def pikernel(P):  # returns (coef of pi, coef of log 2, rational) of int_0^1 4P/(1+t^2)
    P=Poly(P,t); S,R=sp.div(P,Poly(1+t**2,t))
    al=R.coeff_monomial(t); be=R.coeff_monomial(1)
    rat=sp.integrate(4*S.as_expr(),(t,0,1))
    return be, 2*al, rat
mp.mp.dps=400
theta=mp.pi+mp.e
print(" n  deg  log10|A|  log10|A*theta+B|  kappa=-log|form|/log|A|   pure-e control: log10|Lam0-part integer form|")
for n in range(2,int(sys.argv[1])+1):
    N=2*n+1
    c=symbols('c0:%d'%N); g=sum(c[k]*t**k for k in range(N))
    eqs=[]
    for r in range(n-1):
        h=sp.expand((1+t**2)*t**r*g)
        eqs.append(Lam(h,1))
        eqs.append(-Lam(h,0)+sp.integrate(4*t**r*g,(t,0,1)))
    be,l2,rat=pikernel(sp.expand(g))
    eqs.append(l2); eqs.append(Lam(sp.expand(g),1)-be)
    M=sp.Matrix([[sp.expand(e).coeff(ci) for ci in c] for e in eqs])
    ns=M.nullspace()
    assert len(ns)==1,len(ns)
    v=ns[0]; den=ilcm(*[x.q for x in v]); v=[x*den for x in v]; gg=igcd(*v); v=[x//gg for x in v]
    G=sum(v[k]*t**k for k in range(N))
    A=Lam(G,1); be,l2,rat=pikernel(G); assert l2==0 and be==A
    B=-Lam(G,0)+rat
    d=ilcm(sp.Rational(A).q,sp.Rational(B).q); A2=A*d; B2=B*d; g2=igcd(A2,B2); A2//=g2; B2//=g2
    val=abs(mp.mpf(int(A2))*theta+mp.mpf(int(B2)))
    la=mp.log10(abs(int(A2))) if A2!=0 else mp.mpf(0)
    print("%2d  %3d  %8.2f  %10.2f   %8.3f      B-denominator digits before clearing: %d"%(n,N-1,la,mp.log10(val),-mp.log(val)/mp.log(abs(int(A2))) if abs(A2)>1 else 0,len(str(sp.Rational(B).q))),flush=True)
