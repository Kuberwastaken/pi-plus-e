"""Branch 1 test: type-I Hermite-Pade forms.  Polynomials P_j (deg<=n) with sum_j P_j f_j = O(z^{m(n+1)-1}),
evaluated at z=1, give an integer linear form L in the values f_j(1).  eta = -log|L| / log H (H = max |coeff|).
Collapse criterion: forms in (1,e,pi)      need eta > 1  (generic optimum 2)
                    forms in (1,e,pi,e*pi) need eta > 2  (generic optimum 3)."""
from fractions import Fraction as Fr
from math import factorial, gcd, lcm
from flint import fmpz_mat
from mpmath import mp, mpf, e, pi, log, fabs
def ser_exp(c,N): return [Fr(c**k,factorial(k)) for k in range(N)]
def ser_atan(N):
    s=[Fr(0)]*N
    for m in range(N):
        if 2*m+1<N: s[2*m+1]=Fr((-1)**m,2*m+1)
    return s
def mul(a,b,N):
    c=[Fr(0)]*N
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j>=N: break
                c[i+j]+=x*y
    return c
def run(tag,series_fn,values_fn,ns):
    for n in ns:
        m=len(series_fn(4)); N=m*(n+1)-1
        S=series_fn(N)
        rows=[]
        for t in range(N):                       # coefficient of z^t in sum_j P_j f_j
            row=[S[j][t-d] if t-d>=0 else Fr(0) for j in range(m) for d in range(n+1)]
            L=1
            for x in row: L=lcm(L,x.denominator)
            rows.append([int(x*L) for x in row])
        K,nul=fmpz_mat(rows).nullspace()
        assert nul==1,(tag,n,nul)
        v=[int(K[i,0]) for i in range(m*(n+1))]
        coef=[sum(v[j*(n+1):(j+1)*(n+1)]) for j in range(m)]   # P_j(1)
        g=0
        for c in coef: g=gcd(g,c)
        coef=[c//g for c in coef]
        H=max(abs(c) for c in coef); mp.dps=4*len(str(H))+80
        Lval=fabs(sum(c*x for c,x in zip(coef,values_fn())))
        print(f"{tag} n={n:2d} log H={float(log(H)):9.1f} log|L|={float(log(Lval)):10.1f} eta={-float(log(Lval))/float(log(H)):+.3f}",flush=True)
print("CONTROL (1,e,e^2): need/generic 2");   run("E3  ",lambda N:[[Fr(1)]+[Fr(0)]*(N-1),ser_exp(1,N),ser_exp(2,N)],lambda:[1,e,e**2],(4,8,12,16))
print("CONTROL (1,e,e^2,e^3): generic 3");    run("E4  ",lambda N:[[Fr(1)]+[Fr(0)]*(N-1),ser_exp(1,N),ser_exp(2,N),ser_exp(3,N)],lambda:[1,e,e**2,e**3],(4,8,12))
print("MIXED (1,e,pi/4): need eta>1");        run("mix3",lambda N:[[Fr(1)]+[Fr(0)]*(N-1),ser_exp(1,N),ser_atan(N)],lambda:[1,e,pi/4],(4,8,12,16,20))
print("MIXED (1,e,pi/4,e*pi/4): need eta>2"); run("mix4",lambda N:[[Fr(1)]+[Fr(0)]*(N-1),ser_exp(1,N),ser_atan(N),mul(ser_exp(1,N),ser_atan(N),N)],lambda:[1,e,pi/4,e*pi/4],(4,8,12,16))
