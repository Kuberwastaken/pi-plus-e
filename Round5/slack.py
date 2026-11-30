"""(B) Neon's quadratic-slack criterion, measured.  Functions e^{kz} * arctan(z)^j, 0<=k<=K, 0<=j<=J, at z=1:
     integer form in e^k (pi/4)^j.  Under pi+e=r it collapses to a polynomial in e of degree K+J, so a proof
     needs eta > K+J; the generic optimum is (K+1)(J+1)-1.
(C) The one construction where e and pi are genuinely coupled: Pade (N_n, D_n) of e^z, evaluated at z = 1+i*pi,
     where e^z = -e.  D_n(z)(-e) - N_n(z) is a Gaussian-integer polynomial in (e, pi), degree 1 in e, n in pi."""
from fractions import Fraction as Fr
from math import factorial, gcd, lcm, comb
from flint import fmpz_mat
from mpmath import mp, mpf, mpc, e, pi, log, fabs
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
def run(K,J,n):
    m=(K+1)*(J+1); N=m*(n+1)-1
    at=[[Fr(1)]+[Fr(0)]*(N-1)]
    for j in range(J): at.append(mul(at[-1],ser_atan(N),N))
    S=[mul(ser_exp(k,N),at[j],N) for k in range(K+1) for j in range(J+1)]
    rows=[]
    for t in range(N):
        row=[S[f][t-d] if t-d>=0 else Fr(0) for f in range(m) for d in range(n+1)]
        L=1
        for x in row: L=lcm(L,x.denominator)
        rows.append([int(x*L) for x in row])
    Kr,nul=fmpz_mat(rows).nullspace()
    if nul!=1: return None
    v=[int(Kr[i,0]) for i in range(m*(n+1))]
    coef=[sum(v[f*(n+1):(f+1)*(n+1)]) for f in range(m)]; g=0
    for c in coef: g=gcd(g,c)
    coef=[c//g for c in coef]; H=max(abs(c) for c in coef); mp.dps=4*len(str(H))+80
    vals=[e**k*(pi/4)**j for k in range(K+1) for j in range(J+1)]
    L=fabs(sum(c*x for c,x in zip(coef,vals)))
    return -float(log(L))/float(log(H))
print("(B) quadratic slack: eta measured vs needed")
for (K,J) in ((1,1),(2,1),(3,1),(4,1),(2,2),(3,2),(3,3)):
    out=[]
    for n in (2,4,6):
        r=run(K,J,n); out.append("n=%d:%+.2f"%(n,r) if r is not None else "n=%d:deg"%n)
    print(f"   K={K} J={J}: need > {K+J}, generic {(K+1)*(J+1)-1};  measured  "+"  ".join(out),flush=True)
print("   control J=0 (pure powers of e):")
for K in (2,3,4):
    print(f"   K={K}: generic {K};  measured  "+"  ".join("n=%d:%+.2f"%(n,run(K,0,n)) for n in (4,8)),flush=True)
print("(C) coupled E-world form  D_n(1+i*pi)*(-e) - N_n(1+i*pi)")
for n in (5,10,20,40,80):
    c=[factorial(2*n-k)//(factorial(k)*factorial(n-k)) for k in range(n+1)]   # N_n(z)=sum c_k z^k, D_n(z)=sum c_k (-z)^k
    # coefficient of pi^j in N and D (expand (1+i*pi)^k): Gaussian integers; height = max modulus
    Hn=0
    for j in range(n+1):
        a=sum(c[k]*comb(k,j) for k in range(j,n+1)); b=sum(c[k]*comb(k,j)*(-1)**k for k in range(j,n+1))
        Hn=max(Hn,abs(a),abs(b))
    mp.dps=3*len(str(Hn))+60
    z=mpc(1,pi); Nz=sum(c[k]*z**k for k in range(n+1)); Dz=sum(c[k]*(-z)**k for k in range(n+1))
    val=fabs(Dz*(-e)-Nz)
    print(f"   n={n:3d}: pi-degree {n}, log H={float(log(Hn)):8.1f}, log|value|={float(log(val)):9.1f}, value^(1/n)={float(val**(mpf(1)/n)):.4f}, eta={-float(log(val))/float(log(Hn)):+.3f}",flush=True)
