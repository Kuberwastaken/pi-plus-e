import sys
from fractions import Fraction as Fr
from math import factorial, comb, gcd, log
import mpmath as mp
import sympy as s

def padeNc(n): return [factorial(2*n-k)//(factorial(k)*factorial(n-k)) for k in range(n+1)]

print("== 1. is the positive exponent special to e AND pi?  (pi-only control)")
print(" n   eta[Pade at 1+i*pi: e and pi]   eta[Pade at i*pi: pi ONLY]")
for n in [10,20,40,80]:
    c=padeNc(n); mp.mp.dps=40+6*n
    out=[]
    for z,ez in [(mp.mpc(1,mp.pi),-mp.e),(mp.mpc(0,mp.pi),mp.mpf(-1))]:
        N=sum(c[k]*z**k for k in range(n+1)); D=sum(c[k]*(-z)**k for k in range(n+1))
        val=abs(D*ez-N)
        # height in monomial basis pi^l (and e*pi^l): coefficient of (i pi)^l
        if z.real!=0:
            H=max(abs(sum(c[k]*comb(k,l) for k in range(l,n+1))) for l in range(n+1))
        else: H=max(c)
        out.append(float(-mp.log(val)/mp.log(H)))
    print(f"{n:3d}        {out[0]:+.3f}                         {out[1]:+.3f}")

print("\n== 2. trivial baseline: product of separate convergents (q1 e-p1)(q2 pi-p2), a form in 1,e,pi,e*pi")
def convs(x,K):
    mp.mp.dps=400; a=[];y=x
    h0,h1,k0,k1=0,1,1,0; res=[]
    for _ in range(K):
        ai=int(mp.floor(y)); h0,h1=h1,ai*h1+h0; k0,k1=k1,ai*k1+k0; res.append((h1,k1)); y=1/(y-ai)
    return res
mp.mp.dps=400
ce=convs(mp.e,120); cp=convs(mp.pi,120)
for dig in [10,30,50]:
    p1,q1=next(t for t in ce if t[1]>10**dig); p2,q2=next(t for t in cp if t[1]>10**dig)
    val=abs((q1*mp.e-p1)*(q2*mp.pi-p2)); H=max(q1*q2,p1*q2,p2*q1,p1*p2)
    print(f" ~{dig}-digit denominators: eta = {float(-mp.log(val)/mp.log(H)):+.3f}   (needed for 1,e,pi,e*pi: > 2)")

print("\n== 3. ChatGPT's algebra")
z,X,Y,T=s.symbols('z X Y T')
for n in range(0,5):
    c=padeNc(n); c1=padeNc(n+1)
    N=sum(c[k]*z**k for k in range(n+1)); D=N.subs(z,-z)
    N1=sum(c1[k]*z**k for k in range(n+2)); D1=N1.subs(z,-z)
    print(" n=%d  D_n N_{n+1} - D_{n+1} N_n = %s"%(n, s.factor(s.expand(D*N1-D1*N))))
# unit ideal check: Re/Im of P_1, P_2
gens=[]
for n in [1,2]:
    c=padeNc(n)
    P=s.expand(-X*sum(c[k]*(-(1+s.I*Y))**k for k in range(n+1))-sum(c[k]*(1+s.I*Y)**k for k in range(n+1)))
    gens += [s.re(P.subs({X:s.Symbol('X',real=True),Y:s.Symbol('Y',real=True)})), s.im(P.subs({X:s.Symbol('X',real=True),Y:s.Symbol('Y',real=True)}))]
Xr,Yr=s.Symbol('X',real=True),s.Symbol('Y',real=True)
G=s.groebner([s.expand(g) for g in gens],Xr,Yr,order='grevlex')
print(" Groebner basis of (Re P_1, Im P_1, Re P_2, Im P_2):", G.exprs)

print("\n== 4. Neon's basis: Hermite type-I forms for (1,e^z,...,e^{Dz}) at z=1+i*pi")
print("  D   n   log10 H   eta     needed (D+n)   eta/needed")
def hermite(D,n):
    # A_j(z)=sum_m z^m/m! * q_{j,n-m};  q_j(s)=prod_{k!=j} (j-k+s)^-(n+1)
    A=[]
    for j in range(D+1):
        ser=[Fr(1)]+[Fr(0)]*n
        pref=Fr(1)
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
for D in [1,2,3,4,6,8]:
    for n in [8,16,32,48]:
        A=hermite(D,n)
        L=1
        for row in A:
            for x in row: L=L*x.denominator//gcd(L,x.denominator)
        C=[[int(x*L) for x in row] for row in A]
        # monomial basis e^j pi^l : coefficient (-1)^j * i^l * sum_m C[j][m] comb(m,l)
        co=[[(-1)**j*sum(C[j][m]*comb(m,l) for m in range(l,n+1)) for l in range(n+1)] for j in range(D+1)]
        g=0
        for r in co:
            for x in r: g=gcd(g,abs(x))
        H=max(abs(x) for r in co for x in r)//g
        mp.mp.dps=int((D+3)*len(str(H)))+80
        zz=mp.mpc(1,mp.pi)
        val=abs(sum(C[j][m]*zz**m*(-mp.e)**j for j in range(D+1) for m in range(n+1)))/g
        eta=float(-mp.log(val)/mp.log(H))
        print(f" {D:2d}  {n:2d}   {len(str(H)):5d}   {eta:+7.3f}      {D+n:3d}         {eta/(D+n):+.3f}",flush=True)
