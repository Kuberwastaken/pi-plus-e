"""Round 5 diagnostics.
(A) Neon Branch B: interior point z0=1/2, functions built from e^{2z} (-> e) and 6*arcsin z (-> pi), with UNEQUAL
    degrees for the polynomial multipliers.  Bases:
      mix3 : (1, E, S)            form in (1,e,pi)          need eta > 1
      mix4 : (1, E, S, E*S)       form in (1,e,pi,e*pi)     need eta > 2
      col4 : (1, E, T, E*T), T=E+S form in (1,e,theta,e*theta) need eta > 1 and AD-BC != 0   (ChatGPT's basis)
    eta = -log|L| / log H for the primitive integer form."""
from fractions import Fraction as Fr
from math import factorial, gcd, lcm, comb
from flint import fmpz_mat
from mpmath import mp, mpf, e, pi, log, fabs
import itertools, sys
Z0=Fr(1,2)
def E_ser(N): return [Fr(2**k,factorial(k)) for k in range(N)]
def S_ser(N):
    s=[Fr(0)]*N
    for k in range(N):
        if 2*k+1<N: s[2*k+1]=6*Fr(comb(2*k,k),4**k*(2*k+1))
    return s
def mul(a,b,N):
    c=[Fr(0)]*N
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j>=N: break
                c[i+j]+=x*y
    return c
def one(N): return [Fr(1)]+[Fr(0)]*(N-1)
def form(series_fn, degs):
    m=len(degs); U=sum(d+1 for d in degs); N=U-1
    S=series_fn(N); rows=[]
    for t in range(N):
        row=[S[j][t-d] if t-d>=0 else Fr(0) for j in range(m) for d in range(degs[j]+1)]
        L=1
        for x in row: L=lcm(L,x.denominator)
        rows.append([int(x*L) for x in row])
    K,nul=fmpz_mat(rows).nullspace()
    if nul!=1: return None
    v=[int(K[i,0]) for i in range(U)]; coef=[]; pos=0
    for j in range(m):
        coef.append(sum(Fr(v[pos+d])*Z0**d for d in range(degs[j]+1))); pos+=degs[j]+1
    L=1
    for c in coef: L=lcm(L,c.denominator)
    ci=[int(c*L) for c in coef]; g=0
    for c in ci: g=gcd(g,c)
    return [c//g for c in ci]
def eta(coef, vals):
    H=max(abs(c) for c in coef)
    if H<=1: return None
    mp.dps=4*len(str(H))+80
    L=fabs(sum(c*x for c,x in zip(coef,vals())))
    return -float(log(L))/float(log(H)), float(log(H))
bases={
 "mix3":(lambda N:[one(N),E_ser(N),S_ser(N)],                         lambda:[1,e,pi],            1),
 "mix4":(lambda N:[one(N),E_ser(N),S_ser(N),mul(E_ser(N),S_ser(N),N)], lambda:[1,e,pi,e*pi],       2),
 "col4":(lambda N:[one(N),E_ser(N),[x+y for x,y in zip(E_ser(N),S_ser(N))],mul(E_ser(N),[x+y for x,y in zip(E_ser(N),S_ser(N))],N)], lambda:[1,e,e+pi,e*(e+pi)], 1),
}
for name,(sf,vf,need) in bases.items():
    best=None; rows=[]
    nf=len(sf(4))
    for Nbig in (6,10,14,18,24):
        for msmall in (0,1,2,3,Nbig//3,Nbig//2,Nbig):
            # e-multipliers (index 1, and index 3 if present) get degree msmall; the others get Nbig
            degs=[Nbig,msmall,Nbig]+([msmall] if nf==4 else [])
            c=form(sf,degs)
            if c is None: continue
            r=eta(c,vf)
            if r is None: continue
            ok = True if name!="col4" else (c[0]*c[3]-c[1]*c[2]!=0)
            rows.append((r[0],Nbig,msmall,r[1],ok))
    rows.sort(reverse=True)
    print(f"{name}: need eta > {need}.  best five (eta, N, m_e, logH, det-ok):")
    for r in rows[:5]: print("    eta=%+.3f  N=%2d m_e=%2d logH=%8.1f %s"%r)
    eq=[r for r in rows if r[1]==r[2]]
    print("    equal degrees:", ", ".join("N=%d:%+.3f"%(r[1],r[0]) for r in sorted(eq,key=lambda r:r[1])))
