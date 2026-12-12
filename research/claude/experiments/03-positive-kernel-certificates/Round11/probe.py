# Do the smallest solutions of the direct problem have recognisable structure?  Exhaustive over small combinations
# of a reduced kernel basis, N = 6, 8, 10; print the best nonnegative solutions and factor P.
from direct import *
import itertools, sympy as s
t=s.symbols('t')
for N in [6,8,10]:
    mp.mp.dps=150
    rows=[]
    for j in range(N+1):
        p=bern(N,j); c=c4(p); re,im=ati(p)
        w=Bf(p)*mp.e+Af(p)+re*mp.pi+2*im*mp.log(2)+mp.mpf(c.numerator)/c.denominator
        rows.append((p,Bf(p),Af(p),re,im,c,w))
    D=1
    for r in rows: D=lcm(D,r[5].denominator)
    n=N+1; K=10**60
    M=fmpz_mat([[1 if i==k else 0 for k in range(n)]+[K*rows[i][4],K*(rows[i][1]-rows[i][3]),K*int(rows[i][5]*D)] for i in range(n)]+[[0]*n+[0,0,K*D]]).lll()
    basis=[[int(M[i,k]) for k in range(n)] for i in range(n+1) if all(int(M[i,n+u])==0 for u in range(3)) and any(int(M[i,k]) for k in range(n))]
    rng=range(-2,3) if len(basis)<=8 else range(-1,2)
    sols=[]
    for co in itertools.product(rng,repeat=len(basis)):
        lam=[sum(c*b[k] for c,b in zip(co,basis)) for k in range(n)]
        if any(lam) and all(x>=0 for x in lam):
            sols.append((sum(l*r[6] for l,r in zip(lam,rows)),lam))
    sols.sort(key=lambda x:x[0])
    print(f"N={N}: kernel rank {len(basis)}, nonnegative solutions found: {len(sols)}")
    for val,lam in sols[:2]:
        P=sum(l*t**j*(1-t)**(N-j) for j,l in enumerate(lam))
        q=sum(l*r[3] for l,r in zip(lam,rows))
        print(f"   I(P)={float(val):.4g}  q={q}  lam={lam}\n   P = {s.factor(s.expand(P))}")
