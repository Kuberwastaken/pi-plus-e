# Test Theorem 3 (necessity side) against every certificate found in Rounds 12-13, and measure
# the framework's ceiling: the form value is a function of q alone.
import json, math, mpmath as mp
from fractions import Fraction as Q
from flint import fmpz_mat
mp.mp.dps=80
def seqs(n):
    al=[1];be=[-1]
    for k in range(n): al.append(1-(k+1)*al[k]); be.append(-(k+1)*be[k])
    sg=[1,0];ta=[0,1];rh=[Q(0),Q(0)]
    for k in range(n): sg.append(-sg[k]);ta.append(-ta[k]);rh.append(Q(4,k+1)-rh[k])
    return al,be,sg,ta,rh
al,be,sg,ta,rh=seqs(60)
lo,hi=mp.mpf(1)/4, mp.e/2
print("== (u,v) = (E(P),G(P)) for every stored certificate; cone is 0.25 < u/v < %.4f"%hi)
allq=[]
for x in json.load(open('../Round12/instances2.json')):
    p=x['p']; q=x['q']
    m=sum(p[k]*be[k] for k in range(len(p))); n=sum(Q(p[k])*rh[k] for k in range(len(p)))
    u=q*mp.e+m; v=q*mp.pi+int(n)
    print(f"bern N={x['N']:2d} q={q:14d} u={mp.nstr(u,6):>12} v={mp.nstr(v,6):>12} u/v={mp.nstr(u/v,5):>8} in cone={bool(lo<u/v<hi and v>0)}")
    allq.append(('bern',x['N'],q,float(u+v)))
for x in json.load(open('../Round13/free_instances.json')):
    U=x['U']; q=x['q']; U0=U[0]; U1=U[1] if len(U)>1 else 0
    u=q*mp.e-(q+U0+U1); v=q*mp.pi-4*(2*U0+U1)
    print(f"free N={x['N']:2d} q={q:14d} u={mp.nstr(u,6):>12} v={mp.nstr(v,6):>12} u/v={mp.nstr(u/v,5):>8} in cone={bool(lo<u/v<hi and v>0)}")
    allq.append(('free',x['N'],q,float(u+v)))

# arithmetic image of Gamma (all integer polys of degree <= N meeting the three conditions)
def image(N,endpoint0=False):
    D=1
    for k in range(N+1): D=D*rh[k].denominator//math.gcd(D,rh[k].denominator)
    s=N+1; K=10**(40+3*N)
    rows=[[1 if i==k else 0 for k in range(s)]+[K*ta[i],K*(al[i]-sg[i]),K*int(rh[i]*D)]+([K] if endpoint0 else []) for i in range(s)]
    rows.append([0]*s+[0,0,K*D]+([0] if endpoint0 else []))
    if endpoint0:   # P(0)=0 and P(1)=0
        for r in rows[:s]: r.append(0)
        rows[0][-1]=K   # P(0)=p_0
        rows[-1].append(0)
    M=fmpz_mat(rows).lll(); nc=M.ncols()
    basis=[[int(M[i,k]) for k in range(s)] for i in range(M.nrows()) if all(int(M[i,k])==0 for k in range(s,nc)) and any(int(M[i,k]) for k in range(s))]
    img=[]
    for p in basis:
        r=sum(Q(p[k])*rh[k] for k in range(s)); assert r.denominator==1
        img.append([sum(p[k]*sg[k] for k in range(s)), sum(p[k]*be[k] for k in range(s)), int(r)])
    H=fmpz_mat(img).hnf()
    return [[int(H[i,j]) for j in range(3)] for i in range(3)]
print("\n== image lattice phi(Gamma) in Z^3, HNF rows (q,m,n)")
for N in (6,8,10,14,20,30):
    print(N, image(N), " Gamma_0:", image(N,True))
