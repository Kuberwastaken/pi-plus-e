# Instances of the hypothesis of PosKernel.irrational_pi_add_e_of_bernstein, minimising the bound the Lean proof uses:
#   eps = sum_j lam_j / 4^min(j, N-j)        (then 0 < q(pi+e)+n <= 7*eps is machine-checkable)
from fractions import Fraction as Q
from math import comb, lcm
import math, json
import mpmath as mp
from flint import fmpz_mat
def seqs(K):
    al=[1]; be=[-1]
    for k in range(K): al.append(1-(k+1)*al[k]); be.append(-(k+1)*be[k])
    sg=[1,0]; ta=[0,1]; rh=[Q(0),Q(0)]
    for k in range(K): sg.append(-sg[k]); ta.append(-ta[k]); rh.append(Q(4,k+1)-rh[k])
    return al,be,sg,ta,rh
def bern(N,j):
    p=[0]*(N+1)
    for k in range(N-j+1): p[j+k]=comb(N-j,k)*(-1)**k
    return p
def run(N, lo=None, hi=None):
    al,be,sg,ta,rh=seqs(N+2)
    idx=list(range(N+1)) if lo is None else list(range(lo,hi+1))
    rows=[]
    for j in idx:
        p=bern(N,j)
        e1=sum(p[k]*ta[k] for k in range(N+1)); e2=sum(p[k]*(al[k]-sg[k]) for k in range(N+1)); r=sum(Q(p[k])*rh[k] for k in range(N+1))
        rows.append((j,p,e1,e2,r))
    D=1
    for x in rows: D=lcm(D,x[4].denominator)
    s=len(rows); K=10**(60+4*N)
    Mx=fmpz_mat([[1 if i==k else 0 for k in range(s)]+[K*rows[i][2],K*rows[i][3],K*int(rows[i][4]*D)] for i in range(s)]+[[0]*s+[0,0,K*D]]).lll()
    basis=[[int(Mx[i,k]) for k in range(s)] for i in range(s+1) if all(int(Mx[i,s+u])==0 for u in range(3)) and any(int(Mx[i,k]) for k in range(s))]
    W=[4**(N-min(x[0],N-x[0])) for x in rows]
    best=None; tau=4**N*2**24
    while tau>=4:
        T=[tau]*s; Mb=tau//4+1
        R=fmpz_mat([[b[k]*W[k] for k in range(s)]+[0] for b in basis]+[T+[Mb]]).lll()
        for i in range(R.nrows()):
            if abs(int(R[i,s]))==Mb:
                sgn=1 if int(R[i,s])>0 else -1
                lam=[]; ok=True
                for k in range(s):
                    num=T[k]-sgn*int(R[i,k])
                    if num%W[k]: ok=False;break
                    lam.append(num//W[k])
                if ok and all(x>=0 for x in lam) and any(lam):
                    val=Q(sum(l*w for l,w in zip(lam,W)),4**N)
                    if best is None or val<best[0]: best=(val,lam)
        tau//=2
    if best is None: return None
    val,lamJ=best
    lam=[0]*(N+1)
    for l,x in zip(lamJ,rows): lam[x[0]]=l
    p=[sum(lam[j]*bern(N,j)[k] for j in range(N+1)) for k in range(N+1)]
    assert sum(p[k]*ta[k] for k in range(N+1))==0
    q=sum(p[k]*sg[k] for k in range(N+1)); assert q==sum(p[k]*al[k] for k in range(N+1))
    m=sum(Q(p[k])*rh[k] for k in range(N+1)); assert m.denominator==1
    n=sum(p[k]*be[k] for k in range(N+1))+int(m)
    mp.mp.dps=100+6*N
    I=q*(mp.e+mp.pi)+n; assert 0<I<=7*mp.mpf(val.numerator)/val.denominator
    return dict(N=N,lam=lam,p=p,m=int(m),q=q,n=n,eps=[val.numerator,val.denominator],I=float(I))
if __name__=="__main__":
    out=[]
    print("  N   max lam    eps = sum lam_j/4^min     7*eps (certified)    actual q(pi+e)+n       q")
    for N in [10,12,14,16,18,20,22,24,26,28,30,32,36,40]:
        r=run(N,lo=N//4,hi=N-N//4)
        if r is None: print(f"{N:3d} none"); continue
        out.append(r); e=r['eps'][0]/r['eps'][1]
        print(f"{N:3d}  {max(r['lam']):8d}      {e:.4e}            {7*e:.4e}           {r['I']:.4e}       {r['q']}",flush=True)
    json.dump(out,open('instances.json','w'))
