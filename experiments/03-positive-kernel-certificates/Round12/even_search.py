# Instances of the Lean hypothesis (PosKernel.irrational_pi_add_e_of_bernstein):
#   P(t) = sum_j lam_j t^(2j) (1-t^2)^(M-j),  lam_j natural numbers, c = monomial coefficients of P in t^2,
#   (match)  sum c_j alpha(2j) = sum c_j (-1)^j,   (int)  sum c_j rho_j in Z,
#   certified size  eps = 7 * sum lam_j / 4^min(j, M-j)   (the bound used in the Lean proof)
from fractions import Fraction as Q
from math import comb, lcm
import math, json, sys
import mpmath as mp
from flint import fmpz_mat
def alpha(K):
    a=[1]
    for k in range(K): a.append(1-(k+1)*a[k])
    return a
def beta(K):
    b=[-1]
    for k in range(K): b.append(-(k+1)*b[k])
    return b
def rho(K):
    r=[Q(0)]
    for j in range(K): r.append(Q(4,2*j+1)-r[j])
    return r
def basis_c(M,j):          # coefficients in u=t^2 of u^j (1-u)^(M-j)
    c=[0]*(M+1)
    for k in range(M-j+1): c[j+k]=comb(M-j,k)*(-1)**k
    return c
def run(M):
    al=alpha(2*M); be=beta(2*M); rh=rho(M)
    rows=[]
    for j in range(M+1):
        c=basis_c(M,j)
        g=sum(c[i]*al[2*i] for i in range(M+1))-sum(c[i]*(-1)**i for i in range(M+1))
        r=sum(Q(c[i])*rh[i] for i in range(M+1))
        rows.append((c,g,r))
    D=1
    for _,_,r in rows: D=lcm(D,r.denominator)
    n=M+1; K=10**(60+6*M)
    Mx=fmpz_mat([[1 if i==k else 0 for k in range(n)]+[K*rows[i][1],K*int(rows[i][2]*D)] for i in range(n)]+[[0]*n+[0,K*D]]).lll()
    basis=[[int(Mx[i,k]) for k in range(n)] for i in range(n+1) if int(Mx[i,n])==0 and int(Mx[i,n+1])==0 and any(int(Mx[i,k]) for k in range(n))]
    W=[4**(M-min(j,M-j)) for j in range(n)]          # weight 4^-min scaled by 4^M
    best=None
    tau=4**M*2**20
    while tau>=1:
        T=[tau]*n; Mb=tau//4+1
        R=fmpz_mat([[b[k]*W[k] for k in range(n)]+[0] for b in basis]+[T+[Mb]]).lll()
        for i in range(R.nrows()):
            if abs(int(R[i,n]))==Mb:
                sg=1 if int(R[i,n])>0 else -1
                lam=[]; ok=True
                for k in range(n):
                    num=T[k]-sg*int(R[i,k])
                    if num%W[k]: ok=False;break
                    lam.append(num//W[k])
                if ok and all(x>=0 for x in lam) and any(lam):
                    val=Q(sum(l*w for l,w in zip(lam,W)),4**M)
                    if best is None or val<best[0]: best=(val,lam)
        tau//=2
    if best is None: return None
    val,lam=best
    c=[sum(lam[j]*rows[j][0][i] for j in range(n)) for i in range(n)]
    q=sum(c[i]*(-1)**i for i in range(n)); assert q==sum(c[i]*al[2*i] for i in range(n))
    m=sum(Q(c[i])*rh[i] for i in range(n)); assert m.denominator==1
    nconst=sum(c[i]*be[2*i] for i in range(n))+int(m)
    mp.mp.dps=80+8*M
    I=q*(mp.e+mp.pi)+nconst
    assert 0<I<=7*mp.mpf(val.numerator)/val.denominator
    return dict(M=M,lam=lam,c=c,m=int(m),q=q,n=nconst,eps=float(7*val),I=float(I))
if __name__=="__main__":
    out=[]
    print("  M   degree   max lam    certified eps (Lean bound)    actual value q*(pi+e)+n     q")
    for M in [6,8,10,12,14,16,20,24,28]:
        r=run(M)
        if r is None: print(f"{M:3d}  none"); continue
        out.append(r)
        print(f"{M:3d}    {2*M:3d}    {max(r['lam']):8d}        {r['eps']:.3e}                 {r['I']:.3e}        {r['q']}",flush=True)
    json.dump(out,open('even_instances.json','w'))
