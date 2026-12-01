# Siegel-type (signed) solutions: P = t^m (1-t)^m * Pi(t), Pi integer of degree <= r, with the three arithmetic
# conditions of the Lean theorem but WITHOUT positivity.  Shortest lattice vectors; value of the form I(P)=q(pi+e)+n.
from inst import *
def run(m,r):
    N=2*m+r
    al,be,sg,ta,rh=seqs(N+2)
    rows=[]
    for j in range(r+1):
        p=[0]*(N+1)
        for k in range(m+1): p[m+j+k]=comb(m,k)*(-1)**k
        e1=sum(p[k]*ta[k] for k in range(N+1)); e2=sum(p[k]*(al[k]-sg[k]) for k in range(N+1)); rr=sum(Q(p[k])*rh[k] for k in range(N+1))
        rows.append((p,e1,e2,rr))
    D=1
    for x in rows: D=lcm(D,x[3].denominator)
    s=r+1; K=10**(60+4*N)
    Mx=fmpz_mat([[1 if i==k else 0 for k in range(s)]+[K*rows[i][1],K*rows[i][2],K*int(rows[i][3]*D)] for i in range(s)]+[[0]*s+[0,0,K*D]]).lll()
    sols=[[int(Mx[i,k]) for k in range(s)] for i in range(s+1) if all(int(Mx[i,s+u])==0 for u in range(3)) and any(int(Mx[i,k]) for k in range(s))]
    sols.sort(key=lambda v:max(abs(x) for x in v))
    mp.mp.dps=120+6*N
    out=[]
    for v in sols[:3]:
        p=[sum(v[j]*rows[j][0][k] for j in range(s)) for k in range(N+1)]
        q=sum(p[k]*sg[k] for k in range(N+1)); mm=sum(Q(p[k])*rh[k] for k in range(N+1)); n=sum(p[k]*be[k] for k in range(N+1))+int(mm)
        I=q*(mp.e+mp.pi)+n
        out.append((max(abs(x) for x in v),q,I))
    return N,out
print("  m   r  degree   height of Pi    q = P(i)            I(P) = q(pi+e)+n     [bound 7*(r+1)*H/4^m]")
for m,r in [(4,10),(6,14),(8,18),(10,22),(12,26),(16,34),(20,42)]:
    N,out=run(m,r)
    for H,q,I in out[:2]:
        print(f"{m:3d} {r:3d}   {N:3d}      {H:8d}     {q:>16d}      {mp.nstr(I,6):>14s}        {7*(r+1)*H/4**m:.2e}")
