# Among reduced-basis solutions (signed), separate q = 0 (trivial: I(P) is then an integer, hence 0 when small)
# from q != 0 (the only ones that carry information about pi+e).
from inst import *
def run(m,r):
    N=2*m+r
    al,be,sg,ta,rh=seqs(N+2)
    rows=[]
    for j in range(r+1):
        p=[0]*(N+1)
        for k in range(m+1): p[m+j+k]=comb(m,k)*(-1)**k
        rows.append((p,sum(p[k]*ta[k] for k in range(N+1)),sum(p[k]*(al[k]-sg[k]) for k in range(N+1)),sum(Q(p[k])*rh[k] for k in range(N+1))))
    D=1
    for x in rows: D=lcm(D,x[3].denominator)
    s=r+1; K=10**(60+4*N)
    Mx=fmpz_mat([[1 if i==k else 0 for k in range(s)]+[K*rows[i][1],K*rows[i][2],K*int(rows[i][3]*D)] for i in range(s)]+[[0]*s+[0,0,K*D]]).lll()
    sols=[[int(Mx[i,k]) for k in range(s)] for i in range(s+1) if all(int(Mx[i,s+u])==0 for u in range(3)) and any(int(Mx[i,k]) for k in range(s))]
    mp.mp.dps=150+8*N
    res=[]
    for v in sols:
        p=[sum(v[j]*rows[j][0][k] for j in range(s)) for k in range(N+1)]
        q=sum(p[k]*sg[k] for k in range(N+1)); mm=sum(Q(p[k])*rh[k] for k in range(N+1)); n=sum(p[k]*be[k] for k in range(N+1))+int(mm)
        res.append((max(abs(x) for x in v),q,q*(mp.e+mp.pi)+n))
    return N,len(sols),res
print("  m   r  deg  rank   #(q=0)   smallest height with q=0   |   q!=0 solutions in the reduced basis: height, q, I(P), bound 7(r+1)H/4^m")
for m,r in [(4,10),(6,14),(8,18),(10,22),(12,26),(16,34),(20,42)]:
    N,rk,res=run(m,r)
    z=[x for x in res if x[1]==0]; nz=sorted([x for x in res if x[1]!=0],key=lambda x:x[0])
    zz=sum(1 for x in z if x[2]==0)
    line=f"{m:3d} {r:3d}  {N:3d}  {rk:3d}    {len(z):3d} ({zz} with I=0)   {min(x[0] for x in z):6d}       |"
    for H,q,I in nz[:2]:
        line+=f"   H=10^{math.log10(H):.1f}, q=10^{math.log10(abs(q)):.1f}, I={mp.nstr(I,4)}, bound=10^{math.log10(7*(r+1)*H)-m*math.log10(4):.1f}"
    print(line,flush=True)
