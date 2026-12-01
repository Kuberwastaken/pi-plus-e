# Instances with the sharper machine-checkable bound  7 * sum_k p_k/(k+1)  (= 7 * int_0^1 P).
from inst import *
def run_true(N):
    al,be,sg,ta,rh=seqs(N+2)
    mp.mp.dps=150+6*N
    rows=[]
    for j in range(N+1):
        p=bern(N,j)
        e1=sum(p[k]*ta[k] for k in range(N+1)); e2=sum(p[k]*(al[k]-sg[k]) for k in range(N+1)); r=sum(Q(p[k])*rh[k] for k in range(N+1))
        w=Q(math.factorial(j)*math.factorial(N-j),math.factorial(N+1))     # int_0^1 t^j(1-t)^(N-j) dt : exact weight for the bound
        rows.append((j,p,e1,e2,r,w))
    D=1
    for x in rows: D=lcm(D,x[4].denominator)
    s=N+1; K=10**(60+4*N)
    Mx=fmpz_mat([[1 if i==k else 0 for k in range(s)]+[K*rows[i][2],K*rows[i][3],K*int(rows[i][4]*D)] for i in range(s)]+[[0]*s+[0,0,K*D]]).lll()
    basis=[[int(Mx[i,k]) for k in range(s)] for i in range(s+1) if all(int(Mx[i,s+u])==0 for u in range(3)) and any(int(Mx[i,k]) for k in range(s))]
    F=math.factorial(N+1)
    W=[int(x[5]*F) for x in rows]
    best=None; tau=F*2**10
    while tau>=1:
        for shift in (0,):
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
                        val=Q(sum(l*w for l,w in zip(lam,W)),F)
                        if best is None or val<best[0]: best=(val,lam)
        tau=tau*3//4
    if best is None: return None
    val,lam=best
    p=[sum(lam[j]*bern(N,j)[k] for j in range(N+1)) for k in range(N+1)]
    assert sum(Q(p[k],k+1) for k in range(N+1))==val
    assert sum(p[k]*ta[k] for k in range(N+1))==0
    q=sum(p[k]*sg[k] for k in range(N+1)); assert q==sum(p[k]*al[k] for k in range(N+1))
    m=sum(Q(p[k])*rh[k] for k in range(N+1)); assert m.denominator==1
    n=sum(p[k]*be[k] for k in range(N+1))+int(m)
    I=q*(mp.e+mp.pi)+n; assert 0<I<=7*mp.mpf(val.numerator)/val.denominator
    return dict(N=N,lam=lam,p=p,m=int(m),q=q,n=n,bound=[7*val.numerator,val.denominator],I=float(I))
if __name__=="__main__":
    out=[]
    print("  N   max lam   certified bound 7*int P    actual q(pi+e)+n       q")
    for N in [10,12,14,16,18,20,24,28,32,36,40,48]:
        r=run_true(N)
        if r is None: print(N,"none"); continue
        out.append(r)
        print(f"{N:3d}  {max(r['lam']):9d}     {r['bound'][0]/r['bound'][1]:.4e}            {r['I']:.4e}      {r['q']}",flush=True)
    json.dump(out,open('instances2.json','w'))
