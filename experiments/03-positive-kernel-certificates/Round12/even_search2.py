# Better search for instances of the Lean hypothesis: true weights, central window.
from even_search import *
def run2(M, frac=0.7):
    al=alpha(2*M); be=beta(2*M); rh=rho(M)
    mp.mp.dps=200+10*M
    e,pi=mp.e,mp.pi
    rows=[]
    for j in range(M+1):
        c=basis_c(M,j)
        B=sum(c[i]*al[2*i] for i in range(M+1)); A=sum(c[i]*be[2*i] for i in range(M+1))
        bt=sum(c[i]*(-1)**i for i in range(M+1)); r=sum(Q(c[i])*rh[i] for i in range(M+1))
        w=B*e+A+bt*pi+mp.mpf(r.numerator)/r.denominator
        assert w>0
        rows.append((j,c,B-bt,r,w))
    rows.sort(key=lambda x:x[4]); s=max(8,int((M+1)*frac)); J=rows[:s]
    D=1
    for x in J: D=lcm(D,x[3].denominator)
    K=10**(80+8*M)
    Mx=fmpz_mat([[1 if i==k else 0 for k in range(s)]+[K*J[i][2],K*int(J[i][3]*D)] for i in range(s)]+[[0]*s+[0,K*D]]).lll()
    basis=[[int(Mx[i,k]) for k in range(s)] for i in range(s+1) if int(Mx[i,s])==0 and int(Mx[i,s+1])==0 and any(int(Mx[i,k]) for k in range(s))]
    Pb=80+int(4*M)
    W=[int(mp.nint(x[4]*mp.mpf(2)**Pb)) or 1 for x in J]
    wmax=max(x[4] for x in J); best=None; tau=wmax*mp.mpf(2)**40
    while tau>wmax*mp.mpf(2)**-300:
        T=[int(mp.nint(tau*mp.mpf(2)**Pb))]*s; Mb=T[0]//4+1
        R=fmpz_mat([[b[k]*W[k] for k in range(s)]+[0] for b in basis]+[T+[Mb]]).lll()
        for i in range(R.nrows()):
            if abs(int(R[i,s]))==Mb:
                sg=1 if int(R[i,s])>0 else -1
                lam=[]; ok=True
                for k in range(s):
                    num=T[k]-sg*int(R[i,k])
                    if num%W[k]: ok=False;break
                    lam.append(num//W[k])
                if ok and all(x>=0 for x in lam) and any(lam):
                    val=sum(l*x[4] for l,x in zip(lam,J))
                    if best is None or val<best[0]: best=(val,lam)
        tau/=2
    if best is None: return None
    val,lamJ=best
    lam=[0]*(M+1)
    for l,x in zip(lamJ,J): lam[x[0]]=l
    c=[sum(lam[j]*basis_c(M,j)[i] for j in range(M+1)) for i in range(M+1)]
    q=sum(c[i]*(-1)**i for i in range(M+1)); assert q==sum(c[i]*al[2*i] for i in range(M+1))
    m=sum(Q(c[i])*rh[i] for i in range(M+1)); assert m.denominator==1
    n=sum(c[i]*be[2*i] for i in range(M+1))+int(m)
    I=q*(e+pi)+n; assert abs(I-val)<abs(val)*mp.mpf(10)**-20 and I>0
    crude=7*sum(Q(lam[j],4**min(j,M-j)) for j in range(M+1))
    return dict(M=M,lam=lam,c=c,m=int(m),q=q,n=n,eps=float(crude),I=float(I))
if __name__=="__main__":
    out=[]
    print("  M  degree   nonzero lam   max lam     actual q*(pi+e)+n    Lean-certified bound eps      |q|")
    for M in [12,16,24,32,40,48,56]:
        r=run2(M)
        if r is None: print(f"{M:3d} none"); continue
        out.append(r)
        print(f"{M:3d}   {2*M:3d}      {sum(1 for x in r['lam'] if x):3d}      {max(r['lam']):.2e}      {r['I']:.3e}            {r['eps']:.3e}          {abs(r['q']):.2e}",flush=True)
    json.dump(out,open('even_instances.json','w'))
