# Find nonnegative integers lam_j (not all 0) with sum lam_j*gamma_j in Z, minimising I(P)=sum lam_j*w_j.
# Each hit is a POSITIVE integer linear form  q*(theta-1) + c  with a positivity certificate (P >= 0 on [0,1/4]).
from moments import *
import math
def run(N, s=None, verbose=False):
    mom=moments(N+2)
    mp.mp.dps=120+4*N
    th1=mp.e+mp.pi-1
    data=[]
    for j in range(N+1):
        at,c=Cfun(beta(N,j),mom)
        w=at*th1+mp.mpf(c.numerator)/c.denominator
        assert w>0
        data.append((j,at,c,w))
    data.sort(key=lambda r:r[3])
    if s is None: s=min(N+1,max(6,(N+1)*2//3))
    J=data[:s]
    D=1
    for _,_,c,_ in J: D=lcm(D,c.denominator)
    g=[int(c*D)%D for _,_,c,_ in J]
    # lattice {lam in Z^s : sum lam_j g_j = 0 mod D}
    K=D*D
    rows=[[1 if i==k else 0 for k in range(s)]+[K*g[i]] for i in range(s)]+[[0]*s+[K*D]]
    M=fmpz_mat(rows).lll()
    basis=[[int(M[i,k]) for k in range(s)] for i in range(s+1) if int(M[i,s])==0 and any(int(M[i,k]) for k in range(s))]
    assert len(basis)==s
    P=40+int(4.2*N)                                   # scaling bits for the weights
    W=[int(mp.nint(r[3]*mp.mpf(2)**P)) or 1 for r in J]
    wmax=max(r[3] for r in J)
    best=None
    tau=wmax*mp.mpf(2)**20
    while tau>wmax*mp.mpf(2)**-200:
        T=[int(mp.nint(tau*mp.mpf(2)**P))]*s
        Mb=int(mp.nint(tau*mp.mpf(2)**P))//4+1
        rows=[[b[k]*W[k] for k in range(s)]+[0] for b in basis]+[T+[Mb]]
        R=fmpz_mat(rows).lll()
        for i in range(s+1):
            if abs(int(R[i,s]))==Mb:
                sg=1 if int(R[i,s])>0 else -1
                v=[sg*int(R[i,k]) for k in range(s)]
                lam=[]
                ok=True
                for k in range(s):
                    num=T[k]-v[k]
                    if num%W[k]!=0: ok=False;break
                    lam.append(num//W[k])
                if ok and all(x>=0 for x in lam) and any(lam):
                    tot=sum(Q(l)*r[2] for l,r in zip(lam,J))
                    assert tot.denominator==1
                    val=sum(l*r[3] for l,r in zip(lam,J))
                    if best is None or val<best[0]: best=(val,lam,int(tot),sum(l*r[1] for l,r in zip(lam,J)))
        tau/=2
    return D,s,best,J
if __name__=="__main__":
    print(" N   window  log10(modulus)   max lam_j   log10 I(P)   log10|q|    [I(P) = q*(theta-1) + c > 0, certified by P >= 0]")
    for N in [6,8,10,12,14,16,20,24,28,32]:
        D,s,best,J=run(N)
        if best is None: print(f"{N:3d}  {s:3d}   {math.log10(D):8.1f}      none found"); continue
        val,lam,c,q=best
        chk=q*(mp.e+mp.pi-1)+c
        assert abs(chk-val)<abs(val)*mp.mpf(10)**-20
        print(f"{N:3d}   {s:3d}     {math.log10(D):8.1f}      {max(lam):8d}     {float(mp.log10(val)):8.2f}    {float(mp.log10(abs(q))):7.2f}",flush=True)
