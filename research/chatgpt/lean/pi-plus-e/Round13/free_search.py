# Search inside the FREE family: integers q, u_0..u_d with P_{q,U} >= 0 on [0,1] (Bernstein-nonnegative) and small.
from free import *
from math import comb, factorial
import json
def bern_coeffs(p):
    N=len(p)-1
    return [sum(p[k]*comb(N-k,j-k) for k in range(j+1)) for j in range(N+1)]
def run(d):
    N=d+6
    cols=[bern_coeffs(Pof(1,[0]*(d+1)))]
    for i in range(d+1):
        U=[0]*(d+1); U[i]=1
        p=Pof(0,U); p=p+[0]*(N+1-len(p)); cols.append(bern_coeffs(p))
    F=factorial(N+1); W=[factorial(j)*factorial(N-j) for j in range(N+1)]      # weights * (N+1)!
    s=d+2
    basis=[[cols[i][j]*W[j] for j in range(N+1)] for i in range(s)]
    B=fmpz_mat(basis).lll()
    best=None; tau=F*2**12
    Bl=[[int(B[i,j]) for j in range(N+1)] for i in range(s)]
    while tau>=1:
        T=[tau]*(N+1); Mb=tau//4+1
        R=fmpz_mat([r+[0] for r in Bl]+[T+[Mb]]).lll()
        for i in range(R.nrows()):
            if abs(int(R[i,N+1]))==Mb:
                sg=1 if int(R[i,N+1])>0 else -1
                lam=[]; ok=True
                for j in range(N+1):
                    num=T[j]-sg*int(R[i,j])
                    if num%W[j]: ok=False;break
                    lam.append(num//W[j])
                if ok and all(x>=0 for x in lam) and any(lam):
                    val=Q(sum(l*w for l,w in zip(lam,W)),F)
                    if best is None or val<best[0]: best=(val,lam)
        tau=tau*3//4
    if best is None: return None
    val,lam=best
    # recover (q,U): solve from Bernstein coefficients -> monomial coefficients -> match
    p=[0]*(N+1)
    for j,l in enumerate(lam):
        for k in range(N-j+1): p[j+k]+=l*comb(N-j,k)*(-1)**k
    # brute recover via linear algebra over Q on cols (triangular in u from the top degree)
    import sympy as sp
    A=sp.Matrix([[cols[i][j] for i in range(s)] for j in range(N+1)]); b=sp.Matrix(lam)
    x=A.gauss_jordan_solve(b)[0]
    x=[int(v) for v in x]; q=x[0]; U=x[1:]
    assert Pof(q,U)+[0]*(N+1-len(Pof(q,U)))==p
    n=-(q+9*U[0]+5*(U[1] if d>=1 else 0))
    mp.mp.dps=60+4*N
    I=q*(mp.e+mp.pi)+n
    assert 0<I<=7*mp.mpf(val.numerator)/val.denominator
    return dict(d=d,N=N,q=q,U=U,n=n,bound=float(7*val),I=float(I),maxlam=max(lam))
if __name__=="__main__":
    out=[]
    print("  deg U   deg P    q                 certified bound 7*int P     actual q(pi+e)+n     max |u_i|")
    for d in [4,8,12,16,20,24,30,36,42]:
        r=run(d)
        if r is None: print(f"{d:5d}   none found"); continue
        out.append(r)
        print(f"{d:5d}   {r['N']:5d}    {r['q']:<16d}    {r['bound']:.3e}              {r['I']:.3e}          {max(abs(u) for u in r['U']):.2e}",flush=True)
    json.dump(out,open('free_instances.json','w'))
