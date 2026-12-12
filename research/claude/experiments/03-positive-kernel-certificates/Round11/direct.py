# Same idea with the NATURAL positive measure for each constant (no factorial moduli at all):
#   dmu = (e^t + 4/(1+t^2)) dt on [0,1].   For P in Z[t]:
#   int_0^1 P e^t dt      = B(P)*e + A(P),      B(P)=sum_j (-1)^j P^(j)(1),  A(P) = -sum_j (-1)^j P^(j)(0)   (integers)
#   int_0^1 4P/(1+t^2) dt = Re P(i)*pi + 2 Im P(i)*ln2 + c4(P),   c4(P) = 4*int_0^1 (P - remainder)/(1+t^2)  (rational, lcm-type denominators)
# If   (a) Im P(i) = 0,   (b) B(P) = Re P(i) =: q,   (c) c4(P) in Z,   then
#   I(P) = int_0^1 P dmu = q*(e+pi) + A(P) + c4(P)   is an integer linear form, and  P >= 0 on [0,1]  makes it > 0.
# Search: P = sum lam_j t^j (1-t)^(N-j), lam_j nonnegative integers.
from fractions import Fraction as Q
from math import factorial, comb, lcm
import mpmath as mp, math
from flint import fmpz_mat
def bern(N,j):
    p=[0]*(N+1)
    for k in range(N-j+1): p[j+k]=comb(N-j,k)*(-1)**k
    return p
def Bf(p): return sum(pk*sum((-1)**j*factorial(k)//factorial(k-j) for j in range(k+1)) for k,pk in enumerate(p))
def Af(p): return -sum((-1)**k*factorial(k)*pk for k,pk in enumerate(p))
def ati(p):
    re=sum(pk*[1,0,-1,0][k%4] for k,pk in enumerate(p)); im=sum(pk*[0,1,0,-1][k%4] for k,pk in enumerate(p)); return re,im
def c4(p):
    re,im=ati(p); r=p[:]; r[0]-=re
    if len(r)>1: r[1]-=im
    q=[0]*max(len(r)-2,0)                       # divide by t^2+1
    for k in range(len(r)-1,1,-1):
        q[k-2]=r[k]; r[k-2]-=r[k]
    return 4*sum((Q(x,k+1) for k,x in enumerate(q)),Q(0))
def run(N):
    mp.mp.dps=150+5*N
    e,pi,ln2=mp.e,mp.pi,mp.log(2)
    rows=[]
    for j in range(N+1):
        p=bern(N,j); B=Bf(p); A=Af(p); re,im=ati(p); c=c4(p)
        w=B*e+A+re*pi+2*im*ln2+mp.mpf(c.numerator)/c.denominator
        assert w>0
        rows.append((j,B,A,re,im,c,w))
    D=1
    for r in rows: D=lcm(D,r[5].denominator)
    n=N+1; K=10**(40+3*N)
    M=fmpz_mat([[1 if i==k else 0 for k in range(n)]+[K*rows[i][4],K*(rows[i][1]-rows[i][3]),K*int(rows[i][5]*D)] for i in range(n)]+[[0]*n+[0,0,K*D]]).lll()
    basis=[[int(M[i,k]) for k in range(n)] for i in range(n+1) if all(int(M[i,n+t])==0 for t in range(3)) and any(int(M[i,k]) for k in range(n))]
    Pb=60+int(5*N)
    W=[int(mp.nint(r[6]*mp.mpf(2)**Pb)) or 1 for r in rows]
    wmax=max(r[6] for r in rows); best=None; tau=wmax*mp.mpf(2)**30
    while tau>wmax*mp.mpf(2)**-260:
        T=[int(mp.nint(tau*mp.mpf(2)**Pb))]*n; Mb=T[0]//4+1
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
                    val=sum(l*r[6] for l,r in zip(lam,rows))
                    if best is None or val<best[0]: best=(val,lam)
        tau/=2
    return D,len(basis),best,rows
if __name__=="__main__":
    print(" N   log10(lcm modulus)   max lam_j    log10 I(P)    log10|q|    q*I(P)")
    for N in [8,12,16,20,24,28,32,40]:
        D,rk,best,rows=run(N)
        if best is None: print(f"{N:3d}  {math.log10(D):6.1f}   none found"); continue
        val,lam=best
        q=sum(l*r[1] for l,r in zip(lam,rows)); assert q==sum(l*r[3] for l,r in zip(lam,rows)) and sum(l*r[4] for l,r in zip(lam,rows))==0
        cc=sum(Q(l)*r[5] for l,r in zip(lam,rows)); assert cc.denominator==1
        p=sum(l*r[2] for l,r in zip(lam,rows))+int(cc)
        assert abs(q*(mp.e+mp.pi)+p-val)<abs(val)*mp.mpf(10)**-20
        print(f"{N:3d}      {math.log10(D):6.1f}          {max(lam):10d}     {float(mp.log10(val)):8.2f}     {float(mp.log10(abs(q))) if q else float('-inf'):7.2f}    {float(abs(q)*val):.3g}",flush=True)
        if N==16: print("     N=16 solution lam =",lam)
