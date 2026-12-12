"""Mixed signed determinant test, in the style of the Sept-2026 Catalan determinant proof.
Kernel 1: e^y dy on [0,1]            moments (-1)^k (D_k e - k!)            (D_k derangements)
Kernel 2: dy/(2 sqrt(y)(1+y)) [0,1]  moments (-1)^k (pi/4 - s_k)            (s_k Leibniz partial sums)
Rows: integer polynomials p of degree < 2n with  A(p y^j) = kappa p(-1)(-1)^j  (j<n), which forces every
entry of the mixed moment matrix into Q + Q(e+pi).  By exterior-algebra duality the n x n mixed determinant is
  Phi_n(theta) = det_{2n x 2n} [ D_{k+j} - kappa | kappa*theta - (k+j)! - 4 kappa s_{k+j} ] / g_n ,
linear in theta = e + pi, and equal to det[ D_{k+j}-kappa | (-1)^{k+j} mu_{k+j} ] with mu the true (small) moments.
We compute the primitive integer form Q*theta - P and its real size.  delta>0  <=>  form -> 0."""
from fractions import Fraction as Fr
from math import factorial, gcd, lcm, log
import sys
from mpmath import mp, mpf, e, pi, log as mlog, fabs

def bareiss(M):
    n=len(M); M=[r[:] for r in M]; sign=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]!=0: M[k],M[i]=M[i],M[k]; sign=-sign; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return sign*M[-1][-1]

def detQ(M):  # exact determinant of a Fraction matrix via column scaling + Bareiss
    n=len(M); scale=1; I=[[0]*n for _ in range(n)]
    for j in range(n):
        L=1
        for i in range(n): L=lcm(L, M[i][j].denominator)
        scale*=L
        for i in range(n): I[i][j]=int(M[i][j]*L)
    return Fr(bareiss(I), scale)

def primitive(q,p):
    L=lcm(q.denominator,p.denominator); Q=int(q*L); P=int(p*L); g=gcd(Q,P) or 1
    return Q//g, P//g

def report(tag,n,q,p,theta_fn):
    if q==0: print(tag,n,"q=0"); return
    Q,P=primitive(q,p)
    digs=len(str(abs(Q)))+60; mp.dps=digs
    v=fabs(Q*theta_fn()+P)
    lq=float(mlog(abs(Q))); lv=float(mlog(v)) if v>0 else float('-inf')
    dl = (-lv/lq) if lq>0 else float('nan')
    print(f"{tag} n={n:2d}  log|Q|={lq:10.1f}  log|Q*theta-P|={lv:10.1f}  delta={dl:+.3f}  log|Q|/n^2={lq/n/n:6.2f}", flush=True)

def mixed(n,kappa=Fr(1)):
    N=3*n
    D=[1,0]
    for k in range(2,N+2): D.append((k-1)*(D[k-1]+D[k-2]))
    s=[Fr(0)]
    for m in range(N+2): s.append(s[-1]+Fr((-1)**m,2*m+1))
    def build(theta):
        return [[Fr(D[k+j])-kappa for j in range(n)]+[kappa*theta-factorial(k+j)-4*kappa*s[k+j] for j in range(n)] for k in range(2*n)]
    d0=detQ(build(Fr(0))); d1=detQ(build(Fr(1)))
    return d1-d0, d0

def control(n,kappa=Fr(1)):   # pi + log 2 : plain Hankel determinant of (1/(1+y) + 4 kappa w2) dy
    h=[Fr(0)]
    for m in range(1,2*n+2): h.append(h[-1]+Fr((-1)**(m-1),m))
    s=[Fr(0)]
    for m in range(2*n+2): s.append(s[-1]+Fr((-1)**m,2*m+1))
    def build(xi): return [[xi-h[i+j]-4*kappa*s[i+j] for j in range(n)] for i in range(n)]
    d0=detQ(build(Fr(0))); d1=detQ(build(Fr(1)))
    return d1-d0, d0


def single_log(n,a):   # xi = log(1+1/a): Hankel of dy/(a+y) on [0,1]
    def r(k): return sum(Fr((-1)**(m-1),m*a**m) for m in range(1,k+1))
    R=[r(k) for k in range(2*n)]
    def build(xi): return [[Fr((-a)**(i+j))*(xi-R[i+j]) for j in range(n)] for i in range(n)]
    d0=detQ(build(Fr(0))); d1=detQ(build(Fr(1)))
    return d1-d0, d0
def single_pi(n):      # xi = pi/4 : Hankel of w2
    s=[Fr(0)]
    for m in range(2*n+2): s.append(s[-1]+Fr((-1)**m,2*m+1))
    def build(xi): return [[xi-s[i+j] for j in range(n)] for i in range(n)]
    d0=detQ(build(Fr(0))); d1=detQ(build(Fr(1)))
    return d1-d0, d0
if __name__=="__main__":
    for a in (1,2,8):
        print(f"CONTROL xi = log(1+1/{a})")
        for n in (4,8,12,16,20):
            q,p=single_log(n,a); report("log  ",n,q,p,lambda: mlog(1+mpf(1)/a))
    print("CONTROL xi = pi/4 (kernel 2 alone)")
    for n in (4,8,12,16,20):
        q,p=single_pi(n); report("pi/4 ",n,q,p,lambda: pi/4)
    print("MIXED    theta = e + pi")
    for n in (1,2,3,4,5,6,8,10,12,14,16):
        q,p=mixed(n); report("mixed",n,q,p,lambda: e+pi)
