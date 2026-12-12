# Round 11: ChatGPT's positive-measure framework, pushed further.
#   theta - 1 = int_0^{1/4} dnu(t)/(1+t),  nu >= 0, rational moments m_k.
#   I(P) = int P dnu/(1+t) = P(-1)(theta-1) + C(P),  C(P) rational.
# Improvement: use the Bernstein-type basis beta_j = t^j (1-4t)^(N-j)  (>= 0 on [0,1/4], integer coefficients).
#   P = sum_j lam_j beta_j with NONNEGATIVE INTEGERS lam_j is automatically >= 0, and the integrality condition
#   C(P) = sum_j lam_j gamma_j in Z is LINEAR.  (No quadratic congruence needed.)
from fractions import Fraction as Q
from math import factorial, comb, lcm, gcd, log10
import mpmath as mp, sys
from flint import fmpz_mat
def divseries(a,b,N):
    c=[]
    for k in range(N): c.append((a[k]-sum((b[j]*c[k-j] for j in range(1,k+1)),Q(0)))/b[0])
    return c
def moments(K):
    C=[Q(1,2**(2*k)*factorial(2*k)) for k in range(K)]
    U=[Q(1,2**(2*k+1)*factorial(2*k+1)) for k in range(K)]
    E=divseries([2*x for x in U],[a-b for a,b in zip(C,U)],K)                 # E(z)-1
    G=[4*Q((-1)**k,2*k+1)*(Q(1,2**(2*k+1))+Q(1,3**(2*k+1))) for k in range(K)]  # pi part
    return [(-1)**k*(a+b) for k,(a,b) in enumerate(zip(E,G))]
def Cfun(p,mom):          # C(P) for coefficient list p
    at=sum((-1)**k*x for k,x in enumerate(p))
    a=[0]*(len(p)-1)
    if a:
        a[-1]=p[-1]
        for k in range(len(a)-2,-1,-1): a[k]=p[k+1]-a[k+1]
    return at, sum((x*y for x,y in zip(a,mom)),Q(0))
def beta(N,j):
    p=[0]*(N+1)
    for k in range(N-j+1): p[j+k]=comb(N-j,k)*(-4)**k
    return p
if __name__=="__main__":
    mom=moments(12)
    # sanity: Hankel determinants positive (Stieltjes moment sequence)
    def det(M):
        M=[r[:] for r in M]; n=len(M); d=Q(1)
        for i in range(n):
            p=next((r for r in range(i,n) if M[r][i]!=0),None)
            if p is None: return Q(0)
            if p!=i: M[i],M[p]=M[p],M[i]; d=-d
            d*=M[i][i]
            for r in range(i+1,n):
                f=M[r][i]/M[i][i]
                M[r]=[x-f*y for x,y in zip(M[r],M[i])]
        return d
    print("Hankel dets det[m_{i+j}] n=1..5 positive:",[det([[mom[i+j] for j in range(n)] for i in range(n)])>0 for n in range(1,6)],
          " shifted det[m_{i+j+1}]:",[det([[mom[i+j+1] for j in range(n)] for i in range(n)])>0 for n in range(1,6)])
    print("m_0 =",mom[0]," m_k/m_{k-1} (should stay < 1/4):",[float(mom[k]/mom[k-1]) for k in (1,4,8,11)])
