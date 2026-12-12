# Audit of ChatGPT Round 22 section 6a: N_x(eps) = #{(p,q), q>=2 : |x-p/q| <= q^(-2-eps)}, x = a/b - e.
# Exact enumeration (every counted reduced fraction has Q^2|x-P/Q|<1, hence is a convergent or an
# extreme intermediate fraction) against the claimed asymptotic (2 sqrt(pi) gbar / b)(eps log(1/eps))^(-3/2).
import math
from mpmath import mp, mpf, e as E, floor
mp.dps=5000
def cf_of(x,n):
    out=[]
    for _ in range(n):
        a=int(floor(x)); out.append(a); x=x-a
        x=1/x
    return out
def fracs(x,nterms=900):
    cf=cf_of(x,nterms); p0,q0,p1,q1=1,0,cf[0],1; fr={(p1,q1)}
    for k in range(1,len(cf)):
        a=cf[k]
        for t in {1,a-1,a}:
            if t>=1: fr.add((p0+t*p1,q0+t*q1))
        p0,q0,p1,q1=p1,q1,p0+a*p1,q0+a*q1
        if q1>10**2200: break
    return [(P,Q,abs(x-mpf(P)/Q)) for (P,Q) in fr]
def count(F,eps):
    tot=0; ex=1/(2+mpf(eps))
    for P,Q,d in F:
        if Q*Q*d>=1: continue
        kmax=int(floor((1/d)**ex/Q)); lo=1 if Q>=2 else 2
        if kmax>=lo: tot+=kmax-lo+1
    return tot
def gbar(a,b,n=600):
    # mean over j of gcd(a Q_j - b P_j, b Q_j), P_j/Q_j = convergent of e just before the quotient 2j
    cf=[2]; k=1
    while len(cf)<3*n+5: cf+=[1,2*k,1]; k+=1
    p0,q0,p1,q1=1,0,2,1; gs=[]
    for i in range(1,len(cf)):
        if cf[i]%2==0 and cf[i]>=2 and i%3==2: gs.append(math.gcd(a*q1-b*p1,b*q1))
        p0,q0,p1,q1=p1,q1,p0+cf[i]*p1,q0+cf[i]*q1
    return sum(gs[50:])/len(gs[50:])
for (a,b) in ((0,1),(17,3),(41,7),(100,9)):
    x=E if b==1 else mpf(a)/b-E
    F=fracs(x); g=1.0 if b==1 else gbar(a,b)
    for eps in (0.05,0.02,0.01,0.005):
        n=count(F,eps); s=eps*math.log(1/eps); pred=2*math.sqrt(math.pi)*g/b*s**-1.5
        print("x=%d/%d-e gbar=%.3f eps=%-6g exact N=%-7d claimed asymptotic=%-9.1f ratio=%.3f"%(a,b,g,eps,n,pred,n/pred),flush=True)
