# A FREE family of certificates: for every integer q and every integer polynomial U,
#   L = (5t-1)U + (t^2-1)U',  S1 = (t-1)L,  S = (1+t^2)S1,  G = (1+t^2)S,   P = q + G + G'
# satisfies all three arithmetic conditions of PosKernel automatically, and
#   int_0^1 P(t)(e^t + 4/(1+t^2)) dt = q(pi+e) - (q + 9U(0) + 5U'(0)).
import sys, random, math
sys.path.insert(0,'../Round12')
from inst import seqs
from fractions import Fraction as Q
import mpmath as mp
from flint import fmpz_mat
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def padd(a,b):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def pder(a): return [i*a[i] for i in range(1,len(a))] or [0]
def Pof(q,U):
    L=padd(pmul([-1,5],U),pmul([-1,0,1],pder(U)))
    S1=pmul([-1,1],L); S=pmul([1,0,1],S1); G=pmul([1,0,1],S)
    return padd([q],padd(G,pder(G)))
if __name__=="__main__":
    random.seed(1); ok=True
    for trial in range(200):
        d=random.randint(0,12); U=[random.randint(-50,50) for _ in range(d+1)]; q=random.randint(-10**6,10**6)
        p=Pof(q,U); N=len(p)-1
        al,be,sg,ta,rh=seqs(N+2)
        c1=sum(p[k]*ta[k] for k in range(N+1))==0
        c2=sum(p[k]*al[k] for k in range(N+1))==sum(p[k]*sg[k] for k in range(N+1))==q
        m=sum(Q(p[k])*rh[k] for k in range(N+1)); c3=m.denominator==1
        n=sum(p[k]*be[k] for k in range(N+1))+int(m)
        c4= n==-(q+9*U[0]+5*(U[1] if d>=1 else 0))
        ok&=c1 and c2 and c3 and c4
    print("200 random (q,U): all three arithmetic conditions hold and n = -(q+9U(0)+5U'(0)):",ok)
