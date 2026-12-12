from fractions import Fraction
from math import gcd

# State at the convergent immediately preceding 2j.
def step(P,Q,R,S,j,mod=None):
    for a in (2*j,1,1):
        P,Q,R,S = a*P+R,a*Q+S,P,Q
        if mod is not None:
            P,Q,R,S = (v % mod for v in (P,Q,R,S))
    return P,Q,R,S

def period(a,b):
    mod=b*b
    start=(3%mod,1%mod,2%mod,1%mod,1%mod)
    P,Q,R,S,j=start
    count=0; total=0; gs=set()
    while True:
        g=gcd(a*Q-b*P,b*Q,mod)
        gs.add(g); total+=g**4; count+=1
        P,Q,R,S=step(P,Q,R,S,j,mod)
        j=(j+1)%mod
        if (P,Q,R,S,j)==start: break
        assert count<1000000
    return count,Fraction(total,count),sorted(gs)

def cf(a,b):
    while b:
        d,a1=divmod(a,b)
        yield d
        a,b=b,a1

def transformed(a,b,P,Q):
    d=a*Q-b*P
    assert d>0
    return b*Q,d

def approx_stats(a,b,J):
    P,Q,R,S=3,1,2,1
    for j in range(1,J): P,Q,R,S=step(P,Q,R,S,j)
    num,den=transformed(a,b,P,Q)
    cutoff=den//gcd(num,den)
    for j in range(J,J+5): P,Q,R,S=step(P,Q,R,S,j)
    seq1=list(cf(*transformed(a,b,P,Q)))
    seq2=list(cf(*transformed(a,b,R,S)))
    seq=[]
    for u,v in zip(seq1,seq2):
        if u!=v: break
        seq.append(u)
    q,prev=1,0; total=0; reached=False
    for k in range(1,len(seq)):
        if q>=cutoff: reached=True; break
        total+=seq[k]**2
        q,prev=seq[k]*q+prev,q
    assert reached
    return total

for a,b in [(3,1),(7,2),(10,3),(13,4),(17,5),(29,7)]:
    per,mean,gs=period(a,b)
    coefficient=Fraction(4,3*b**4)*mean
    print(f'r={a}/{b} period={per} gcd spectrum={gs} mean(g^4)={mean} digit-square coefficient={coefficient}')
    for J in (50,200,1000,3000):
        total=approx_stats(a,b,J)
        ratio=Fraction(total,J**3)/coefficient
        print(f' J={J:4d} ratio={float(ratio):.9f}  exact sum={total}')
