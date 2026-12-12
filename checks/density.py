"""Recompute R20 trajectories, using rational intervals and 160-bit MPFR for log labels."""
from pathlib import Path
from gmpy2 import mpz, log, get_context
import json
from frontier import interval
get_context().precision=160
D=mpz(10)**32000
a,b=interval(5,24000,D)
c,d=interval(239,7000,D)
e,f=interval(0,8400,D)
def density(lo,hi,den):
    x,y,z,w=lo,den,hi,den
    p,q=mpz(1),mpz(0)
    T=100
    counts=[]
    n=0
    while T<=30000:
        m,u=divmod(x,y)
        h,v=divmod(z,w)
        assert m==h and u and v
        p,q=q,m*q+p
        l=log(q)
        while l>T and T<=30000:
            assert abs(l-T)>1e-25
            counts.append(n)
            T+=100
        if T<=30000:assert abs(l-T)>1e-25
        n+=1
        x,y,z,w=w,v,y,u
    return counts
curves={'π':density(16*a-4*d,16*b-4*c,D),'e':density(e,f,D)}
for j,k in [(41,7),(293,50),(920,157)]:
    curves[f'{j}/{k} − e']=density(j*D-k*f,j*D-k*e,k*D)
for name,ys in curves.items():
    print(name,[round(ys[t//100-1]/t,4) for t in (100,1000,10000,30000)])
(Path(__file__).parent/'density.json').write_bytes((json.dumps(curves,ensure_ascii=False)+'\n').encode())

