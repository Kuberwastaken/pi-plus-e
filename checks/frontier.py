"""Independent large denominator witness. Optional gmpy2. No Arb or floating-point decisions."""
from gmpy2 import mpz
# A block encodes x -> (s + p*x)/q. Compose it as a balanced tree.
def block(i, j, m):
    if j-i == 1:
        p,q = (-(2*i+1), m*m*(2*i+3)) if m else (1,i+1)
        return mpz(q),mpz(p),mpz(q)
    k=(i+j)//2
    s,p,q=block(i,k,m)
    t,a,b=block(k,j,m)
    return s*b+p*t,p*a,q*b
def interval(m,n,D):
    s,p,q=block(0,n,m)
    # s/q sums n successive terms with initial term 1.
    # atan(1/m) uses a prefactor 1/m and an alternating-series enclosure.
    # exp(1) has positive tail < 2/n! for n >= 1.
    assert n>=1 and n%2==0 and p>0
    den=(m or 1)*q
    return s*D//den,(s+(p if m else 2*p))*D//den+1

def verify(places=200040):
    if not __debug__:raise RuntimeError('Do not disable assertions')
    D=mpz(10)**places
    a,b=interval(5,145000,D)
    c,d=interval(239,43000,D)
    e,f=interval(0,51000,D)
    # Machin: tan(4 atan(1/5))=120/119. Subtract atan(1/239)
    # to get tangent 1 on (0,pi/2).
    lo,hi=16*a-4*d+e,16*b-4*c+f
    assert 0 < hi-lo <= 42
    assert 5*D < lo < hi < 6*D
    limit=mpz(10)**100014
    x,y,z,w=lo,D,hi,D
    u,v,r,t=mpz(0),mpz(1),mpz(1),mpz(0)
    steps=0
    while True:
        m,g=divmod(x,y)
        h,j=divmod(z,w)
        if m!=h or g==0 or j==0:break
        u,v,r,t=r,t,m*r+u,m*t+v
        steps+=1
        x,y,z,w=w,j,y,g
    if u*t>r*v:u,v,r,t=r,t,u,v
    # Direct final check. For any h/k inside these neighbours, the two
    # positive integers v*h-u*k and r*k-t*h yield k >= v+t.
    assert v>0 and t>0 and v*r-u*t==1
    assert u*D < lo*v and hi*t < r*D
    q=v+t
    assert q>limit
    power=100014
    while q>=limit*10:power+=1;limit*=10
    print(f'{steps} shared quotients. Farey determinant 1. Bracket width <= 42/10^{places}.')
    print(f'Minimum denominator bound starts {q//(limit//10000000)}... ({power+1} digits).')
    print(f'Any rational representation needs q > 10^{power}.')
if __name__=='__main__':verify()
