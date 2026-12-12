"""Exact checks of the local Euler-denominator lifting and confluent divisor.
No test involves an assumption about the actual value of pi+e.
"""
import math, itertools
from fractions import Fraction
import sympy as S
from sympy.polys.matrices import DomainMatrix

def val(a,p):
    assert a
    v=0
    while a%p==0:a//=p;v+=1
    return v

def Fmod(n,r):
    m=7**r
    # (2k)!/k! has valuation >= floor(k/7)
    return sum((-1)**k* (math.factorial(2*k)//math.factorial(k)) * math.comb(n+k,2*k) for k in range(7*r))%m

x=S.Symbol('x')
F10=S.expand(sum((-1)**k*S.prod(x+j for j in range(1-k,k+1))/math.factorial(k) for k in range(11)))
F10d=S.diff(F10,x)
roots1=[n for n in range(7) if Fmod(n,1)==0]
roots2=[n for n in range(49) if Fmod(n,2)==0]
assert roots1==[2,4] and roots2==[18,30]
assert all(F10d.subs(x,n).is_Integer for n in roots2)
assert [int(F10d.subs(x,n))%7 for n in roots2]==[2,5]
print('7-adic root classes modulo 7:',roots1)
print('7-adic root classes modulo 49:',roots2)
print('derivative residues at mod-49 roots: 2, 5')
# Hensel lifts: actual modular evaluation, not just extrapolating patterns.
roots=roots2
for r in range(3,41):
    mod=7**(r-1)
    new=[]
    for a in roots:
        lifts=[a+t*mod for t in range(7) if Fmod(a+t*mod,r)==0]
        assert len(lifts)==1
        new+=lifts
    roots=new
    assert (sum(roots)+1)%7**r==0
    if r in (3,4,5,10,20,30,40): print(f'7^{r}: {roots}')
# Direct recurrence cross-check for n up to 3000, modulo 7^10.
a,b=1,1
for n in range(3001):
    assert Fmod(n,10)==((-1)**n*a)%7**10
    a,b=b,((4*n+6)*b+a)%7**10
print('3001 recurrence / binomial comparisons passed.')
# synthetic scaled integer jet matrix: row all (j,s,b1,b2), strict cutoff
# polynomial P(Y,Z1,Z2), substitute Y=1+t, Z_i=j*d*c_i+q_i*t+u_i
# rank test and divisibility (conditional on nonzero full-row minor).
def jettest(K,H,d,c,q,weights=(1,2),v0=3,theta=Fraction(1,2),w0=1):
    w1,w2=weights
    rows=[(j,s,b1,b2) for j in range(K) for s in range(H) for b1 in range(H) for b2 in range(H) if v0*s+(w1*b1+w2*b2)/theta<H]
    cols=[(h,a1,a2) for h in range(H//w0+1) for a1 in range(H//w1+1) for a2 in range(H//w2+1) if w0*h+w1*a1+w2*a2<=H]
    def entry(row,col):
        j,s,b1,b2=row; h,a1,a2=col
        if a1<b1 or a2<b2:return 0
        k1,k2=a1-b1,a2-b2
        total=0
        for r1 in range(min(k1,s)+1):
            for r2 in range(min(k2,s-r1)+1):
                r0=s-r1-r2
                if r0<=h:
                    total+=math.comb(h,r0)*math.comb(k1,r1)*math.comb(k2,r2)*(j*d*c[0])**(k1-r1)*(j*d*c[1])**(k2-r2)*q[0]**r1*q[1]**r2
        return total*math.comb(a1,b1)*math.comb(a2,b2)
    mat=S.Matrix([[entry(r,col) for col in cols] for r in rows]); M=len(rows)
    dm=DomainMatrix.from_Matrix(mat)
    _, piv=dm.rref()
    if len(piv)!=M:
        print('rank deficient synthetic test',K,H,d, len(piv),M);return
    minor=mat[:,list(piv)]
    det=int(DomainMatrix.from_Matrix(minor).det())
    groups={}
    for j,s,b1,b2 in rows:
        if j==0:groups[(s,b1)]=groups.get((s,b1),0)+1
    ex=sum(v*v for v in groups.values())
    V=math.prod((j-i)*d for i in range(K) for j in range(i+1,K))
    good=V
    while (g:=math.gcd(good,c[-1]))>1:good//=g
    assert det and det%good**ex==0
    print(f'K={K} H={H} d={d} rows={M} cols={len(cols)} V_good={good} exponent={ex} divisor_digits={len(str(good**ex))} determinant_digits={len(str(abs(det)))}')
for K,H,d,c,q in [(2,5,7,(1,3),(3,10)),(3,7,7,(1,3),(3,10)),(3,8,5,(2,3),(3,11)),(4,10,3,(1,2),(5,7))]:
    jettest(K,H,d,c,q)
# water-filling optimized margin, as derived in notes.
c=math.log(2)/4
for eps in (.1,.01,.001,.0001):
    nu=2+eps; z=eps*eps/(4*(1+eps))
    m0=math.log(4/c**2)/math.log1p(z)
    print(f'eps={eps:g} analytic cap={z:.8g}, necessary m>{m0:.8g} (before errors, published column bound)')

# Period modulo every integer m for both Padé numerator and denominator.
# A_n=sum C_k binom(n+k,2k), B_n=(-1)^n sum(-1)^k C_k binom(n+k,2k).
def abmod(n,m):
    a,b=1,1; c,d=1,3 # B0,B1,A0,A1
    for j in range(n):
        a,b=b,((4*j+6)*b+a)%m
        c,d=d,((4*j+6)*d+c)%m
    return c%m,a%m
for m in range(2,80):
    for n in range(13):assert abmod(n,m)==abmod(n+2*m,m)
print('1014 exact periodicity checks for A_n and B_n passed.')

# Actual Gaussian-rational jets, log truncated at degree 2.
K,H,d,c,q=3,7,7,(1,3),(3,10)
w1,w2=1,2; theta=Fraction(1,2); v0=3
rows=[(j,s,b1,b2) for j in range(K) for s in range(H) for b1 in range(H) for b2 in range(H) if v0*s+(w1*b1+w2*b2)/theta<H]
cols=[(h,a1,a2) for h in range(H+1) for a1 in range(H+1) for a2 in range(H//2+1) if h+w1*a1+w2*a2<=H]
from sympy.polys.domains import QQ_I
from functools import lru_cache
D=2**(H+H//2)
@lru_cache(None)
def powers(j,i,n):
    # coefficients at t^0..H of (2i j d c_i + q_i(t-t²/2))^n
    if n==0:return [QQ_I.one]+[QQ_I.zero]*H
    z=[QQ_I.convert(2*S.I*j*d*c[i]),QQ_I.convert(q[i]),QQ_I.convert(-S.Rational(q[i],2))]
    prev=powers(j,i,n-1)
    return [sum((z[k]*prev[s-k] for k in range(min(s,2)+1)),QQ_I.zero) for s in range(H+1)]
def gent(row,col):
    j,s,b1,b2=row; h,a1,a2=col
    if a1<b1 or a2<b2:return QQ_I.zero
    A,B=powers(j,0,a1-b1),powers(j,1,a2-b2)
    return D*math.comb(a1,b1)*math.comb(a2,b2)*sum((math.comb(h,s-i-k)*A[i]*B[k] for i in range(s+1) for k in range(s-i+1) if s-i-k<=h),QQ_I.zero)
mat=DomainMatrix([[gent(r,col) for col in cols] for r in rows], (len(rows),len(cols)), QQ_I)
_, piv=mat.rref(); assert len(piv)==len(rows)
minor=mat.extract(list(range(len(rows))),list(piv)); det=minor.det()
assert det!=QQ_I.zero
from collections import Counter
sizes=Counter((s,b1) for j,s,b1,b2 in rows if j==0)
ex=sum(v*v for v in sizes.values()); V=2*d**3; good=d**3 # remove 2,3 from 2i*c_m
real,imag=det.x,det.y
assert real.denominator==imag.denominator==1
assert int(real)%good**ex==int(imag)%good**ex==0
print('Gaussian-rational truncated-log jet minor: size',len(rows),'divisor',good,'**',ex,'; exact divisibility passed.')
