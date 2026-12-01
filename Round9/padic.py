# (A) verify ChatGPT's 3-adic facts; (B) test the proposed "real zero => 3-adic zero" bridge on Euler's identity
#     inside the SAME function system: K(z) = cos(G(z)) + 1, rational Taylor coefficients.
from fractions import Fraction as Q
from math import factorial
def v3(x):
    if x==0: return 10**9
    a,b=abs(x.numerator),x.denominator; v=0
    while a%3==0: a//=3; v+=1
    while b%3==0: b//=3; v-=1
    return v
assert (4+3j)**5==complex(-3116,-237)
N=121
t,u=Q(3,4),Q(237,3116)
g=[Q(0)]*(N+1)                       # Taylor coefficients of G(z)=5 atan(3z/4)-atan(237z/3116)
for k in range(0,(N-1)//2+1):
    g[2*k+1]=(5*t**(2*k+1)-u**(2*k+1))*(-1)**k/(2*k+1)
print("(A) v3 of partial sums of G at z=1 (3-adic limit should be 0):",[v3(sum(g[:n+1])) for n in (5,11,21,41,81,121)])
E=[sum(Q(3**k,factorial(k)) for k in range(n+1)) for n in (1,2,5,20,60)]
print("    exp_3(3) partial sums mod 9:",[ (e.numerator*pow(e.denominator,-1,9))%9 for e in E], " cubes mod 9: {0,1,8}")
# series composition cos(G(z)) = sum_j (-1)^j G^{2j}/(2j)!
def mul(a,b):
    c=[Q(0)]*(N+1)
    for i,x in enumerate(a):
        if x==0: continue
        for j,y in enumerate(b[:N+1-i]):
            if y: c[i+j]+=x*y
    return c
G2=mul(g,g); term=[Q(1)]+[Q(0)]*N; K=term[:]
for j in range(1,N//2+1):
    term=mul(term,G2); 
    K=[K[i]+(-1)**j*term[i]/factorial(2*j) for i in range(N+1)]
K[0]+=1                               # K(z)=cos(G(z))+1
ps=Q(0); out=[]
for n in range(N+1):
    ps+=K[n]
    if n in (20,40,80,120): out.append((n,float(ps),v3(ps-2)))
print("(B) K(z)=cos(G(z))+1 at z=1:  (order, REAL partial sum -> 0, v3(partial sum - 2) -> infinity)")
for o in out: print("   ",o)
