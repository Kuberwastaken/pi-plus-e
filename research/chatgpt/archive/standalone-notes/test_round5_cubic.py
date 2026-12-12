from fractions import Fraction as F
from math import factorial,lcm,gcd
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ
import mpmath as mp

def mul(a,b,N):
 return [sum((a[j]*b[k-j] for j in range(k+1)),F(0)) for k in range(N)]
def run(n,mode):
 N=4*(n+1)-1
 E=[F(1,factorial(k)) for k in range(N)]
 P=[F(0)]*N
 for k in range(1,N,2):
  t=(-1)**((k-1)//2)
  P[k]=F(4*t,k) if mode=='atan' else F(16*t,k*5**k)-F(4*t,k*239**k)
 T=[x+y for x,y in zip(E,P)]
 S=[[F(1)]+[F(0)]*(N-1),T,mul(T,T,N),mul(mul(T,T,N),T,N)]
 rows=[]
 for k in range(N):
  row=[s[k-d] if k>=d else F(0) for s in S for d in range(n+1)]
  den=lcm(*(x.denominator for x in row))
  vals=[int(x*den) for x in row]; g=gcd(*vals); rows.append([v//g for v in vals])
 mat=DomainMatrix.from_list(rows,ZZ)
 ker=mat.nullspace().to_list(); assert len(ker)==1
 v=list(map(int,ker[0])); c=[sum(v[j*(n+1):(j+1)*(n+1)]) for j in range(4)]
 g=gcd(*c); c=[x//g for x in c]; H=max(map(abs,c)); A,B,C,D=c
 mp.mp.dps=4*len(str(H))+80
 theta=mp.e+mp.pi
 val=abs(A+B*theta+C*theta**2+D*theta**3)
 print(mode,n,'log H',float(mp.log(H)),'eta',float(-mp.log(val)/mp.log(H)),'no root primes', [p for p in (2,3,5,7,11,13,17,19,23,29,31) if D%p and all((A+B*x+C*x*x+D*x*x*x)%p for x in range(p))],flush=True)
for n in (2,4,6,8):
 for mode in ('atan',):
  run(n,mode)
