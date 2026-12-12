"""Mixed determinants with exact continuous-component annihilation.
The Rodrigues rows are provably orthogonal to the arctangent moments.
No numerical relation search; all coefficients and determinant gcds exact.
"""
from fractions import Fraction as Q
from math import factorial,gcd,lcm,comb,log10
from local import moment_data
from hankel_sparse import det
import mpmath as mp

def conv(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b): c[i+j]+=x*y
 return c

def R(n,l,ends):
 # 4^n/n! t^(1/2) D^n[t^(n+l-1/2) prod(1-A*t)^n]
 a=[1]
 for A in ends:a=conv(a,[comb(n,k)*(-A)**k for k in range(n+1)])
 b=[0]*l
 for k,x in enumerate(a):
  v=Q(4**n*x,factorial(n))
  for s in range(n):v*=Q(2*(n+l+k-s)-1,2)
  assert v.denominator==1
  b.append(int(v))
 g=gcd(*b)
 return [x//g for x in b]

def moment_G(k,ends):
 if ends==[1]:return Q(4,2*k+1)
 assert ends==[4,9]
 return Q(4,2*k+1)*(Q(1,2**(2*k+1))+Q(1,3**(2*k+1)))

def setup(K,ends):
 cE=moment_data(K+1,'e')
 mE=[cE[j]+cE[j+1] for j in range(K+1)]
 mG=[moment_G(j,ends) for j in range(K+1)]
 c=[Q(0)]
 for x,y in zip(mE,mG):c.append(x+y-c[-1])
 return mE,mG,c

def run(n,ends,mode,mE,mG,c):
 # n-1 pure E rows, each R_n,l has exact vanishing against j<n on all intervals.
 rows=[]
 for l in range(n-1):
  r=R(n,l,ends)
  assert all(sum((a*mG[k+j] for k,a in enumerate(r)),Q(0))==0 for j in range(n))
  rows.append([sum((a*mE[k+j] for k,a in enumerate(r)),Q(0)) for j in range(n)])
 p=[1] if mode=='constant' else R(n,n-1,ends)
 at=sum((-1)**k*a for k,a in enumerate(p)); assert at
 r0=[sum((a*c[k+j] for k,a in enumerate(p)),Q(0)) for j in range(n)]
 r1=[at*(-1)**j for j in range(n)]
 a=det([r0]+rows); b=det([r1]+rows)
 if not b: print('degenerate',n,ends,mode);return
 d=lcm(a.denominator,b.denominator);a=int(a*d);b=int(b*d);g=gcd(a,b);a//=g;b//=g
 mp.mp.dps=max(100,len(str(abs(a)))+len(str(abs(b)))+100)
 v=a+b*(mp.e+mp.pi-1)
 print(f'ends={str(ends):6} mode={mode:8} n={n:2} log10|form|={float(mp.log10(abs(v))):10.3f} log10|q|={log10(abs(b)):10.3f}',flush=True)
if __name__=='__main__':
 for ends in ([1],[4,9]):
  mE,mG,c=setup(110,ends)
  for n in (2,3,4,5,6,8,10,12,16,20):
   for mode in ('constant','high'):run(n,ends,mode,mE,mG,c)
