"""Boundary reduction of the mixed moment functional, exact rational check.
Requires local.py from the prior round (copied alongside this script for reproducibility)."""
from local import moment_data,val
from sympy import primerange
from fractions import Fraction
from math import floor

def boundary(p,L):
 # S(X)=sum (-1)^a X^((p^a-1)/(p-1)); F=1/(2-S).
 terms=[]; n=1; sign=-1
 while n<=L:
  terms.append((n,sign));n=1+p*n;sign=-sign
 f=[1]
 for k in range(1,L+1):
  f.append(sum(s*f[k-n] for n,s in terms if n<=k)%p)
 return f

def predict(p,j,f):
 h=(p-1)//2
 if j%h:return 0
 k=j//h
 ans=(4*f[k]-(2 if k==0 else 0))*((-1)**(h*k))
 if k in (0,1):ans+=10*pow(3,-1,p)
 return ans%p

def rat_mod(x,p):
 assert x.denominator%p, (x,p)
 return x.numerator*pow(x.denominator,-1,p)%p

if __name__=='__main__':
 N=300;c=moment_data(N+1,'mixed'); count=0; maximal=0
 for p in primerange(5,2*N+2):
  h=(p-1)//2; f=boundary(p,N//h)
  for j in range(N+1):
   k,r=divmod(j,h)
   x=c[j+1]*p**k
   assert x.denominator%p,(p,j,x)
   if r==0:
    assert rat_mod(x,p)==predict(p,j,f),(p,j,x,predict(p,j,f))
    maximal+=predict(p,j,f)!=0
   count+=1
 print(f'Checked {count} p-integrality bounds and all {sum(N//((p-1)//2)+1 for p in primerange(5,2*N+2))} boundary residues at degrees 0..{N}; {maximal} are nonzero.')
 for p in (5,7,11,13,17,19,23,31):
  L=200000; f=boundary(p,L);gap=longest=0;where=0
  for i,x in enumerate(f):
   if x:gap=0
   else:
    gap+=1
    if gap>longest:longest=gap;where=i
  assert all(f[p*n]==f[n] for n in range(L//p+1))
  print(f'p={p:2d} nonzero_fraction={sum(x!=0 for x in f)/(L+1):.5f} longest_zero_run={longest} ending_at={where}')
