"""Power-pushforward Stieltjes moment test: exact local Smith index bounds."""
import sys
from math import log,lcm
from sympy import primerange
# local.py is provided in this directory
from local import moment_data, val, local_smith

def run(n,m,c):
 d=n+1
 B=[[c[m*(i+j)] for j in range(d)] for i in range(d)]
 M=lcm(*(x.denominator for row in B for x in row)); A=[[int(x*M) for x in row] for row in B]
 lo=hi=0.;rem=M
 for p in primerange(2,4*m*n+2):
  k=val(M,p)
  if not k:continue
  rem//=p**k
  a=local_smith(A,p,k);defects=[k-v for v in a]
  # Odd p: necessary isotropic index bound. p=2: account for polarization.
  lo+=max(0,(sum(defects)-(d if p==2 else 0))/2)*log(p)
  hi+=sum((v+1)//2 for v in defects)*log(p)
 assert rem==1
 # Chebyshev leading coefficients: interval length 4^-m, degree j -> 2^(2j-1)*4^(mj).
 # Upper bound on log(volume/2^d): |Chebyshev coordinates| <=2 (constant <=1).
 # Sufficient volume lower bound by L1 Chebyshev coefficient ball.
 logdet=sum(((2+2*m)*j-1)*log(2) for j in range(1,d))
 vol_upper=logdet+(d-1)*log(2)
 vol_lower=logdet-sum(log(j) for j in range(1,d+1))
 print(f'n={n:2} m={m:2} logMod={log(M):10.2f} indexLB={lo:11.2f} volUB={vol_upper:11.2f} ratio={lo/vol_upper:7.3f} sufficientIndexUB={hi:11.2f} volLB={vol_lower:11.2f}',flush=True)

if __name__=='__main__':
 c=moment_data(2*24*9,'mixed')
 for n in (4,8,12,16,24):
  for m in (1,3,5,7,9):run(n,m,c)
