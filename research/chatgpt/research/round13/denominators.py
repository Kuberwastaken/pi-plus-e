"""Check the denominator theorem and the rational-control boundary shift."""
from local import moment_data,val
from frobenius import boundary,predict,rat_mod
from fractions import Fraction as Q
from math import lcm,log
from sympy import primerange

N=300;c=moment_data(N+1,'mixed');D=[1]
for j in range(1,N+1):D.append(lcm(D[-1],c[j].denominator))
# m_j = C(t^(j+1))+C(t^j); c_0=0.
m=[c[j+1]+c[j] for j in range(N+1)]
checks=0
for p in primerange(13,2*N+2):
 h=(p-1)//2
 f=boundary(p,N//h+1)
 for n in range(1,N+1):
  K=(n-1)//h
  V=val(D[n],p)
  assert V<=K
  assert p*V>=(p-2)*K,(p,n,V,K)
  checks+=1
 # rational control nu'=(1+t)nu, theta'-1=m0.
 # leading boundary data for c'_hk match c_(hk+1).
 for k in range(1,N//h+1):
  j=h*k;cp=m[j]-(-1)**j*m[0]
  assert rat_mod(cp*p**k,p)==predict(p,j,f)
print(f'All {checks} exact local denominator inequalities checked; rational-control boundary checks passed.')
print('N  log(D_N)     2NlogN      ratio       (log D_N-2NlogN)/N')
for n in (10,20,40,80,120,200,300):
 L=log(D[n]);T=2*n*log(n)
 print(f'{n:3d} {L:11.3f} {T:11.3f} {L/T:11.6f} {(L-T)/n:13.6f}')
