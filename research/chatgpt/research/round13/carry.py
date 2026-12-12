"""A deterministic mixed-radix positive-polynomial congruence construction.
No real constant, LLL, or numerical relation search used to choose coefficients.
The reported scores use the positive integral's explicit uniform upper bound.
"""
from local import moment_data
from fractions import Fraction as Q
from math import comb,lcm,log10
import json

def setup(c,N,mode):
 gamma=[Q(0)]; q=[0]; norms=[Q(0)]; D=[1]
 for j in range(1,N+1):
  a=j if mode=='monomial' else max(1,(4*j)//5)
  b=j-a
  gamma.append(sum((comb(b,k)*(-4)**k*c[a+k] for k in range(b+1)),Q(0)))
  q.append((-1)**a*5**b)
  norms.append(Q(a,4*j)**a*Q(b,j)**b if b else Q(1,4)**j)
  D.append(lcm(D[-1],gamma[-1].denominator))
 return gamma,q,norms,D

def run(c,N,mode):
 g,q,w,D=setup(c,N,mode)
 d=[1]+[D[j]//D[j-1] for j in range(1,N+1)]
 f=[float(x) for x in w]
 best=None;blocks=[]
 for n in range(2,N+1):
  lam={n:d[n]};x=lam[n]*g[n];S=lam[n]*f[n]
  for j in range(n-1,0,-1):
   assert D[j]%x.denominator==0
   # Stop before adding degree j: clear only the residual denominator.
   score=log10(x.denominator)+log10(S)+log10(16/3)
   if best is None or score<best[0]:best=(score,n,j,lam.copy(),x.denominator)
   if j in (4,8,16,32,64,96,128) and n in (32,64,96,128,160,200):
    blocks.append((n,j,log10(x.denominator),log10(S),score))
   if d[j]>1:
    t=int(x*D[j]); a=int(g[j]*D[j]);k=(-t*pow(a,-1,d[j]))%d[j]
    if k:lam[j]=k;x+=k*g[j];S+=k*f[j]
  assert x.denominator==1
  score=log10(S)+log10(16/3)
  if score<best[0]:best=(score,n,0,lam.copy(),1)
 score,n,m,lam,den=best
 C=sum((den*k*g[j] for j,k in lam.items()),Q(0));assert C.denominator==1
 U=Q(16,3)*sum((den*k*w[j] for j,k in lam.items()),Q(0));assert U>0
 logU=log10(U.numerator)-log10(U.denominator)
 Qcoef=sum(den*k*q[j] for j,k in lam.items())
 print(f'{mode}: N<= {N}; best degree={n}, cutoff={m}, residual denominator={den}, log10 certified upper bound={logU:.8f}, q={Qcoef}, c={C}')
 print('  weights before clearing:',lam)
 print('  selected residual diagnostics (N, cutoff, log10 denom, log10 unscaled norm, log10 bound):')
 for b in blocks[-15:]:print('  ',b)
 return {'mode':mode,'degree':n,'cutoff':m,'scale':den,'weights':lam,'q':Qcoef,'c':int(C),'bound_numerator':str(U.numerator),'bound_denominator':str(U.denominator)}

if __name__=='__main__':
 N=200;c=moment_data(N,'mixed')
 result=[run(c,N,mode) for mode in ('monomial','bernstein')]
 with open('carry-certificates.json','w') as f:json.dump(result,f,indent=2)
