"""Exact primitive linear forms from positive Hankel minors, incl. Frobenius gap indices."""
from local import moment_data
from fractions import Fraction as Q
from math import gcd,lcm,log10
import mpmath as mp

def det(M):
 M=[row[:] for row in M];a=Q(1);n=len(M)
 for i in range(n):
  k=next((k for k in range(i,n) if M[k][i]),None)
  if k is None:return Q(0)
  if k!=i:M[i],M[k]=M[k],M[i];a=-a
  p=M[i][i];a*=p
  for j in range(i+1,n):
   u=M[j][i]/p
   for k in range(i+1,n): M[j][k]-=u*M[i][k]
   M[j][i]=0
 return a

def form(c,inds,shift=0):
 A=[[c[i+j+shift] for j in inds] for i in inds]
 B=[[c[i+j+shift]+(-1)**(i+j+shift) for j in inds] for i in inds]
 a=det(A);b=det(B)-a
 d=lcm(a.denominator,b.denominator);a=int(a*d);b=int(b*d);g=gcd(a,b)
 assert g
 return a//g,b//g

def test(c,label,inds,shift=0):
 a,b=form(c,inds,shift)
 mp.mp.dps=max(100, len(str(abs(a)))+len(str(abs(b)))+100)
 v=a+b*(mp.e+mp.pi-1)
 # Strict positivity is proved for the original determinant; primitive scale positive.
 assert v>0
 print(f'{label:18} k={len(inds):2} maxidx={max(inds):3} shift={shift:3} log10|form|={float(mp.log10(v)):11.3f} log10|q|={log10(abs(b)) if b else float("-inf"):11.3f}',flush=True)

if __name__=='__main__':
 c=moment_data(220,'mixed')
 for k in (2,3,4,5,6,8,10):
  for step in (1,2,3,5):test(c,f'step {step}',[step*j for j in range(k)])
  for shift in (4,12,30):test(c,'shifted',list(range(k)),shift)
 # p=5 boundary gap k=9*5^a..10*5^a-1; moments c_j have j=2k+1.
 # Odd shift 91 places the 3x3 and 5x5 minors in/near the a=1 gap.
 for k in (2,3,4,5):test(c,'p5 gap',list(range(k)),91)
