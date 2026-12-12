"""Rigorous rational enclosures for the actual selected positive forms."""
from fractions import Fraction as Q
from math import factorial
import json
from decimal import Decimal, localcontext
N=100
e0=sum((Q(1,factorial(k)) for k in range(N+1)),Q(0))
e1=e0+Q(N+2,(N+1)*factorial(N+1))
def atan(x,n):
 s=sum(((-1)**k*x**(2*k+1)/Q(2*k+1) for k in range(n+1)),Q(0))
 t=(-1)**(n+1)*x**(2*n+3)/Q(2*n+3)
 return min(s,s+t),max(s,s+t)
a,b=atan(Q(1,5),100);c,d=atan(Q(1,239),100)
lo=e0+16*a-4*d-1;hi=e1+16*b-4*c-1
scale=10**10
for r in json.load(open('carry-certificates.json')):
 q,c=r['q'],r['c'];L,U=sorted((q*lo+c,q*hi+c));assert L>0
 lower=(L.numerator*scale)//L.denominator
 upper=-((-U.numerator*scale)//U.denominator)
 with localcontext() as ctx:
  ctx.prec=30
  print(r['mode'], 'certified interval:',str(Decimal(lower)/scale),str(Decimal(upper)/scale))
