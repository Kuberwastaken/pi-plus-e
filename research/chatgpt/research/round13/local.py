from fractions import Fraction as Q
from math import factorial,lcm,log
from sympy import primerange

def divseries(a,b,N):
 c=[]
 for k in range(N): c.append((a[k]-sum((b[j]*c[k-j] for j in range(1,k+1)),Q(0)))/b[0])
 return c

def moment_data(N,case):
 C=[Q(1,2**(2*k)*factorial(2*k)) for k in range(N)]
 U=[Q(1,2**(2*k+1)*factorial(2*k+1)) for k in range(N)]
 E=divseries([2*x for x in U],[a-b for a,b in zip(C,U)],N)
 G=[4*Q((-1)**k,2*k+1)*(Q(1,2**(2*k+1))+Q(1,3**(2*k+1))) for k in range(N)]
 S={'mixed':[a+b for a,b in zip(E,G)],'e':E,'pi':G}[case]
 c=[Q(0)];a=Q(0)
 for j,s in enumerate(S,1):a+=s;c.append((-1)**(j-1)*a)
 return c

def val(x,p):
 if x==0:return 10**9
 k=0
 while x%p==0:x//=p;k+=1
 return k

def local_smith(A,p,k):
 q=p**k;B=[[x%q for x in row] for row in A];d=len(B);out=[]
 for i in range(d):
  v,r,s=min((val(B[r][s],p),r,s) for r in range(i,d) for s in range(i,d))
  if v>=k:out.extend([k]*(d-i));break
  B[i],B[r]=B[r],B[i]
  for row in B:row[i],row[s]=row[s],row[i]
  pv=p**v; qq=q//pv; inv=pow(B[i][i]//pv,-1,qq)
  for r in range(i+1,d):
   t=(B[r][i]//pv)*inv%qq
   for s in range(i+1,d): B[r][s]=(B[r][s]-t*B[i][s])%q
   B[r][i]=0
  out.append(v)
 assert len(out)==d
 return out

def run(n,case):
 c=moment_data(2*n,case);d=n+1;B=[[c[i+j] for j in range(d)] for i in range(d)];M=lcm(*(x.denominator for row in B for x in row)); A=[[int(x*M) for x in row] for row in B];
 lower=upper=0; details=[]; remainder=M
 for p in primerange(2,4*n+2):
  k=val(M,p)
  if not k:continue
  remainder//=p**k
  a=local_smith(A,p,k);defects=[k-v for v in a]
  lb=sum(defects)*log(p)/2;ub=sum((v+1)//2 for v in defects)*log(p)
  lower+=lb;upper+=ub;details.append((p,k,lb))
 assert remainder==1
 cheb=sum((4*j-1)*log(2) for j in range(1,d))-d*log(d)
 print(f'{case:5} n={n:2} log index >= {lower:9.2f}  polarization-adjusted >= {lower-0.5*d*log(2):9.2f}  sufficient <= {upper:9.2f} Cheb budget {cheb:9.2f}  ratio {lower/cheb:.3f}',flush=True)
 return details
if __name__=='__main__':
 for n in [4,8,12,16,24,32,48]:
  for case in ['e','pi','mixed']:run(n,case)
