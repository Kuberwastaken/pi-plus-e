# Pattern hunt on the TRUE best integer forms a + b e + c pi (exponent ~2).
import mpmath as mp, sys
from math import gcd, log
from flint import fmpz_mat
mp.mp.dps=1400
E=mp.e; PI=mp.pi
def best(xs,bits):
    S=mp.mpf(2)**bits
    n=len(xs)
    rows=[[1 if i==j else 0 for j in range(n)]+[int(mp.nint(S*xs[i]))] for i in range(n)]
    M=fmpz_mat(rows).lll()
    out=[]
    for i in range(n):
        v=[int(M[i,j]) for j in range(n)]
        out.append(v)
    return out
def run(name,xs,maxbits=2200,step=4):
    seen=[];last=None
    for bits in range(8,maxbits,step):
        v=best(xs,bits)[0]
        if v[0]<0 or (v[0]==0 and v[1]<0): v=[-t for t in v]
        if v!=last:
            seen.append(v); last=v
    return seen
forms=run("1,e,pi",[mp.mpf(1),E,PI])
print("distinct best forms for (1,e,pi):",len(forms))
etas=[]
for v in forms:
    H=max(abs(t) for t in v); L=abs(v[0]+v[1]*E+v[2]*PI)
    if H>10: etas.append(float(-mp.log(L)/mp.log(H)))
print("eta: min %.3f median %.3f max %.3f (last 20 mean %.3f)"%(min(etas),sorted(etas)[len(etas)//2],max(etas),sum(etas[-20:])/20))
# (i) growth: geometric (random) or super-geometric (structured, like e's CF)?
import statistics
hs=[log(max(abs(t) for t in v)+1) for v in forms]
d=[hs[i+1]-hs[i] for i in range(len(hs)-1)]
q=len(d)//4
print("mean log-height step by quarter:",[round(statistics.mean(d[i*q:(i+1)*q]),3) for i in range(4)])
# (ii) transition matrices between consecutive triples of best forms: entries small & patterned?
import itertools
from flint import fmpq_mat, fmpq
ent=[]
for i in range(3,len(forms)-1):
    A=fmpq_mat([[fmpq(x) for x in forms[i-2]],[fmpq(x) for x in forms[i-1]],[fmpq(x) for x in forms[i]]])
    try:
        sol=A.transpose().solve(fmpq_mat([[fmpq(x)] for x in forms[i+1]]))
        ent.append([sol[k,0] for k in range(3)])
    except Exception as ex:
        ent.append(None)
ints=[e_ for e_ in ent if e_ and all(x.q==1 for x in e_)]
print("4-term recurrences v_{i+1}=x v_i + y v_{i-1} + z v_{i-2}: %d of %d integral"%(len(ints),len(ent)))
top=[int(e_[2].p) for e_ in ints]
from collections import Counter
print("leading multiplier distribution (top 12):",Counter(top).most_common(12))
print("max leading multiplier in each quarter:",[max(abs(t) for t in top[i*len(top)//4:(i+1)*len(top)//4]) for i in range(4)])
print("first 60 leading multipliers:",top[:60])
# (iii) arithmetic structure of coefficients: smoothness vs random
def smooth_part(n,B=1000):
    n=abs(n); s=1
    if n==0: return 0
    for p in range(2,B):
        while n%p==0: n//=p; s*=p
    return s
r=[]
for v in forms[len(forms)//2:]:
    for t in v[1:]:
        if t: r.append(log(smooth_part(t)+1)/log(abs(t)+1))
print("mean fraction of log|coef| that is 1000-smooth (b and c): %.4f"%statistics.mean(r))
print("gcd(b,c) > 1 in %d of %d forms"%(sum(1 for v in forms if gcd(v[1],v[2])>1),len(forms)))
# (iv) control: same statistics for (1, e, e^2)  -- a triple with known Hermite structure
forms2=run("1,e,e2",[mp.mpf(1),E,E*E],maxbits=1200)
hs2=[log(max(abs(t) for t in v)+1) for v in forms2]; d2=[hs2[i+1]-hs2[i] for i in range(len(hs2)-1)]; q2=len(d2)//4
print("\ncontrol (1,e,e^2): %d forms; mean log-height step by quarter:"%len(forms2),[round(statistics.mean(d2[i*q2:(i+1)*q2]),3) for i in range(4)])
# (v) Jacobi-Perron digits
def jpa(x,y,N):
    out=[]
    for _ in range(N):
        a=int(mp.floor(y/x)) if x!=0 else 0
        b=int(mp.floor(1/x))
        out.append((int(mp.floor(y/x)),int(mp.floor(1/x))))
        x,y=y/x-mp.floor(y/x),1/x-mp.floor(1/x)
        if x==0: break
    return out
fr=lambda t:t-mp.floor(t)
print("\nJacobi-Perron digits (e-2, pi-3):",jpa(fr(E),fr(PI),40))
print("Jacobi-Perron digits (e-2, e^2-7) [control]:",jpa(fr(E),fr(E*E),40))
