# Search S-B: is pi (or pi times an E-value) a Q-linear combination of E-function values and their pairwise products?
# By Beukers' lifting theorem, a non-trivial identity of this kind (with E-functions independent of e^z) would settle the
# irrationality of pi + e.  Conjecturally no such identity exists.  Method: exact lattice reduction at high precision;
# the relation lattice of S1 = {E-values, products}, of S2 = pi*{E-values}, and of S1 u S2 are compared by rank.
import sys, time, itertools
sys.set_int_max_str_digits(0)
import mpmath as mp
from flint import fmpz_mat
DPS=int(sys.argv[1]) if len(sys.argv)>1 else 1400
mp.mp.dps=DPS+60
q=lambda a,b: mp.mpf(a)/b
F=mp.hyper
lin=[("1",mp.mpf(1)),("e",mp.e),("1/e",1/mp.e),("sqrt(e)",mp.sqrt(mp.e)),("cos1",mp.cos(1)),("sin1",mp.sin(1))]
for b in [(1,1),(2,1),(1,3),(2,3),(4,3),(1,4),(3,4),(5,4)]:
    for z,zn in ((q(1,4),"1/4"),(q(-1,4),"-1/4")):
        lin.append((f"0F1(;{b[0]}/{b[1]};{zn})",F([],[q(*b)],z)))
for (a,b) in [((1,2),(3,2)),((1,1),(3,2)),((1,2),(1,1)),((1,3),(2,3)),((1,3),(4,3)),((1,4),(5,4)),((1,1),(4,3)),((1,1),(5,3)),((1,1),(5,4)),((2,3),(5,3)),((3,4),(7,4)),((1,4),(1,2))]:
    for z in (1,-1):
        lin.append((f"1F1({a[0]}/{a[1]};{b[0]}/{b[1]};{z})",F([q(*a)],[q(*b)],z)))
lin+= [("2F2(1,1;2,2;1)",F([1,1],[2,2],1)),("2F2(1,1;2,2;-1)",F([1,1],[2,2],-1)),
       ("Si(1)",mp.si(1)),("Cin(1)",mp.euler-mp.ci(1)),("1F2(1;3/2,3/2;-1/4)",F([1],[q(3,2),q(3,2)],q(-1,4))),
       ("1F2(1;3/2,3/2;1/4)",F([1],[q(3,2),q(3,2)],q(1,4))),("0F1(;2/3;1/9)",F([],[q(2,3)],q(1,9))),("0F1(;4/3;1/9)",F([],[q(4,3)],q(1,9))),
       ("0F2(;1,1;1)",F([],[1,1],1)),("0F2(;1/2,1/2;1)",F([],[q(1,2),q(1,2)],1)),("1F2(1/2;1,1;1)",F([q(1,2)],[1,1],1))]
core_names=["e","cos1","sin1","0F1(;1/1;1/4)","0F1(;1/1;-1/4)","0F1(;2/1;-1/4)","1F1(1/2;3/2;1)","1F1(1/2;3/2;-1)","1F1(1/3;4/3;-1)","1F1(1/4;5/4;-1)","Si(1)","2F2(1,1;2,2;-1)","1F1(1/2;1/1;1)"]
d=dict(lin); core=[(n,d[n]) for n in core_names]
prods=[(f"({a})*({b})",x*y) for (a,x),(b,y) in itertools.combinations_with_replacement(core,2)]
S1=lin+prods
S2=[("pi*"+n,mp.pi*x) for n,x in lin]
S3=[("pi^2*"+n,mp.pi**2*x) for n,x in lin[:6]]+[("sqrt(pi)*"+n,mp.sqrt(mp.pi)*x) for n,x in lin[:6]]
def relations(S,label):
    n=len(S); X=mp.mpf(10)**DPS
    rows=[[1 if j==i else 0 for j in range(n)]+[int(mp.nint(S[i][1]*X))] for i in range(n)]
    t=time.time(); B=fmpz_mat(rows).lll()
    rel=[]
    for i in range(n):
        v=[int(B[i,j]) for j in range(n)]
        res=mp.fsum(c*S[j][1] for j,c in enumerate(v) if c)
        size=max(abs(c) for c in v)
        if abs(res)<mp.mpf(10)**(-(DPS+25)): rel.append(v)
    print(f"[{label}] {n} numbers, {DPS} digits: {len(rel)} relations (LLL {time.time()-t:.0f}s); smallest non-relation vector has coefficients ~10^{min((len(str(max(abs(int(B[i,j])) for j in range(n)))) for i in range(len(rel),n)),default=0)}",flush=True)
    return rel
t0=time.time()
print(len(lin),"E-values,",len(prods),"products; computing took %.0fs"%(time.time()-t0),flush=True)
r1=relations(S1,"S1 = E-values and products")
r2=relations(S2,"S2 = pi * E-values")
r12=relations(S1+S2,"S1 u S2")
print("rank(S1 u S2) - rank(S1) - rank(S2) =",len(r12)-len(r1)-len(r2),"   (non-zero would be a discovery)")
allS=S1+S2
for v in r12:
    s1=any(v[:len(S1)]); s2=any(v[len(S1):])
    if s1 and s2: print("MIXED basis vector:",[(allS[j][0],c) for j,c in enumerate(v) if c][:12])
r3=relations(lin+S2+S3,"E-values u pi*E u pi^2*E u sqrt(pi)*E")
r3a=relations(lin,"E-values only")
print("extra relations involving pi, pi^2, sqrt(pi):",len(r3)-len(r3a)-len(r2)-0)
print("sample trivial relations in S1:")
for v in r1[:6]: print("   ",[(S1[j][0],c) for j,c in enumerate(v) if c])
