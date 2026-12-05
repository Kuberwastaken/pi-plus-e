# Search S-G: the Stokes-coefficient criterion in testable form.  For an E-function with exponents rho in {0, +-1, +-i}
# at infinity, "all asymptotic coefficients at 1 lie in Qbar + Qbar*pi, not all algebraic" forces its value M at 1 into
# span_Q{1, e, 1/e, cos 1, sin 1} (x) {1, pi}.  Such an M (outside the pi-free span) would refute H, hence prove pi + e
# irrational.  Scan hypergeometric E-values with small rational parameters by PSLQ.
import mpmath as mp, itertools, sys
from flint import fmpz_mat
from fractions import Fraction as Fr
mp.mp.dps=135
SC=mp.mpf(10)**120
base=[("1",mp.mpf(1)),("e",mp.e),("1/e",1/mp.e),("cos1",mp.cos(1)),("sin1",mp.sin(1))]
basis=base+[("pi*"+n,mp.pi*v) for n,v in base]
names=[n for n,_ in basis]+["M"]
def params(maxden,lo,hi):
    s=set()
    for q in range(1,maxden+1):
        for p in range(int(lo*q),int(hi*q)+1):
            f=Fr(p,q)
            if lo<=f<=hi: s.add(f)
    return sorted(s)
A=params(6,Fr(1,6),Fr(2)); B=[b for b in params(6,Fr(1,6),Fr(3))]
cands=[]
for a in A:
    for b in B:
        if a==b: continue
        for z in (1,-1): cands.append((f"1F1({a};{b};{z})",lambda a=a,b=b,z=z: mp.hyp1f1(mp.mpf(a.numerator)/a.denominator,mp.mpf(b.numerator)/b.denominator,z)))
for b in params(8,Fr(1,8),Fr(3)):
    for z,zn in ((mp.mpf(1)/4,"1/4"),(-mp.mpf(1)/4,"-1/4")):
        cands.append((f"0F1(;{b};{zn})",lambda b=b,z=z: mp.hyp0f1(mp.mpf(b.numerator)/b.denominator,z)))
P4=params(4,Fr(1,4),Fr(2))
for a in P4:
    for b1,b2 in itertools.combinations_with_replacement(P4,2):
        if a in (b1,b2): continue
        for z,zn in ((mp.mpf(1)/4,"1/4"),(-mp.mpf(1)/4,"-1/4")):
            cands.append((f"1F2({a};{b1},{b2};{zn})",lambda a=a,b1=b1,b2=b2,z=z: mp.hyper([mp.mpf(a.numerator)/a.denominator],[mp.mpf(b1.numerator)/b1.denominator,mp.mpf(b2.numerator)/b2.denominator],z)))
P3=params(3,Fr(1,3),Fr(2))
for a1,a2 in itertools.combinations_with_replacement(P3,2):
    for b1,b2 in itertools.combinations_with_replacement(P3,2):
        if {a1,a2}&{b1,b2}: continue
        for z in (1,-1):
            cands.append((f"2F2({a1},{a2};{b1},{b2};{z})",lambda a1=a1,a2=a2,b1=b1,b2=b2,z=z: mp.hyper([mp.mpf(x.numerator)/x.denominator for x in (a1,a2)],[mp.mpf(x.numerator)/x.denominator for x in (b1,b2)],z)))
print(len(cands),"E-values to test against",names[:-1],flush=True)
PART=int(sys.argv[1]) if len(sys.argv)>1 else 0; NP=int(sys.argv[2]) if len(sys.argv)>2 else 1
nfree=0; nelem=0; npi=0; nfail=0
for i,(name,f) in enumerate(cands):
    if i%NP!=PART: continue
    try:
        M=f()
    except Exception:
        nfail+=1; continue
    vals=[v for _,v in basis]+[M]
    rows=[[1 if j==i else 0 for j in range(11)]+[int(mp.nint(vals[i]*SC))] for i in range(11)]
    Bm=fmpz_mat(rows).lll(); rel=None
    for i in range(11):
        v=[int(Bm[i,j]) for j in range(11)]
        if max(abs(c) for c in v)<10**7 and abs(mp.fsum(c*x for c,x in zip(v,vals)))<mp.mpf(10)**(-115):
            rel=v; break
    if rel is None or rel[-1]==0: nfree+=1; continue
    haspi=any(rel[5:10])
    if haspi:
        npi+=1; print("PI-HIT",name,dict((n,c) for n,c in zip(names,rel) if c),flush=True)
    else:
        nelem+=1
        if True: print("elementary control:",name,dict((n,c) for n,c in zip(names,rel) if c),flush=True)
print(f"part {PART}/{NP}: evaluation failures {nfail}; no relation {nfree}, elementary (pi-free) relations {nelem}, relations involving pi {npi}")
