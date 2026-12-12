# Search S-G2: wider Stokes-criterion scan.  M runs over hypergeometric E-function values with exponents in {0,+-1,+-i};
# test M in span_Q {1, e, 1/e, cos 1, sin 1} (x) {1, pi, sqrt(pi)}.  A relation with a non-zero pi- or sqrt(pi)-part and
# M-coefficient != 0 would refute H (pi + e rational) through the Fischler-Rivoal asymptotic-expansion morphism.
import mpmath as mp, itertools, sys
from fractions import Fraction as Fr
from flint import fmpz_mat
mp.mp.dps=230; SC=mp.mpf(10)**200
base=[("1",mp.mpf(1)),("e",mp.e),("1/e",1/mp.e),("cos1",mp.cos(1)),("sin1",mp.sin(1))]
basis=base+[("pi*"+n,mp.pi*v) for n,v in base]+[("sqrt(pi)*"+n,mp.sqrt(mp.pi)*v) for n,v in base]
names=[n for n,_ in basis]+["M"]; NB=len(basis)
def params(maxden,lo,hi):
    s=set()
    for q in range(1,maxden+1):
        for p in range(1,int(hi*q)+1):
            f=Fr(p,q)
            if lo<=f<=hi: s.add(f)
    return sorted(s)
m=lambda f: mp.mpf(f.numerator)/f.denominator
def gen():
    A=params(8,Fr(1,8),Fr(2)); B=params(8,Fr(1,8),Fr(3))
    for a in A:
        for b in B:
            if a==b: continue
            for z in (1,-1): yield f"1F1({a};{b};{z})",([m(a)],[m(b)],z)
    for b in params(12,Fr(1,12),Fr(3)):
        for z,zn in ((mp.mpf(1)/4,"1/4"),(-mp.mpf(1)/4,"-1/4")): yield f"0F1(;{b};{zn})",([],[m(b)],z)
    P=params(6,Fr(1,6),Fr(2))
    for a in P:
        for b1,b2 in itertools.combinations_with_replacement(P,2):
            if a in (b1,b2): continue
            for z,zn in ((mp.mpf(1)/4,"1/4"),(-mp.mpf(1)/4,"-1/4")): yield f"1F2({a};{b1},{b2};{zn})",([m(a)],[m(b1),m(b2)],z)
    P4=params(4,Fr(1,4),Fr(2))
    for a1,a2 in itertools.combinations_with_replacement(P4,2):
        for b1,b2 in itertools.combinations_with_replacement(P4,2):
            if {a1,a2}&{b1,b2}: continue
            for z in (1,-1): yield f"2F2({a1},{a2};{b1},{b2};{z})",([m(a1),m(a2)],[m(b1),m(b2)],z)
    P3=params(3,Fr(1,3),Fr(2))
    for a1,a2 in itertools.combinations_with_replacement(P3,2):
        for b1,b2,b3 in itertools.combinations_with_replacement(P3,3):
            if {a1,a2}&{b1,b2,b3}: continue
            for z,zn in ((mp.mpf(1)/4,"1/4"),(-mp.mpf(1)/4,"-1/4")): yield f"2F3({a1},{a2};{b1},{b2},{b3};{zn})",([m(a1),m(a2)],[m(b1),m(b2),m(b3)],z)
PART=int(sys.argv[1]); NP=int(sys.argv[2])
n=nfree=nelem=nnew=nfail=0
vb=[v for _,v in basis]
for i,(name,(aa,bb,z)) in enumerate(gen()):
    if i%NP!=PART: continue
    n+=1
    try: M=mp.hyper(aa,bb,z)
    except Exception: nfail+=1; continue
    vals=vb+[M]
    rows=[[1 if j==k else 0 for j in range(NB+1)]+[int(mp.nint(vals[k]*SC))] for k in range(NB+1)]
    Bm=fmpz_mat(rows).lll(); rel=None
    for k in range(NB+1):
        v=[int(Bm[k,j]) for j in range(NB+1)]
        if v[-1]!=0 and max(abs(c) for c in v)<10**8 and abs(mp.fsum(c*x for c,x in zip(v,vals)))<mp.mpf(10)**(-190):
            rel=v; break
    if rel is None: nfree+=1; continue
    d=dict((nm,c) for nm,c in zip(names,rel) if c)
    if any(rel[5:15]): nnew+=1; print("PI-HIT",name,d,flush=True)
    else: nelem+=1
print(f"part {PART}/{NP}: tested {n}, failures {nfail}, no relation {nfree}, pi-free relations {nelem}, relations with pi or sqrt(pi) {nnew}",flush=True)
