# Height frontier for a POLYNOMIAL relation P(pi, e) = 0 of total degree <= d with integer coefficients.
# Arb balls + LLL + exact Gram-Schmidt certificate (not Lean).  usage: algfront.py degree digits
# Lattice rows: (unit vector, M_i) for each non-constant monomial m_i, and (0,...,0,X) for the constant,
# with M_i an integer, |X m_i - M_i| <= E (certified).  A relation with |coeffs| <= H is a nonzero lattice
# vector of squared norm <= n H^2 + (n H E)^2.  Every nonzero lattice vector has norm >= min_i |b_i^*|
# for ANY basis b_i, and |b_i^*|^2 = det(G_i)/det(G_{i-1}) is computed exactly.
import sys, time
sys.set_int_max_str_digits(0)
from flint import arb, ctx, fmpz_mat, fmpz
from fractions import Fraction as Fr
d=int(sys.argv[1]); D=int(sys.argv[2]); ctx.dps=D+60; t0=time.time()
P=arb.pi(); E_=arb(1).exp()
monos=[(i,j) for i in range(d+1) for j in range(d+1-i) if (i,j)!=(0,0)]
n=len(monos); X=10**D
Ms=[]; Emax=Fr(0)
for (i,j) in monos:
    v=(P**i)*(E_**j)*X
    mm,me=v.mid().man_exp(); mm,me=int(mm),int(me)
    M=(mm<<me) if me>=0 else (mm>>(-me))
    rm,re_=v.rad().man_exp(); rm,re_=int(rm),int(re_)
    rad=Fr(rm<<re_,1) if re_>=0 else Fr(rm,1<<(-re_))
    Emax=max(Emax,rad+1)          # floor error < 1, plus ball radius
    Ms.append(M)
assert Emax<=2, float(Emax)
rows=[[1 if k==i else 0 for k in range(n)]+[Ms[i]] for i in range(n)]+[[0]*n+[X]]
B=fmpz_mat(rows).lll()
t1=time.time()
N=n+1
G=B*B.transpose()
dets=[fmpz(1)]
for k in range(1,N+1):
    sub=fmpz_mat([[G[a,b] for b in range(k)] for a in range(k)])
    dets.append(sub.det())
minsq=min(Fr(int(dets[k]),int(dets[k-1])) for k in range(1,N+1))
# need n H^2 + (2 n H)^2 < minsq   i.e. H^2 < minsq/(n+4n^2)
bound=minsq/(n+4*n*n)
num,den=bound.numerator,bound.denominator
k=max(0,((num.bit_length()-den.bit_length())*30103//200000)-3)
assert Fr(10**(2*k))<bound
while Fr(10**(2*(k+1)))<bound: k+=1
print(f"degree<={d}, {n} monomials, {D} digits: no polynomial relation P(pi,e)=0 with all |coefficients| <= 10^{k}   (LLL {t1-t0:.0f}s, total {time.time()-t0:.0f}s)",flush=True)
