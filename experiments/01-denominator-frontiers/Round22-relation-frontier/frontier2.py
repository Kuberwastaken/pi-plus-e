# Height frontier for ANY integer relation A*e + B*pi + C = 0 (Arb + LLL certificate, NOT Lean).
# Certificate as in Round 19: three integer triples (q,p,s), |det| = 1, with |q e - p|, |q pi - s| <= delta;
# then every relation with |A|,|B| <= H, 2*H*delta < 1, is trivial.
import sys, time
sys.set_int_max_str_digits(0)
from flint import arb, ctx, fmpz_mat, fmpz
from fractions import Fraction as Fr
D=int(sys.argv[1]); ctx.dps=D+40; t0=time.time()
def ball(x):
    mm,me=x.mid().man_exp(); rm,re_=x.rad().man_exp(); mm,me,rm,re_=int(mm),int(me),int(rm),int(re_)
    E=min(me,re_); return (mm<<(me-E)), (rm<<(re_-E)), -E      # mid, rad, shift: value = mid/2^shift
em,er,es=ball(arb(1).exp()); pm,pr,ps=ball(arb.pi())
X=10**(D-10)
M=fmpz_mat([[1,(X*em)>>es,(X*pm)>>ps],[0,X,0],[0,0,X]]).lll()
rows=[]
for i in range(3):
    q=int(M[i,0]); q=abs(q)
    p=(q*em+(1<<(es-1)))>>es; s=(q*pm+(1<<(ps-1)))>>ps
    rows.append((q,p,s))
import sympy as sp
det=sp.Matrix([[p,s,q] for q,p,s in rows]).det(); assert abs(det)==1, det
# certified error bounds: |q*e - p| <= |q*em - p*2^es|/2^es + q*er/2^es
def err(q,m,r,sh,p): return Fr(abs(q*m-(p<<sh))+q*r, 1<<sh)
delta=max(max(err(q,em,er,es,p),err(q,pm,pr,ps,s)) for q,p,s in rows)
k=0
k=max(0,(delta.denominator.bit_length()-delta.numerator.bit_length())*30103//100000-3)
assert Fr(1,4*10**k)>=delta
while Fr(1,4*10**(k+1))>=delta: k+=1
print(f"digits={D}: unimodular certificate with q ~ 10^{len(str(rows[0][0]))-1}; no relation A e + B pi + C = 0 with |A|,|B| <= 10^{k} ({time.time()-t0:.0f}s)")
