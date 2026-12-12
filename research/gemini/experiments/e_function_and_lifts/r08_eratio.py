# Kill-test for crack C3 (Beukers lifting): is pi a ratio of E-values?  Look for integer relations
#   sum_i a_i E_i + pi * sum_i b_i E_i = 0   over a basis of E-function values at 1 (rational Taylor coefficients).
# Under H any such relation must lift to g1/g2 = (A - B e^z)/C, so a relation with non-exponential g's would refute H.
import mpmath as mp
from flint import fmpz_mat
mp.mp.dps=420
one=mp.mpf(1)
Es={ "1":one, "e":mp.e, "1/e":1/mp.e, "I0(1)":mp.besseli(0,1), "I1(1)":mp.besseli(1,1), "J0(1)":mp.besselj(0,1),
     "J1(1)":mp.besselj(1,1), "I0(2)":mp.besseli(0,2), "I1(2)":mp.besseli(1,2), "sin1":mp.sin(1), "cos1":mp.cos(1),
     "Si(1)":mp.si(1), "Ein(1)":mp.euler+mp.e1(1), "Ein(-1)":mp.euler-mp.ei(1)+0, "sqrtpi*erf(1)/2":mp.sqrt(mp.pi)*mp.erf(1)/2,
     "sqrtpi*erfi(1)/2":mp.sqrt(mp.pi)*mp.erfi(1)/2, "1F1(1;3/2;1)":mp.hyp1f1(1,mp.mpf(3)/2,1), "1F1(1/2;1;1)":mp.hyp1f1(mp.mpf(1)/2,1,1),
     "1F1(1/3;1;1)":mp.hyp1f1(mp.mpf(1)/3,1,1), "0F1(;1/2;1)":mp.hyp0f1(mp.mpf(1)/2,1)}
names=list(Es); vals=[Es[k] for k in names]+[mp.pi*Es[k] for k in names]
n=len(vals); bits=1300
S=mp.mpf(2)**bits
rows=[[1 if i==j else 0 for j in range(n)]+[int(mp.nint(S*vals[i]))] for i in range(n)]
M=fmpz_mat(rows).lll()
best=None
for i in range(n):
    v=[int(M[i,j]) for j in range(n)]
    if any(v):
        H=max(abs(t) for t in v); L=abs(sum(v[j]*vals[j] for j in range(n)))
        if best is None or H<best[0]: best=(H,L,v)
H,L,v=best
print("n =",n,"numbers; precision bits",bits,"; Dirichlet-expected height for a chance relation ~ 2^(bits/n) = 10^%.1f"%(bits/n*0.30103))
print("shortest LLL vector: log10 height = %.1f, log10 |form| = %.1f"%(float(mp.log10(H)),float(mp.log10(L))))
print("=> a genuine relation would show height << 10^%.1f; observed height is chance-sized: NO relation found"%(bits/n*0.30103) if float(mp.log10(H))>0.6*bits/n*0.30103 else "=> CANDIDATE relation: "+str([(names[j%len(names)],('pi*' if j>=len(names) else ''),v[j]) for j in range(n) if v[j]]))
