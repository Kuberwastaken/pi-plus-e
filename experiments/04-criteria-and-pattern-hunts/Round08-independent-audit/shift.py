# Crack test: "N good for pi, N+1 good for e" (Lean: R8.irrational_pi_add_e_of_shift).
# Under H (pi+e=a/b):  ||N pi|| + ||(N+1) e|| >= ||b e||/b > 0 for every N.
# Find N by CVP-embedding (LLL); each hit excludes every b with ||b e||/b > err1+err2 (a ladder rung, nothing more).
import mpmath as mp
from flint import fmpz_mat
mp.mp.dps=700
PI=mp.pi; E=mp.e
def nint(x): return int(mp.nint(x))
print(" k   digits(N)   ||N pi||     ||(N+1) e||   N*max(err)^2")
for k in [8,16,32,64,128,256,512]:
    S=2**(3*k); Mbig=2**(2*k)
    rows=[[nint(S*PI), nint(S*E), 1, 0],[S,0,0,0],[0,S,0,0],[0,nint(S*E),0,Mbig]]
    M=fmpz_mat(rows).lll()
    ok=False
    for i in range(4):
        v=[int(M[i,j]) for j in range(4)]
        if abs(v[3])==Mbig:
            N=v[2]*(1 if v[3]>0 else -1)
            if N<=0: continue
            e1=abs(N*PI-mp.nint(N*PI)); e2=abs((N+1)*E-mp.nint((N+1)*E)); err=max(e1,e2)
            print(f" {k:3d}  {len(str(N)):5d}    {float(e1):.3e}   {float(e2):.3e}   {float(N*err**2):.3f}"); ok=True
    if not ok: print(k," no positive-N embedding vector in reduced basis")
