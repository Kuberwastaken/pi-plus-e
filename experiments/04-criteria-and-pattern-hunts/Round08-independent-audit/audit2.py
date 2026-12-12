# Exact b-free factorial form of H:  pi+e = a/b  <=>  for all m >= b: frac(m! pi) = 1 - delta_m,
# delta_m = frac(m! e) in (1/(m+1), 1/m).  So irrationality <= "frac(m! pi) outside W_m=(1-1/m, 1-1/(m+1)) i.o."
# (Lean: R8.irrational_pi_add_e_of_factorial_sharp).  |W_m| = 1/(m(m+1)): sum converges, so a random real
# hits W_m only finitely often.  Count hits for pi up to M.
import mpmath as mp
M=3000
mp.mp.dps=int(M*mp.log10(M))+200
pi=mp.pi; e=mp.e
f=mp.frac(pi); fe=mp.frac(e); hits=[]; stat=[]
fact=1
for m in range(2,M+1):
    f=mp.frac(f*m); fe=mp.frac(fe*m)      # frac(m! pi), frac(m! e)
    assert mp.mpf(1)/(m+1) < fe < mp.mpf(1)/m
    if 1-mp.mpf(1)/m < f < 1-mp.mpf(1)/(m+1): hits.append(m)
    stat.append(float(m*(1-f)))            # H would force this -> 1
print("m in [2,%d] with frac(m! pi) in W_m:"%M, hits, " (expected for random: sum 1/(m(m+1)) ~ 0.5)")
print("m*(1-frac(m! pi)) for m=2990..3000 (H forces -> 1):",[round(x,1) for x in stat[-11:]])
# digits: H <=> factorial-base digits c_n(pi) = n-2 eventually
c=[];x=mp.frac(pi)
for n in range(2,M+1):
    x=x*n; d=int(mp.floor(x)); x-=d; c.append((n,d))
eq=[n for n,d in c if d==n-2]
print("n<=%d with factorial digit c_n(pi)=n-2: %d (random expectation ~ ln(M) = %.1f); last few:"%(M,len(eq),float(mp.log(M))),eq[-5:])
