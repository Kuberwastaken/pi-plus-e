# Neon direction 3: wider search for  A(xi) + pi * B(xi) = 0  with A,B integer linear forms in E-function values.
# Step 1 removes Q-linear dependencies among the E-values themselves, step 2 searches the mixed relation.
import mpmath as mp
from flint import fmpz_mat
BITS=5200; mp.mp.prec=BITS+200
f=mp.mpf; h11=mp.hyp1f1; h01=mp.hyp0f1
def series(term,K=900): return mp.nsum(term,[0,mp.inf]) if False else sum(term(k) for k in range(K))
Ein=lambda x: sum((-1)**(k+1)*f(x)**k/(k*mp.factorial(k)) for k in range(1,700))
Si =lambda x: sum((-1)**k*f(x)**(2*k+1)/((2*k+1)*mp.factorial(2*k+1)) for k in range(500))
Shi=lambda x: sum(f(x)**(2*k+1)/((2*k+1)*mp.factorial(2*k+1)) for k in range(500))
Str=lambda x: sum(f(x)**(2*k+1)/mp.fac2(2*k+1)**2 for k in range(500))          # (pi/2) L_0(x), rational coeffs
EinC=lambda z: sum((-1)**(k+1)*z**k/(k*mp.factorial(k)) for k in range(1,700))
e=mp.e
vals={
 '1':f(1),'e':e,'e^2':e**2,'e^(1/2)':mp.sqrt(e),'e^(1/3)':e**(f(1)/3),'1/e':1/e,
 'cos1':mp.cos(1),'sin1':mp.sin(1),'cos2':mp.cos(2),'sin2':mp.sin(2),'cos(1/2)':mp.cos(f(1)/2),'sin(1/2)':mp.sin(f(1)/2),
 'J0(1)':mp.besselj(0,1),'J1(1)':mp.besselj(1,1),'J0(2)':mp.besselj(0,2),'J1(2)':mp.besselj(1,2),
 'I0(1)':mp.besseli(0,1),'I1(1)':mp.besseli(1,1),'I0(2)':mp.besseli(0,2),'I1(2)':mp.besseli(1,2),
 'Si(1)':Si(1),'Si(2)':Si(2),'Shi(1)':Shi(1),'Ein(1)':Ein(1),'Ein(-1)':Ein(-1),'Ein(2)':Ein(2),
 'ReEin(i)':mp.re(EinC(mp.mpc(0,1))),'ReEin(1+i)':mp.re(EinC(mp.mpc(1,1))),'ImEin(1+i)':mp.im(EinC(mp.mpc(1,1))),
 '1F1(1/2;3/2;-1)':h11(f(1)/2,f(3)/2,-1),'1F1(1/2;3/2;1)':h11(f(1)/2,f(3)/2,1),'1F1(1/2;1;1)':h11(f(1)/2,1,1),
 '1F1(1/3;2/3;1)':h11(f(1)/3,f(2)/3,1),'1F1(1/3;4/3;1)':h11(f(1)/3,f(4)/3,1),'1F1(1/4;5/4;-1)':h11(f(1)/4,f(5)/4,-1),
 '1F1(1/4;1/2;1)':h11(f(1)/4,f(1)/2,1),'1F1(1/6;1/3;1)':h11(f(1)/6,f(1)/3,1),'1F1(2/3;1/3;-1)':h11(f(2)/3,f(1)/3,-1),
 '0F1(1/3;1)':h01(f(1)/3,1),'0F1(2/3;1)':h01(f(2)/3,1),'0F1(4/3;1)':h01(f(4)/3,1),'0F1(1/4;1)':h01(f(1)/4,1),'0F1(3/4;1)':h01(f(3)/4,1),
 'Struve(1)':Str(1),'Struve(2)':Str(2),
 'e*J0(1)':e*mp.besselj(0,1),'e*I0(1)':e*mp.besseli(0,1),'e*Si(1)':e*Si(1),'J0(1)^2':mp.besselj(0,1)**2,'J0(1)I0(1)':mp.besselj(0,1)*mp.besseli(0,1),
 'e*1F1(1/2;3/2;-1)':e*h11(f(1)/2,f(3)/2,-1),'e*Struve(1)':e*Str(1),'I0(1)*Struve(1)':mp.besseli(0,1)*Str(1),
}
names=list(vals); xs=[vals[n] for n in names]
def lll_rel(xs,bits):
    n=len(xs); S=mp.mpf(2)**bits
    M=fmpz_mat([[1 if i==j else 0 for j in range(n)]+[int(mp.nint(S*xs[i]))] for i in range(n)]).lll()
    rows=[[int(M[i,j]) for j in range(n+1)] for i in range(n)]
    rows.sort(key=lambda r:max(abs(t) for t in r[:n]))
    return rows
# step 1: purge linear dependencies among the E-values
while True:
    n=len(xs); r=lll_rel(xs,BITS)[0]; Hh=max(abs(t) for t in r[:n])
    chance=2**(BITS/n)
    if Hh < chance**0.25:
        idx=max(range(n),key=lambda i:abs(r[i]) if r[i] else -1)
        print("dependency (height %d): "%Hh," ".join("%+d*%s"%(r[i],names[i]) for i in range(n) if r[i]),"-> drop",names[idx])
        del xs[idx]; del names[idx]
    else: break
n=len(xs); print("independent E-values kept:",n)
# step 2: mixed relation  sum a_i xi_i + pi * sum b_i xi_i = 0
ys=xs+[mp.pi*x for x in xs]
rows=lll_rel(ys,BITS); r=rows[0]; Hh=max(abs(t) for t in r[:2*n])
import math
print("lattice dim %d, %d bits; chance-sized relation height ~ 10^%.1f"%(2*n,BITS,BITS/(2*n)*math.log10(2)))
print("shortest vector found: height 10^%.1f, residual 10^%.1f"%(math.log10(Hh),float(mp.log10(abs(sum(r[i]*ys[i] for i in range(2*n)))+mp.mpf(10)**-3000))))
print("verdict:", "RELATION CANDIDATE" if Hh < 2**(BITS/(2*n)*0.4) else "no relation (chance-sized only)")
# control: plant pi := r - e would be found?  replace pi by (22/7 - e) and rerun to show the method detects H-type relations
ys2=xs+[(mp.mpf(22)/7-e)*x for x in xs]
r2=lll_rel(ys2,BITS)[0]; H2=max(abs(t) for t in r2[:2*n])
print("control (pi replaced by 22/7 - e): shortest height %d -> %s"%(H2,"detected" if H2<10**6 else "NOT detected"))
