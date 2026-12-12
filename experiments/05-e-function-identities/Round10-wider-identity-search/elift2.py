# Neon direction 3, pushed further: relations  A(xi) + pi*B(xi) + pi^2*C(xi) = 0  (A,B,C integer linear forms),
# with E-function values at rational AND Gaussian points, order-2 and order-3 systems.
import mpmath as mp, math
from flint import fmpz_mat
BITS=5400; mp.mp.prec=BITS+200
f=mp.mpf; h11=mp.hyp1f1; h01=mp.hyp0f1; I=mp.mpc(0,1); e=mp.e
h12=lambda a,b,c,z: mp.hyper([a],[b,c],z)
Ein=lambda z: sum((-1)**(k+1)*z**k/(k*mp.factorial(k)) for k in range(1,700))
vals={'1':f(1),'e':e,'e^2':e**2,'cos1':mp.cos(1),'sin1':mp.sin(1),
 'J0(1)':mp.besselj(0,1),'J1(1)':mp.besselj(1,1),'I0(1)':mp.besseli(0,1),'I1(1)':mp.besseli(1,1),
 'ReJ0(1+i)':mp.re(mp.besselj(0,1+I)),'ImJ0(1+i)':mp.im(mp.besselj(0,1+I)),'ReJ1(1+i)':mp.re(mp.besselj(1,1+I)),'ImJ1(1+i)':mp.im(mp.besselj(1,1+I)),
 'Si(1)':mp.im(-Ein(I)) if False else sum((-1)**k/( (2*k+1)*mp.factorial(2*k+1)) for k in range(400)),
 'ReEin(i)':mp.re(Ein(I)),'Ein(1)':mp.re(Ein(mp.mpc(1,0))),'ReEin(1+i)':mp.re(Ein(1+I)),'ImEin(1+i)':mp.im(Ein(1+I)),
 '1F1(1/2;3/2;-1)':h11(f(1)/2,f(3)/2,-1),'1F1(1/2;1;1)':h11(f(1)/2,1,1),'1F1(1/3;2/3;1)':h11(f(1)/3,f(2)/3,1),
 'Re1F1(1/2;1;i)':mp.re(h11(f(1)/2,1,I)),'Im1F1(1/2;1;i)':mp.im(h11(f(1)/2,1,I)),
 'Re1F1(1/2;3/2;i)':mp.re(h11(f(1)/2,f(3)/2,I)),'Im1F1(1/2;3/2;i)':mp.im(h11(f(1)/2,f(3)/2,I)),
 '0F1(1/3;1)':h01(f(1)/3,1),'0F1(2/3;1)':h01(f(2)/3,1),'Re0F1(1/3;i)':mp.re(h01(f(1)/3,I)),'Im0F1(1/3;i)':mp.im(h01(f(1)/3,I)),
 '1F2(1;3/2,3/2;1/4)':h12(1,f(3)/2,f(3)/2,f(1)/4),'1F2(1/2;1/3,2/3;1)':h12(f(1)/2,f(1)/3,f(2)/3,1),'1F2(1/3;1/2,1;1)':h12(f(1)/3,f(1)/2,1,1),
 '0F2(1/3,2/3;1)':mp.hyper([],[f(1)/3,f(2)/3],1),'0F2(1/2,1;1)':mp.hyper([],[f(1)/2,1],1),
}
names=list(vals); xs=[vals[n] for n in names]
def lll_rel(xs,bits):
    n=len(xs); S=mp.mpf(2)**bits
    M=fmpz_mat([[1 if i==j else 0 for j in range(n)]+[int(mp.nint(S*xs[i]))] for i in range(n)]).lll()
    rows=[[int(M[i,j]) for j in range(n)] for i in range(n)]
    rows.sort(key=lambda r:max(abs(t) for t in r)); return rows
while True:
    n=len(xs); r=lll_rel(xs,BITS)[0]; Hh=max(abs(t) for t in r)
    if Hh < 2**(BITS/n*0.25):
        idx=max(range(n),key=lambda i:abs(r[i]))
        print("dependency:"," ".join("%+d*%s"%(r[i],names[i]) for i in range(n) if r[i]),"-> drop",names[idx]); del xs[idx]; del names[idx]
    else: break
n=len(xs); print("independent E-values kept:",n,"(rational and Gaussian points; orders 1-3)")
ys=xs+[mp.pi*x for x in xs]+[mp.pi**2*x for x in xs]
r=lll_rel(ys,BITS)[0]; Hh=max(abs(t) for t in r)
print("lattice dim %d; chance height ~ 10^%.1f; shortest found 10^%.1f -> %s"%(3*n,BITS/(3*n)*math.log10(2),math.log10(Hh),
      "RELATION CANDIDATE" if Hh<2**(BITS/(3*n)*0.4) else "no relation"))
ys2=xs+[(f(22)/7-e)*x for x in xs]+[(f(22)/7-e)**2*x for x in xs]
r2=lll_rel(ys2,BITS)[0]; print("control (pi := 22/7 - e): shortest height",max(abs(t) for t in r2))
