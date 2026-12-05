# Crack-A search targets: Moebius images (A+Bc)/(C+Dc), |A..D|<=M, of pi-linear and mixed constants (news if hit by a
# factorial-rate continued fraction) and of E-world controls (expected hits).
import mpmath as mp, itertools, sys, math
mp.mp.dps=40
M=int(sys.argv[1]); e,pi=mp.e,mp.pi
news=[("pi",pi),("pi^2",pi**2),("sqrt(pi)",mp.sqrt(pi)),("pi+e",pi+e),("pi-e",pi-e),("pi*e",pi*e),("pi/e",pi/e),
 ("pi+e^2",pi+e**2),("pi*e^2",pi*e**2),("pi^2+e",pi**2+e),("pi^2*e",pi**2*e),("pi+1/e",pi+1/e),("pi+sqrt(e)",pi+mp.sqrt(e)),("pi*sqrt(e)",pi*mp.sqrt(e)),
 ("2pi+e",2*pi+e),("pi+2e",pi+2*e),("3pi+e",3*pi+e),("pi+3e",pi+3*e),("2pi-e",2*pi-e),("pi-2e",pi-2*e),
 ("pi+log2",pi+mp.log(2)),("log2",mp.log(2)),("e+log2",e+mp.log(2)),("e*log2",e*mp.log(2)),("pi*log2",pi*mp.log(2)),
 ("e^pi",mp.e**pi),("pi^e",pi**e),("e^e",e**e),("cos(e)",mp.cos(e)),("sin(e)",mp.sin(e)),("tan(e)",mp.tan(e)),("log(pi)",mp.log(pi)),
 ("euler_gamma",mp.euler),("pi+gamma",pi+mp.euler),("e+gamma",e+mp.euler),("zeta3",mp.zeta(3)),("catalan",mp.catalan),
 ("Gamma(1/4)^2/sqrt(pi)",mp.gamma(0.25)**2/mp.sqrt(pi)),("Gamma(1/3)^3/pi",mp.gamma(mp.mpf(1)/3)**3/pi),
 ("pi*I0(1)",pi*mp.besseli(0,1)),("pi*J0(1)",pi*mp.besselj(0,1)),("pi*sqrt(e)*I0(1/2)",pi*mp.sqrt(e)*mp.besseli(0,0.5)),
 ("pi*tan(1)",pi*mp.tan(1)),("pi+tan(1)",pi+mp.tan(1)),("pi*erf(1)",pi*mp.erf(1)),("erf(1)",mp.erf(1)),("e*erfc(1)",e*mp.erfc(1)),
 ("gompertz e*E1(1)",e*mp.e1(1)),("Si(1)-pi/2",mp.si(1)-pi/2),("pi+e+2Si(1)-ish e+2Si(1)",e+2*mp.si(1)),("sqrt(pi)*e",mp.sqrt(pi)*e),("sqrt(pi)+e",mp.sqrt(pi)+e),
 ("pi*cos(1)",pi*mp.cos(1)),("pi*sin(1)",pi*mp.sin(1)),("pi*e^(1/2)",pi*mp.sqrt(e)),("pi*(e-1)",pi*(e-1)),("pi*(e+1)/(e-1)",pi*(e+1)/(e-1)),("pi*tanh(1)",pi*mp.tanh(1))]
controls=[("CTRL_e",e),("CTRL_e^2",e**2),("CTRL_sqrt(e)",mp.sqrt(e)),("CTRL_tan(1)",mp.tan(1)),("CTRL_I1(2)/I0(2)",mp.besseli(1,2)/mp.besseli(0,2)),
 ("CTRL_sqrt(pi)erf(1)",mp.sqrt(pi)*mp.erf(1)),("CTRL_J1(1)/J0(1)",mp.besselj(1,1)/mp.besselj(0,1)),("CTRL_e^(1/3)",e**(mp.mpf(1)/3)),("CTRL_tanh(1/2)",mp.tanh(0.5)),
 ("CTRL_sqrt(pi)erfi(1)",mp.sqrt(pi)*mp.erfi(1)),("CTRL_I0(1)/I1(1)",mp.besseli(0,1)/mp.besseli(1,1)),("CTRL_1F1(1;1/3;1)",mp.hyp1f1(1,mp.mpf(1)/3,1))]
consts=news+controls
rows=[]
for ci,(name,c) in enumerate(consts):
    seen=set()
    for A,B,C,D in itertools.product(range(-M,M+1),repeat=4):
        if A*D-B*C==0 or math.gcd(math.gcd(A,B),math.gcd(C,D))!=1: continue
        if (D,C)<(0,0) : continue
        den=C+D*c
        if abs(den)<1e-9: continue
        v=(A+B*c)/den
        if abs(v)<1e-4 or abs(v)>1e4: continue
        rows.append((v,ci,A,B,C,D))
rows.sort(key=lambda r:r[0])
with open('targets.txt','w') as f:
    f.write(f"{len(rows)} {len(consts)}\n")
    for name,_ in consts: f.write(name.replace(' ','_')+"\n")
    for v,ci,A,B,C,D in rows: f.write(f"{mp.nstr(v,25)} {ci} {A} {B} {C} {D}\n")
print(len(rows),"targets,",len(consts),"constants")
