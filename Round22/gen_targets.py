# Targets for the continued-fraction search: Moebius images (A+Bc)/(C+Dc), |A..D|<=M, of each constant c.
import mpmath as mp, itertools, struct, sys
mp.mp.dps=40
M=int(sys.argv[1])
e,pi=mp.e,mp.pi
import math
mixed=[(f"{al}e{be:+d}pi",al*mp.e+be*mp.pi) for al in range(1,5) for be in range(-4,5) if be!=0 and math.gcd(al,abs(be))==1 and not (al==1 and abs(be)==1)]
consts=mixed+[
 # open "mixed" numbers (a hit here would be news)
 ("e+pi",e+pi),("e-pi",e-pi),("e*pi",e*pi),("pi/e",pi/e),("e+pi^2",e+pi**2),("e^2+pi",e**2+pi),
 ("e+log2",e+mp.log(2)),("e*log2",e*mp.log(2)),("pi+zeta3",pi+mp.zeta(3)),("e+zeta3",e+mp.zeta(3)),
 ("e^pi",mp.e**pi),("pi^e",pi**mp.e),("e^e",mp.e**mp.e),("e+catalan",e+mp.catalan),
 ("e^2+pi^2",e**2+pi**2),("pi*e^2",pi*e**2),("e*pi^2",e*pi**2),("e/pi^2",e/pi**2),("e^2/pi",e**2/pi),("e*zeta3",e*mp.zeta(3)),
 ("e*catalan",e*mp.catalan),("pi*log2+e",pi*mp.log(2)+e),("e+sqrt(pi)",e+mp.sqrt(pi)),("e*sqrt(pi)",e*mp.sqrt(pi)),("sqrt(e)+pi",mp.sqrt(e)+pi),
 ("sqrt(e)*pi",mp.sqrt(e)*pi),("e+euler_gamma",e+mp.euler),("pi+euler_gamma",pi+mp.euler),("exp(-pi^2)-ish e^(1/pi)",mp.e**(1/pi)),("cos(e)",mp.cos(e)),("sin(e)",mp.sin(e)),
 # controls (known continued fractions exist)
 ("e",e),("pi",pi),("e^2",e**2),("sqrt(e)",mp.sqrt(e)),("pi^2",pi**2),("log2",mp.log(2)),("zeta3",mp.zeta(3)),
 ("catalan",mp.catalan),("I1(2)/I0(2)",mp.besseli(1,2)/mp.besseli(0,2)),
 ("sqrt(pi e/2)erfc(1/sqrt2)",mp.sqrt(pi*e/2)*mp.erfc(1/mp.sqrt(2))),("e*E1(1)",e*mp.e1(1)),
 ("sqrt2",mp.sqrt(2)),("phi",mp.phi),("pi*sqrt3",pi*mp.sqrt(3)),("Gamma(1/4)^2/sqrt(pi)",mp.gamma(0.25)**2/mp.sqrt(pi)),
 ("euler_gamma",mp.euler),("tan(1)",mp.tan(1)),("erf-type sqrt(pi)erf(1)",mp.sqrt(pi)*mp.erf(1)),
]
rows=[]
for ci,(name,c) in enumerate(consts):
    seen=set()
    for A,B,C,D in itertools.product(range(-M,M+1),repeat=4):
        if A*D-B*C==0: continue
        den=C+D*c
        if abs(den)<1e-9: continue
        v=(A+B*c)/den
        if abs(v)<1e-6 or abs(v)>1e6: continue
        key=mp.nstr(v,22)
        if key in seen: continue
        seen.add(key); rows.append((v,ci,A,B,C,D))
rows.sort(key=lambda r:r[0])
with open('targets.txt','w') as f:
    f.write(f"{len(rows)} {len(consts)}\n")
    for name,_ in consts: f.write(name.replace(' ','_')+"\n")
    for v,ci,A,B,C,D in rows: f.write(f"{mp.nstr(v,25)} {ci} {A} {B} {C} {D}\n")
print(len(rows),"targets,",len(consts),"constants")
