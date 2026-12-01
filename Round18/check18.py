# ChatGPT Round 18: identities, and the "twin" function that shows what the division step must contain.
import mpmath as mp, sympy as sp
mp.mp.dps=40
I=lambda x: mp.quad(lambda t: mp.e**(-x*t*t),[0,1])
T=lambda x: mp.quad(lambda t: mp.e**(-x*t*t),[1,2,4,mp.inf])
D=lambda x: mp.e**x*T(x); F=lambda x: mp.e**x*I(x)
print("identity                                   x=0.7        x=1          x=2.5   (residuals)")
rows=[("4x(I+T)^2 - pi", lambda x: 4*x*(I(x)+T(x))**2-mp.pi),
      ("2xI' - (e^-x - I)", lambda x: 2*x*mp.diff(I,x)-(mp.e**(-x)-I(x))),
      ("2xD' - ((2x-1)D - 1)", lambda x: 2*x*mp.diff(D,x)-((2*x-1)*D(x)-1)),
      ("D - (1/2)∫e^-xs/sqrt(1+s)", lambda x: D(x)-mp.quad(lambda s: mp.e**(-x*s)/mp.sqrt(1+s),[0,1,10,mp.inf])/2),
      ("xD^2 - (1/2)∫e^-xs/((s+2)sqrt(1+s))", lambda x: x*D(x)**2-mp.quad(lambda s: mp.e**(-x*s)/((s+2)*mp.sqrt(1+s)),[0,1,10,mp.inf])/2),
      ("M_r - e^2x(pi-r+e^x), r=5.86", lambda x: 4*x*(F(x)+D(x))**2+mp.e**(3*x)-mp.mpf('5.86')*mp.e**(2*x)-mp.e**(2*x)*(mp.pi-mp.mpf('5.86')+mp.e**x))]
for name,f in rows:
    print(f"{name:40s}", "  ".join(mp.nstr(f(mp.mpf(x)),3).rjust(11) for x in ('0.7','1','2.5')))
x=sp.symbols('x'); y=sp.Function('y')
L=lambda h: sp.simplify((x-1)*sp.diff(h,x,2)+(2-5*(x-1))*sp.diff(h,x)+(6*(x-1)-5)*h)
print("\nOperator  (x-1)y'' + (7-5x)y' + (6x-11)y :")
for nm,h in (("e^{2x}/(x-1)",sp.exp(2*x)/(x-1)),("e^{3x}/(x-1)",sp.exp(3*x)/(x-1)),("TWIN (e^{3x} - e*e^{2x})/(x-1)",(sp.exp(3*x)-sp.E*sp.exp(2*x))/(x-1))):
    print(f"  L[{nm}] = {L(h)}")
tw=(sp.exp(3*x)-sp.E*sp.exp(2*x))/(x-1)
print("  twin is holomorphic at 1: limit =", sp.limit(tw,x,1), "  (unconditional: no hypothesis on pi)")
print("  indicial exponents at x=1: 0 and -1  -> one holomorphic solution, one pole; not an E-operator, and no contradiction arises.")
