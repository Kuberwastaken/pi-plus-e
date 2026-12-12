from mpmath import mp, mpf, e, pi, erf, sqrt, quad, exp, nint, pslq, log, catalan, zeta, factorial
mp.dps = 120
# --- B, A, and x* via forced recurrence k_{n+1}=(4n+2)k_n+k_{n-1}+1
B=[1,1]; A=[1,3]; k=[0,0]
for n in range(1,90):
    B.append((4*n+2)*B[n]+B[n-1]); A.append((4*n+2)*A[n]+A[n-1]); k.append((4*n+2)*k[n]+k[n-1]+1)
xs = mpf(k[80])/B[80]
closed = e*sqrt(pi)/4*erf(1) - (e-1)/2
integ = quad(lambda t: exp(t)*(exp(t*(1-t))-1), [0,1])/2
print("x* (recurrence)      ", mp.nstr(xs,40))
print("ChatGPT closed form  ", mp.nstr(closed,40), " diff", mp.nstr(xs-closed,5))
print("integral form        ", mp.nstr(integ,40), " diff", mp.nstr(xs-integ,5))
# --- spectrum: L(m x*) = m/4 ?
def L(x, lo=30, hi=70):
    return max(float(n*abs(B[n]*x-nint(B[n]*x))) for n in range(lo,hi))
mp.dps = 400
xs = mpf(k[88])/B[88]
print("L(m x*) for m=1..6:", [round(L(m*xs),4) for m in range(1,7)])
# --- digit dictionary: integer digits r_n -> x_r = (1/2) sum r_n J_n/n!, J_n = int_0^1 (t(1-t))^n e^t dt
import random
random.seed(1)
r=[random.choice([-1,0,1,2]) for _ in range(60)]
kk=[0,0]
for n in range(1,59): kk.append((4*n+2)*kk[n]+kk[n-1]+r[n])
mp.dps=120
xr = mpf(kk[55])/B[55]
J=lambda n: quad(lambda t:(t*(1-t))**n*exp(t),[0,1])
for sgn in (1,-1):
    cand = sum(r[n]*(sgn**n)*J(n)/factorial(n) for n in range(1,40))/2
    print("digit dictionary sign",sgn,"diff", mp.nstr(xr-cand,5))
# --- PSLQ: is e (or pi+e) an integer combination of a basket of G-values? (evidence only)
mp.dps = 400
basket = [mpf(1), pi, log(2), log(3), pi**2, catalan, zeta(3), pi*log(2), sqrt(2), sqrt(3), pi*sqrt(3), log(2)**2]
for name,val in (("e",e),("pi+e",pi+e)):
    rel = pslq([val]+basket, maxcoeff=10**25, maxsteps=200000)
    print("PSLQ", name, "vs 12 G-values, |coeff|<=1e25:", rel)
