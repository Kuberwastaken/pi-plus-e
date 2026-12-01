# Sanity checks for identities quoted in REPORT.md (own code, mpmath only).
from mpmath import mp, mpf, mpc, pi, e, si, ci, quad, exp, cos, sin, sqrt, erf, erfc, inf, euler, log, nsum, factorial, gammainc
mp.dps = 40
one = mpf(1)
f1 = quad(lambda t: exp(-t)/(1+t*t), [0, 1, 5, 20, inf])        # D-value
g1 = quad(lambda t: t*exp(-t)/(1+t*t), [0, 1, 5, 20, inf])      # D-value
print("pi - 2Si(1) - 2(cos1 f + sin1 g) =", pi - 2*si(1) - 2*(cos(1)*f1 + sin(1)*g1))
def G0(z):  # G_0(z) = int_0^inf e^{-t}/(t+z) dt
    return quad(lambda t: exp(-t)/(t+z), [0, 1, 5, 20, inf])
def Ein(z):
    return nsum(lambda n: (-1)**(n+1)*z**n/(n*factorial(n)), [1, inf])
I = mpc(0, 1)
lhs = I*pi
rhs = (Ein(I) - Ein(-I)) - exp(-I)*G0(I) + exp(I)*G0(-I)
print("i*pi - [Ein(i)-Ein(-i) - e^{-i}G0(i) + e^{i}G0(-i)] =", lhs - rhs)
print("gamma + log(i) - (Ein(i) - e^{-i} G0(i)) =", euler + log(I) - (Ein(I) - exp(-I)*G0(I)))
print("gamma - (Ein(1) - G0(1)/e) =", euler - (Ein(1) - G0(1)/e))
# Rivoal's G_{1/2}(1) = int_0^inf (t+1)^{-1/2} e^{-t} dt = e*sqrt(pi)*erfc(1)
G12 = quad(lambda t: exp(-t)/sqrt(t+1), [0, 1, 5, 20, inf])
print("G_{1/2}(1) - e*sqrt(pi)*erfc(1) =", G12 - e*sqrt(pi)*erfc(1))
# sqrt(pi) = sqrt(pi) erf(1) + e^{-1} G_{1/2}(1)
print("sqrt(pi) - (sqrt(pi)erf(1) + G12/e) =", sqrt(pi) - (sqrt(pi)*erf(1) + G12/e))
# Fischler-Rivoal Remark: int_0^inf cos x/(1+x^2) dx = pi/(2e)
from mpmath import quadosc
print("int cos/(1+x^2) - pi/(2e) =", quadosc(lambda x: cos(x)/(1+x*x), [0, inf], omega=1) - pi/(2*e))
# e^e = e^{pi+e} / e^pi (trivial identity behind the Nesterenko corollary)
print("e^e * e^pi - e^(pi+e) =", exp(e)*exp(pi) - exp(pi+e))
