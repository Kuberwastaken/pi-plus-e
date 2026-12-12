"""Task 2(c): contour versions, run to numbers.

(1) Path [1, i]:  int_1^i e^z f(z) dz = e^i F(i) - e F(1),  F = sum (-1)^k f^(k)  (F + F' = f).
    e^i-free  <=>  F(i) = 0; over Z this means F = (1+z^2) G, and then the integral is  -2 e G(1):  NO pi.
(2) Path [0, i] with the kernel 4/(1 - z^2) (the image of 4/(1+t^2) under z = i t):
    int_0^i 4 B(z)/(1-z^2) dz = i * int_0^1 4 B(it)/(1+t^2) dt; real and imaginary parts are forms in (pi, ln2, 1)
    with the REAL integer kernels Re B(it), Im B(it).  Gaussian kernels give nothing new.
(3) Winding: a path from 0 to 1 that winds k times around i changes int 4B/(1+z^2) by 4 pi k B(i):
    Y -> Y + 4k Re B(i)  (and an i*pi*Im B(i) term): integer multiples of the same residue, no large coefficient.
"""
import mpmath as mp
from core import *
from pik import kint
mp.mp.dps = 30

G = [5, -2, 0, 1]                      # G(z) = z^3 - 2z + 5
F = pmul(G, [1, 0, 1])
f = padd(F, pder(F))
path = lambda s: 1 + s * (mp.mpc(0, 1) - 1)
val = mp.quad(lambda s: mp.e ** path(s) * peval(f, path(s)) * (mp.mpc(0, 1) - 1), [0, 1])
print("(1) int_1^i e^z f dz =", mp.nstr(val, 15), "   -2 e G(1) =", mp.nstr(-2 * mp.e * peval(G, 1), 15))

B = [3, 1, -4, 0, 2, 7]                # B(z)
I = mp.mpc(0, 1)
val2 = mp.quad(lambda s: 4 * peval(B, I * s) / (1 - (I * s) ** 2) * I, [0, 1])
# real kernels: B(it) = Br(t) + i Bi(t)
Br = [((1, 0, -1, 0)[k % 4]) * c for k, c in enumerate(B)]
Bi = [((0, 1, 0, -1)[k % 4]) * c for k, c in enumerate(B)]
r1 = kint(pscale(Br, 4), 0)
r2 = kint(pscale(Bi, 4), 0)
ev = lambda r: mp.mpf(r[0].numerator) / r[0].denominator + mp.mpf(r[1].numerator) / r[1].denominator * mp.pi + mp.mpf(r[2].numerator) / r[2].denominator * mp.log(2)
print("(2) int_0^i 4B/(1-z^2) dz =", mp.nstr(val2, 15), "   i*(form1) - form2 =", mp.nstr(I * ev(r1) - ev(r2), 15))
print("    form1 (rat, pi, ln2) =", r1, "  form2 =", r2)

# (3) winding once around i: 0 -> 1 via a loop around i (counterclockwise circle of radius 1/2 centred at i, entered from 0 along the imaginary axis)
def seg(a, b):
    return mp.quad(lambda s: 4 * peval(B, a + s * (b - a)) / (1 + (a + s * (b - a)) ** 2) * (b - a), [0, 1])
loop = mp.quad(lambda th: 4 * peval(B, I + mp.mpf(1) / 2 * mp.e ** (I * th)) / (1 + (I + mp.mpf(1) / 2 * mp.e ** (I * th)) ** 2) * (mp.mpf(1) / 2 * I * mp.e ** (I * th)), [0, 2 * mp.pi])
print("(3) loop around i contributes", mp.nstr(loop, 15), "   4 pi B(i) =", mp.nstr(4 * mp.pi * peval(B, I), 15))
