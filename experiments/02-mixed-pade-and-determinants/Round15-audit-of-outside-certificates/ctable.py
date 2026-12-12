import sys
sys.set_int_max_str_digits(0)
sys.path.insert(0, "/home/claude/hunch/r15/audit")
from math import gcd, log
from cheb import cheb, at_i, eta, padd, pmul, pscal
NMAX = 140
C = cheb(NMAX)
Hh = pmul([0, 1, -1], pmul([1, 0, 1], [1, 0, 1]))
out = []
for N in range(3, NMAX+1):
    aN, bN = at_i(C[N]); aN1, bN1 = at_i(C[N-1])
    d = aN*bN1 - aN1*bN; g = gcd(bN1, bN); al, be = bN1//g, bN//g
    F = padd(pscal(C[N], al), pscal(C[N-1], be), -1); delta = d//g
    K = pmul(Hh, pmul(C[N-3], C[N-3]))
    U = -eta(K); V = eta(pmul(F, F)) - delta*delta
    c = gcd(U, V)
    out.append((N, c))
print("c_N for N=3..%d (only those != 4):" % NMAX, [(N, c) for N, c in out if c != 4])
print("max log(c_N)/(N log N) =", max(log(c)/(N*log(N)) for N, c in out))
print("N = 9^k-type residues: c_9 =", dict(out)[9], " c_81 =", dict(out)[81])
