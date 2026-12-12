# Independent re-derivation of the archive's "signed-source Chebyshev producer"
# (= "positive mixed square construction"):  P = B^2/d^2 + ((I-d^2)/(U d^2)) K
import sys
sys.set_int_max_str_digits(0)
from math import gcd, factorial
from fractions import Fraction as Fr
import mpmath as mp

def padd(p, q, cq=1):
    n = max(len(p), len(q)); r = [0]*n
    for i, x in enumerate(p): r[i] += x
    for i, x in enumerate(q): r[i] += cq*x
    return r
def pmul(p, q):
    r = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q): r[i+j] += x*y
    return r
def pscal(p, c): return [c*x for x in p]

def cheb(N):
    C = [[1], [-1, 2]]
    for j in range(1, N):
        C.append(padd(pmul([-2, 4], C[j]), C[j-1], -1))
    return C
def at_i(p):   # value at t=i as (re, im)
    re = im = 0
    for k, x in enumerate(p):
        m = k % 4
        if m == 0: re += x
        elif m == 1: im += x
        elif m == 2: re -= x
        else: im -= x
    return re, im
subf = [1]
def eta(p):    # int_{-inf}^1 e^{t-1} p(t) dt,  eta(t^j) = a_j, a_j = 1 - j a_{j-1}
    while len(subf) < len(p): subf.append(1 - len(subf)*subf[-1])
    return sum(x*subf[j] for j, x in enumerate(p))

def run(N):
    C = cheb(N)
    aN, bN = at_i(C[N]); aN1, bN1 = at_i(C[N-1])
    d = aN*bN1 - aN1*bN
    g = gcd(bN1, bN)
    al, be = bN1//g, bN//g
    F = padd(pscal(C[N], al), pscal(C[N-1], be), -1)
    delta = d//g; assert delta*g == d
    assert at_i(F) == (delta, 0)
    Hh = pmul([0, 1, -1], pmul([1, 0, 1], [1, 0, 1]))     # t(1-t)(1+t^2)^2
    K = pmul(Hh, pmul(C[N-3], C[N-3]))
    U = -eta(K)
    F2 = pmul(F, F)
    I0 = eta(F2); V = I0 - delta*delta
    c = gcd(U, V); tau, nu = U//c, V//c
    W = padd(pscal(F2, tau), pscal(K, nu))
    M = tau*delta*delta
    assert eta(W) == M and at_i(W) == (M, 0)
    # content check
    cont = 0
    for x in W: cont = gcd(cont, x)
    # exponential constant term
    E = sum((-1)**j*factorial(j)*x for j, x in enumerate(W))
    # S = (W - M)/(1+t^2)
    w = W[:]; w[0] -= M
    S = [0]*(len(w)-2)
    for k in range(len(w)-1, 1, -1):
        S[k-2] = w[k]; w[k-2] -= w[k]; w[k] = 0
    assert w[0] == 0 and w[1] == 0
    RW = sum(Fr(4*x, j+1) for j, x in enumerate(S))
    lam, b = RW.denominator, RW.numerator
    A = lam*E - b
    G = gcd(lam*M, A)
    q, p = lam*M//G, A//G
    mp.mp.dps = len(str(q)) + 60
    s0 = mp.e + mp.pi
    ell = mp.mpf(q)*s0 - mp.mpf(p)
    eta_exp = -mp.log(abs(ell))/mp.log(mp.mpf(max(q, abs(p))))
    return dict(N=N, U_pos=U > 0, V_pos=V > 0, c=c, cont=cont, lam_digits=len(str(lam)), G=G,
                q_digits=len(str(q)), log10_eps=float(mp.log10(abs(ell)/q)), log10_ell=float(mp.log10(abs(ell))),
                ell_pos=ell > 0, eta=float(eta_exp), g=g)

if __name__ == "__main__":
    Ns = [int(x) for x in sys.argv[1:]] or [3,4,5,6,7,8,9,10,12,16,20,24,32,48,64]
    print(" N  U>0 V>0  c  cont(W) g  dig(lam) G  dig(q) log10(eps) log10(q*eps) eta")
    for N in Ns:
        r = run(N)
        Gs = str(r['G']) if r['G'] < 10**12 else f"~1e{len(str(r['G']))-1}"
        cs = str(r['c']) if r['c'] < 10**12 else f"~1e{len(str(r['c']))-1}"
        print(f"{N:3d} {r['U_pos']} {r['V_pos']} {cs} {r['cont']} {r['g']} {r['lam_digits']} {Gs} {r['q_digits']} {r['log10_eps']:.3f} {r['log10_ell']:.2f} {r['ell_pos']} {r['eta']:.4f}")
        sys.stdout.flush()
