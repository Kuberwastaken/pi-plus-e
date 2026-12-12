"""Design C: bilinear kernel on the unit square (the direct transplant of the Catalan moments).

  M(i,j) = int_0^1 int_0^1 t^i s^j K(ts) ds dt,   K(x) = e^x + 4/(1+x^2)
         = (m_i - m_j)/(j - i)   (i != j),   m_i = int_0^1 x^i K(x) dx = e*alpha_i - beta_i + pi*eps_i + 2 log2*eta_i + rho_i
  (the diagonal i = j would bring in Ei-type and Catalan-type periods, so rows and columns use disjoint exponents;
   all exponents even, so eta = 0 and log 2 never appears.)

  rows   : P_r(t) = sum_{i in I} p_{r,i} t^i,  I = {0,4,8,...}   (|I| = 2n,  eps = +1)
  columns: s^j, j in J = {2,6,10,...}                             (|J| = n,   eps = -1)
  pi-kernel: (eps_i - eps_j)/(j-i) = 2/(j-i)   -- a Cauchy matrix, full rank
  e -kernel: (alpha_i - alpha_j)/(j-i)         -- a Loewner matrix of the subfactorial sequence
  contact (n conditions): sum_i p_i [ (alpha_i - alpha_j) - (eps_i - eps_j) ]/(j-i) = 0
  entry = theta * sum_i p_i (eps_i-eps_j)/(j-i) + sum_i p_i [ (rho_i - beta_i) - (rho_j - beta_j) ]/(j-i)
  Delta_n = det over a Z-basis of the contact lattice: polynomial in theta of degree <= n.

Pure-e control: K(x) = e^x alone; contact sum_i p_i (alpha_i-alpha_j)/(j-i) = 0; entries are rational, the determinant is a rational number.
"""
import sys
from common import *

def sets(n, variant):
    if variant == 0:
        I = [4 * k for k in range(2 * n)]
        J = [4 * k + 2 for k in range(n)]
    elif variant == 1:   # compact: columns 2,6,..., rows = all other even exponents below 6n
        J = [4 * k + 2 for k in range(n)]
        I = [i for i in range(0, 6 * n, 2) if i not in J]
    else:                # interlaced shifted: columns high
        I = [2 * k for k in range(2 * n)]
        J = [4 * n + 2 * k for k in range(n)]
    assert len(I) == 2 * n and len(J) == n and not set(I) & set(J)
    return I, J

def numeric_check():
    mp.mp.dps = 25
    i, j = 4, 2
    v = mp.quad(lambda t: mp.quad(lambda s: t ** i * s ** j * (mp.exp(t * s) + 4 / (1 + (t * s) ** 2)), [0, 1]), [0, 1])
    def m(k):
        return mp.e * alpha(k) - beta(k) + mp.pi * eps(k) + mp.mpf(int(rho(k).p)) / int(rho(k).q)
    return v, (m(i) - m(j)) / (j - i)

def build(n, variant=0, pure_e=False):
    I, J = sets(n, variant)
    if pure_e:
        C = [[fmpq(alpha(i) - alpha(j), j - i) for j in J] for i in I]
    else:
        C = [[fmpq((alpha(i) - alpha(j)) - (eps(i) - eps(j)), j - i) for j in J] for i in I]
    L = left_kernel_lattice(C)
    assert len(L) == n, (len(L), n)
    R = [[fmpq(0)] * n for _ in range(n)]
    Q = [[fmpq(0)] * n for _ in range(n)]
    for r, row in enumerate(L):
        for c, j in enumerate(J):
            q = fmpq(0)
            rr = fmpq(0)
            for u, i in enumerate(I):
                if row[u]:
                    if pure_e:
                        rr += row[u] * fmpq(-(beta(i) - beta(j)), j - i)
                    else:
                        q += row[u] * fmpq(eps(i) - eps(j), j - i)
                        rr += row[u] * ((rho(i) - beta(i)) - (rho(j) - beta(j))) / (j - i)
            Q[r][c] = q
            R[r][c] = rr
    return L, R, Q

if __name__ == "__main__":
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    variant = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    v, ex = numeric_check()
    print("# quadrature check M(4,2):", mp.nstr(v, 18), mp.nstr(ex, 18))
    print(f"# Design C variant {variant}; I,J for n=3: {sets(3, variant)}")
    print("# n deg log10H  log10|p(theta)|  S=-log10|p|/deg  omega=-log|p|/logH  log10|Delta| log10D log10g log10|Delta|/n^2 log10D/n^2 log10|lead| log10|chi(theta)| R | pure-e control: log10|num| log10 den log10|value|")
    for n in range(2, nmax + 1):
        L, R, Q = build(n, variant)
        co = det_poly(R, Q)
        r = report_poly(co)
        Le, Re, Qe = build(n, variant, pure_e=True)
        de = fmpq_mat(n, n, [x for row in Re for x in row]).det()
        ln, ld = (log10_int(int(de.p)), log10_int(int(de.q))) if de != 0 else (float('-inf'), 0.0)
        if r.get('zero'):
            print(n, "ZERO POLYNOMIAL")
            continue
        S = -r['logv'] / r['deg'] if r['deg'] > 0 else float('nan')
        om = -r['logv'] / r['logH'] if r['logH'] > 0 else float('nan')
        lead = log10_int(r['prim'][-1])
        print(f"{n:3d} {r['deg']:3d} {r['logH']:9.2f} {r['logv']:9.2f} {S:8.3f} {om:7.3f} {r['lograw']:10.2f} {r['logD']:8.2f} {r['logg']:6.2f} "
              f"{r['lograw']/n**2:8.4f} {r['logD']/n**2:8.4f} {lead:9.2f} {r['logv']-lead:9.2f} {-(r['logv']-lead)/lead:6.3f} | {ln:9.2f} {ld:8.2f} {ln-ld:9.2f}", flush=True)
        if n == 2:
            print("     primitive polynomial (ascending):", r['prim'])
