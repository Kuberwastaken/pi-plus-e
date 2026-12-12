"""Task 2(a), free multipliers:  R = c_n R_n + c_{n+1} R_{n+1},  c in Z[t] of degree <= k.

Conditions: (1+t^2) | c_n Q_n + c_{n+1} Q_{n+1},  Im P0(i) = 0   (3 real linear conditions on 2k+2 integers).
Each solution gives a form X e + Y pi + Z with X in Z, Y in (1/4)Z, Z in Q.
We compute the image of the solution lattice in (X, Y, Z)-space intersected with Z^3 and its index in Z^3.
If the index is finite the family contains (a finite-index sublattice of) ALL integer forms, so "minimise |X-Y| by
lattice reduction" inside the family is the same computation as reducing the lattice of all forms in (1, e, pi).
"""
import sys
from fractions import Fraction as Fr
from math import gcd
from flint import fmpz_mat
from core import *
from baseline import gauss


def kernel_lattice(rows, ncols):
    """saturated integer kernel of the integer matrix rows (list of lists)."""
    W = 10 ** 40
    m = len(rows)
    B = fmpz_mat([[(W * rows[r][c]) for r in range(m)] + [1 if c == j else 0 for j in range(ncols)] for c in range(ncols)])
    L = B.lll()
    out = []
    for i in range(ncols):
        if all(L[i, r] == 0 for r in range(m)):
            out.append([int(L[i, m + j]) for j in range(ncols)])
    return out


def run(n, k):
    Qn, Qn1, Pn, Pn1 = pade_Q(n), pade_Q(n + 1), pade_P(n), pade_P(n + 1)
    nv = 2 * (k + 1)
    # basis vectors: c_n = t^j (j<=k), then c_{n+1} = t^j
    def polys(v):
        cn, cn1 = v[:k + 1], v[k + 1:]
        P1 = padd(pmul(cn, Qn), pmul(cn1, Qn1))
        P0 = pscale(padd(pmul(cn, Pn), pmul(cn1, Pn1)), -1)
        return P1, P0
    rows = [[0] * nv for _ in range(3)]
    for j in range(nv):
        v = [0] * nv
        v[j] = 1
        P1, P0 = polys(v)
        re, im = gauss(P1)
        rows[0][j], rows[1][j] = re, im
        rows[2][j] = gauss(P0)[1]
    K = kernel_lattice(rows, nv)
    assert len(K) == nv - 3, (len(K), nv)
    triples = []
    for v in K:
        P1, P0 = polys(v)
        A, r0, r1 = pdivmod_1pt2(P1)
        assert r0 == 0 and r1 == 0
        X, beta, s0, s1, rho = form(A, P0)
        assert s1 == 0
        triples.append((Fr(X), Fr(s0, 4), Fr(beta) + rho))
    Dc = 1
    for t in triples:
        for x in t:
            Dc = Dc * x.denominator // gcd(Dc, x.denominator)
    T = fmpz_mat([[int(x * Dc) for x in t] for t in triples])     # r x 3, lattice L_int = Z^r T, L = L_int / Dc
    H = T.hnf()
    Hrows = [[int(H[i, j]) for j in range(3)] for i in range(min(3, H.nrows()))]
    rank = sum(1 for r in Hrows if any(r))
    if rank < 3:
        return rank, Dc, None, [[str(Fr(x, Dc)) for x in r] for r in Hrows if any(r)]
    # L cap Z^3 :  x in Z^3 (coefficients on H rows) with x H = 0 mod Dc
    big = fmpz_mat([Hrows[i] + [1 if i == j else 0 for j in range(3)] for i in range(3)] +
                   [[Dc if i == j else 0 for j in range(3)] + [0, 0, 0] for i in range(3)])
    HH = big.hnf()
    sub = []
    for i in range(6):
        if all(HH[i, j] == 0 for j in range(3)) and any(HH[i, j] != 0 for j in range(3, 6)):
            sub.append([int(HH[i, j]) for j in range(3, 6)])
    assert len(sub) == 3
    S = fmpz_mat(sub) * fmpz_mat(Hrows)
    img = fmpz_mat([[int(S[i, j]) // Dc for j in range(3)] for i in range(3)]).hnf()
    index = abs(int(img.det()))
    return rank, Dc, index, [[int(img[i, j]) for j in range(3)] for i in range(3)]


if __name__ == '__main__':
    print("n  k  rank(solution lattice)  rank(image)  log10(common denominator)  index of (image cap Z^3) in Z^3   HNF of image cap Z^3")
    for n in [2, 3, 4, 6, 8]:
        for k in [1, 2, 3, 4, 6, 8]:
            try:
                rank, Dc, index, img = run(n, k)
                print(f"{n}  {k}  {2*k-1:>3}  {rank}  {log10abs(Dc):6.2f}  {index}   {img if len(str(img)) < 200 else '...'}", flush=True)
            except AssertionError as ex:
                print(f"{n}  {k}  {2*k-1:>3}  image rank < 3 or degenerate: {ex}", flush=True)
