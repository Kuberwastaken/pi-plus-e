"""Independent check of the central identity for Design B (p = d = n):
     det [[K1, R1], [-K2, R2 + theta K2]]  ==  det [[K1, M1], [-K2, M2]]
   where M1, M2 are the TRUE moments, here obtained by numerical quadrature (not from the exact formulas),
   and also  == det(K1) det(K2) det(theta - X1 - X2),  X_k = -K_k^{-1} R_k."""
from common import *
from designB import block_det_poly, MODES, FAM

QUAD = {
    'E1': lambda k: mp.quad(lambda t: t ** k * mp.exp(t), [0, 1]),
    'G1': lambda k: mp.quad(lambda t: t ** k / mp.sqrt(1 - t * t), [0, 1]),
    'Em': lambda k: mp.quad(lambda t: t ** k * mp.exp(-t), [0, 1]),
}
def q2m(x):
    return mp.mpf(int(x.p)) / int(x.q)

for mode, n in (('eg', 3), ('eg', 5), ('eem', 4)):
    mp.mp.dps = 60
    f1, f2, x_fn = MODES[mode]
    K1, R1 = FAM[f1]; K2, R2 = FAM[f2]
    co = block_det_poly(mode, n)
    th = x_fn()
    lhs = sum(q2m(c) * th ** k for k, c in enumerate(co))
    A = mp.matrix(2 * n, 2 * n)
    for i in range(n):
        for j in range(n):
            A[i, j] = q2m(K1(i + j)); A[i, n + j] = QUAD[f1](i + j)
            A[n + i, j] = -q2m(K2(i + j)); A[n + i, n + j] = QUAD[f2](i + j)
    mid = mp.det(A)
    mK1 = mp.matrix(n, n); mK2 = mp.matrix(n, n); mR1 = mp.matrix(n, n); mR2 = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            mK1[i, j] = q2m(K1(i + j)); mK2[i, j] = q2m(K2(i + j)); mR1[i, j] = q2m(R1(i + j)); mR2[i, j] = q2m(R2(i + j))
    X = -(mK1 ** -1) * mR1 - (mK2 ** -1) * mR2
    rhs = mp.det(mK1) * mp.det(mK2) * mp.det(th * mp.eye(n) - X)
    print(f"{mode} n={n}:  poly(theta) = {mp.nstr(lhs, 20)}   quadrature block det = {mp.nstr(mid, 20)}   det K1 det K2 det(theta-X) = {mp.nstr(rhs, 20)}")
