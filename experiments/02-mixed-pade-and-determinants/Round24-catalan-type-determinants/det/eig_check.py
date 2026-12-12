"""'Max of the errors' illustration.  For p = d = n the Design-B polynomial is det(x - X_1 - X_2) with
X_k = -K_k^{-1} R_k (rational matrices).  Print how close the eigenvalues of X_1, X_2 and X_1 + X_2 come to
x_1, x_2 and x_1 + x_2: the 8 smallest log10 |eigenvalue - target|.

Method: Taylor-shift the primitive polynomial to the target, q(y) = p(target + y) = sum c_k y^k, and read the
moduli of the roots off the Newton polygon (upper convex hull of (k, log|c_k|)); slopes are -log|y|.  This is exact
up to a factor <= 2^n in the worst case and accurate when the moduli are well separated, which they are here
(cross-checked against mpmath.polyroots for mode eg, n = 12)."""
import sys
from common import *
from designB import block_det_poly, MODES, FAM

def newton_moduli(prim, x_fn):
    hdig = max(len(str(abs(v))) for v in prim)
    mp.mp.dps = 3 * hdig + 400
    x = x_fn()
    n = len(prim) - 1
    # Taylor shift by Horner
    c = [mp.mpf(v) for v in prim]
    for i in range(n):
        for j in range(n - 1, i - 1, -1):
            c[j] += x * c[j + 1]
    pts = [(k, mp.log10(abs(c[k]))) for k in range(n + 1) if c[k] != 0]
    hull = []
    for p_ in pts:   # upper convex hull (log|c_k| is concave in k when the moduli are separated)
        while len(hull) >= 2 and (hull[-1][1] - hull[-2][1]) * (p_[0] - hull[-2][0]) <= (p_[1] - hull[-2][1]) * (hull[-1][0] - hull[-2][0]):
            hull.pop()
        hull.append(p_)
    out = []
    for a, b in zip(hull, hull[1:]):
        slope = (b[1] - a[1]) / (b[0] - a[0])
        out += [float(-slope)] * (b[0] - a[0])
    return sorted(out)

def single(fam, n):
    K, R = FAM[fam]
    Rm = [[R(i + j) for j in range(n)] for i in range(n)]
    Qm = [[K(i + j) for j in range(n)] for i in range(n)]
    return primitive(det_poly(Rm, Qm))[0]

CONST = {'E1': lambda: mp.e, 'G1': lambda: mp.pi, 'Em': lambda: 1 / mp.e, 'E2x': lambda: mp.e ** 2, 'E2': lambda: mp.e, 'G3': lambda: mp.pi, 'L3': lambda: mp.log(2)}
n = int(sys.argv[1]) if len(sys.argv) > 1 else 12
for mode in sys.argv[2:] or ['eg', 'eem']:
    f1, f2, x_fn = MODES[mode]
    print(f"# mode {mode}, n = {n}: 8 smallest log10 |eigenvalue - target|, and the sum of all negative ones")
    for label, prim, tgt in ((f"X_1 ({f1}) vs x_1", single(f1, n), CONST[f1]),
                             (f"X_2 ({f2}) vs x_2", single(f2, n), CONST[f2]),
                             ("X_1+X_2 vs x_1+x_2", primitive(block_det_poly(mode, n))[0], x_fn)):
        ds = newton_moduli(prim, tgt)
        print(f"  {label:24s}: " + " ".join(f"{d:8.2f}" for d in ds[:8]) + f"   | #below -3: {sum(1 for d in ds if d < -3)} of {n}; sum of negatives {sum(d for d in ds if d < 0):9.2f}")
