"""Task 2(d): a family with X = Y EXACTLY and a proof of smallness for every member.

e = [2; 1,2,1, 1,4,1, 1,6,1, ...]  (a_{3m-1} = 2m),  convergents p_i/q_i,  delta_i = q_i e - p_i  (sign (-1)^i).
pi-convergents P_j/Q_j, delta'_j = Q_j pi - P_j (sign (-1)^j).
    Lam = q_i Q_j (pi+e) - (p_i Q_j + q_i P_j) = Q_j delta_i + q_i delta'_j ,      X = Y = q_i Q_j.
With i = 3m-2 (so a_{i+1} = 2m):   |Lam| < Q_j/q_{i+1} + q_i/Q_{j+1}.
If some Q_k lies in the window [q_i/eps, eps*q_{i+1}] then j = k and j = k-1 both give |Lam| < 2 eps, and one of the two
has sign(delta'_j) = sign(delta_i), hence Lam != 0.  So: infinitely many windows hit (eps -> 0)  ==>  pi+e irrational.
Smallness is unconditional; non-vanishing is a statement about the continued fraction of pi alone.
This script measures lam_m = min over same-sign j of |Lam| for each m (pi's CF computed from digits: NOT a proof).
"""
import sys
from fractions import Fraction as Fr
import mpmath as mp
from math import isqrt


def e_cf(n):
    a = [2]
    m = 1
    while len(a) < n:
        a += [1, 2 * m, 1]
        m += 1
    return a[:n]


def convergents(a):
    p0, q0, p1, q1 = 1, 0, a[0], 1
    out = [(p1, q1)]
    for x in a[1:]:
        p0, q0, p1, q1 = p1, q1, x * p1 + p0, x * q1 + q0
        out.append((p1, q1))
    return out


def pi_cf(digits):
    mp.mp.dps = digits + 30
    num = int(mp.floor(mp.pi * mp.mpf(10) ** digits))
    den = 10 ** digits
    a = []
    # safe number of terms: stop when denominator of convergent exceeds 10^(digits/2 - 5)
    p0, q0, p1, q1 = 1, 0, 0, 1
    first = True
    lim = 10 ** (digits // 2 - 5)
    while den:
        x, r = divmod(num, den)
        a.append(x)
        if first:
            p0, q0, p1, q1 = 1, 0, x, 1
            first = False
        else:
            p0, q0, p1, q1 = p1, q1, x * p1 + p0, x * q1 + q0
        if q1 > lim:
            break
        num, den = den, r
    return a[:-1]


if __name__ == '__main__':
    M = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    ea = e_cf(3 * M + 3)
    ec = convergents(ea)
    # digits needed: q_{3M} ~ prod a
    import math
    lg = sum(math.log10(x + 1) for x in ea) + 20
    digits = int(2 * lg + 200)
    pa = pi_cf(digits)
    pc = convergents(pa)
    print(f"M={M}: e-convergents up to 10^{lg:.0f}; pi CF terms used: {len(pa)}, max partial quotient {max(pa[1:])}")
    mp.mp.dps = digits + 50
    E, PI = mp.e, mp.pi
    Qs = [q for (_, q) in pc]
    import bisect
    rows = []
    hit = 0
    for m in range(1, M + 1):
        i = 3 * m - 2
        assert ea[i + 1] == 2 * m
        p, q = ec[i]
        q_next = ec[i + 1][1]
        di = q * E - p            # sign (-1)^i
        eps = mp.mpf(m) ** (-0.25)
        # window test
        lo, hi = q / eps, eps * q_next
        k = bisect.bisect_left(Qs, int(lo) + 1)
        inwin = k < len(Qs) and Qs[k] <= hi
        hit += inwin
        # best same-sign j near the window
        j0 = max(1, bisect.bisect_left(Qs, q) - 3)
        best = None
        best_any = None
        for j in range(j0, min(len(Qs), j0 + 12)):
            P, Q = pc[j]
            dj = Q * PI - P
            lam = Q * di + q * dj
            same = (di > 0) == (dj > 0)
            if same and (best is None or abs(lam) < best[0]):
                best = (abs(lam), j, Q)
            if best_any is None or abs(lam) < best_any[0]:
                best_any = (abs(lam), j, same)
        rows.append((m, inwin, float(best[0]), float(2 / mp.sqrt(2 * m)), float(best_any[0]), best_any[2], float(mp.log10(q * best[2]))))
    print(f"windows [q_i m^(1/4), q_(i+1) m^(-1/4)] containing a pi-denominator: {hit} of {M}")
    print(f"{'m':>5} {'hit':>4} {'lam_m (same sign, certified !=0)':>32} {'2/sqrt(2m)':>11} {'min|Lam| any sign':>18} {'same?':>6} {'log10 X=Y':>10}")
    sel = [1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 30, 50, 75, 100, 150, 200, 300, 400, 600, 800, 1000, 1500, 2000]
    for r in rows:
        if r[0] in sel:
            print(f"{r[0]:>5} {str(r[1]):>4} {r[2]:>32.4e} {r[3]:>11.4f} {r[4]:>18.4e} {str(r[5]):>6} {r[6]:>10.1f}")
    import statistics
    for lo_, hi_ in [(1, 50), (51, 200), (201, M)]:
        seg = [r for r in rows if lo_ <= r[0] <= hi_]
        if seg:
            ratio = [r[2] * (2 * r[0]) ** 0.5 for r in seg]
            print(f"m in [{lo_},{hi_}]: median lam_m*sqrt(2m) = {statistics.median(ratio):.3f}, max = {max(ratio):.3f}, min lam_m = {min(r[2] for r in seg):.3e}, misses = {sum(1 for r in seg if not r[1])}")
    run_min = min(r[2] for r in rows)
    print(f"smallest certified nonzero |q(pi+e) - p| in the family for m <= {M}: {run_min:.3e}  (excludes denominators b <= {int(1/run_min)} only)")
