"""Port of Mathlib's Mathematica `bound[...]` script (Mathlib/Analysis/Real/Pi/Bounds.lean):
produce rational witnesses for `pi_lower_bound [...]` / `pi_upper_bound [...]`.
Every witness is re-checked with exact rational arithmetic before it is emitted."""
import sys
from fractions import Fraction as Fr
import mpmath as mp

def simplest_between(lo, hi):
    """simplest rational in the closed interval [lo, hi] (lo <= hi, both Fractions)"""
    if lo > hi: lo, hi = hi, lo
    fl = lo.numerator // lo.denominator
    if Fr(fl) == lo: return Fr(fl)
    if fl + 1 <= hi: return Fr(fl + 1)
    # lo, hi in (fl, fl+1): recurse on reciprocals of fractional parts
    return fl + 1 / simplest_between(1 / (hi - fl), 1 / (lo - fl))

def rationalize(x, dx):
    x = Fr(mp.nstr(x, mp.mp.dps, strip_zeros=False)) if not isinstance(x, Fr) else x
    dx = abs(Fr(mp.nstr(dx, 30)))
    return simplest_between(x - dx, x + dx)

def bound(a, n, extra, prec):
    mp.mp.dps = prec
    a = Fr(a)
    pi = mp.pi
    sign = 1 if mp.mpf(a.numerator) / a.denominator >= pi else -1
    r0 = Fr(2) - ((a - Fr(sign + 1, 2) / Fr(4) ** n) / Fr(2) ** (n + 1)) ** 2
    xs = [mp.mpf(r0.numerator) / r0.denominator]
    for _ in range(n - 1): xs.append(xs[-1] ** 2 - 2)
    r = [mp.log(2 - x) for x in xs]
    diff = (r[-1] - mp.log(2 - mp.sqrt(2))) / (len(r) + 1)
    if sign * diff <= 0: raise ValueError("insufficient iterations")
    qs = []
    for i, t in enumerate(r, start=1):
        t2 = t - diff * i
        qs.append(rationalize(mp.exp(t2), extra * (mp.exp(t2) - mp.exp(t2 - sign * diff))))
    # exact checks mirroring the Mathematica Asserts (q_i = exp(r2_i))
    assert sign * (2 - qs[0] - r0) >= 0
    for i in range(len(qs) - 1):
        # sign*(sqrt(4 - q_{i+1}) - (2 - q_i)) >= 0
        lhs, rhs = 4 - qs[i + 1], (2 - qs[i])
        assert rhs >= 0
        assert (lhs >= rhs * rhs) if sign > 0 else (lhs <= rhs * rhs)
    # sign*(q_n - (2 - sqrt2)) >= 0  <=>  sign*(sqrt2 - (2 - q_n)) >= 0
    t = 2 - qs[-1]
    assert (t >= 0 and (2 >= t * t)) if sign > 0 else (t <= 0 or 2 <= t * t)
    wit = [2 - q for q in reversed(qs)]
    return wit

def fmt(w):
    s1 = f"{w.numerator}/{w.denominator}" if w.denominator != 1 else f"{w.numerator}"
    t = 2 - w
    s2 = f"{t.numerator}/{t.denominator}"
    return s1 if len(s1) <= len(s2) + 2 else "2-" + s2

if __name__ == "__main__":
    D = int(sys.argv[1]); n = int(sys.argv[2]); extra = float(sys.argv[3]); prec = int(sys.argv[4]); extraU = float(sys.argv[5]) if len(sys.argv)>5 else extra
    mp.mp.dps = prec + 20
    P = mp.floor(mp.pi * mp.mpf(10) ** D)
    lo = Fr(int(P), 10 ** D); hi = Fr(int(P) + 1, 10 ** D)
    wl = bound(lo, n, extra, prec); wu = bound(hi, n, extraU, prec)
    print(f"-- lower {lo}  iters {len(wl)}")
    print("LOWER", ", ".join(fmt(w) for w in wl))
    print("UPPER", ", ".join(fmt(w) for w in wu))
    print("LO", lo.numerator, lo.denominator); print("HI", hi.numerator, hi.denominator)
