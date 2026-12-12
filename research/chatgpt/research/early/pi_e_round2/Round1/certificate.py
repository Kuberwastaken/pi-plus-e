"""Exact rational certificates for finite denominator exclusion of pi + e.

No floating point arithmetic. Analytic input: Machin's identity, alternating
arctan series and the exponential series. Not a proof of irrationality.
"""
from fractions import Fraction as F
from math import factorial
import argparse
import json


def atan_bounds(k, n):
    if not (k >= 2 and n >= 1):
        raise ValueError('Require k >= 2 and n >= 1')
    s = sum((F((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(n)), F(0))
    t = s + F((-1)**n, (2*n+1)*k**(2*n+1))
    return min(s, t), max(s, t)


def bounds(n):
    a, b = atan_bounds(5, n)
    c, d = atan_bounds(239, n)
    e = sum((F(1, factorial(j)) for j in range(n+1)), F(0))
    # e - e_n < (1/n)/n!, by the geometric majorant.
    return 16*a - 4*d + e, 16*b - 4*c + e + F(1, n*factorial(n))


def neighbors(lo, hi):
    # Accelerated Stern-Brocot search, starting at 0/1, 1/0.
    a, b, c, d = 0, 1, 1, 0
    while True:
        m = F(a+c, b+d)
        if m <= lo:
            k = (lo*b-a)//(c-lo*d)
            a, b = a+k*c, b+k*d
        elif m >= hi:
            k = (c-hi*d)//(hi*b-a)
            c, d = c+k*a, d+k*b
        else:
            return a, b, c, d


def verify(lo, hi, a, b, c, d):
    # The entire arithmetic certificate: if a/b < p/q < c/d then
    # q = d*(b*p-a*q)+b*(c*q-d*p) >= b+d, for q > 0.
    if not (b > 0 and d > 0 and b*c-a*d == 1
            and F(a, b) <= lo < hi <= F(c, d)):
        raise ArithmeticError('Invalid certificate')
    return b+d


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--terms', nargs='+', type=int, default=[16, 32, 64, 128, 256, 512])
    parser.add_argument('--json', help='Write certificate integers for independent checking')
    args = parser.parse_args()
    records = []
    for n in args.terms:
        lo, hi = bounds(n)
        a, b, c, d = neighbors(lo, hi)
        D = verify(lo, hi, a, b, c, d)
        ds = str(D)
        print(f'n={n:4d}: q >= {ds if len(ds)<50 else ds[0]+"."+ds[1:16]+"...e"+str(len(ds)-1)} ({len(ds)} digits)')
        records.append(dict(terms=n, a=str(a), b=str(b), c=str(c), d=str(d), minimum_denominator=str(D)))
    if args.json:
        with open(args.json, 'w') as f:
            json.dump(records, f, indent=2)


if __name__ == '__main__':
    main()
