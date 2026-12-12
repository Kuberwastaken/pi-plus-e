"""Exact evaluation of int_0^1 P(t)/(1+t^2)^(c+1) dt = rat + ypi*pi + yln*ln2   (P in Q[t]).

P = sum_j (u_j + v_j t)(1+t^2)^j.
J_k = int_0^1 dt/(1+t^2)^k :  J_1 = pi/4,  J_{k+1} = 1/(2k 2^k) + (2k-1)/(2k) J_k.
L_k = int_0^1 t dt/(1+t^2)^k: L_1 = ln2/2, L_k = (1-2^(1-k))/(2(k-1)).
"""
from fractions import Fraction as Fr
from functools import lru_cache
from math import comb
from core import pdivmod_1pt2, pint01, pmul, ptrim


@lru_cache(None)
def J(k):
    """returns (rational part, pi coefficient)."""
    if k == 1:
        return Fr(0), Fr(1, 4)
    r, p = J(k - 1)
    kk = k - 1
    return Fr(1, 2 * kk * 2 ** kk) + Fr(2 * kk - 1, 2 * kk) * r, Fr(2 * kk - 1, 2 * kk) * p


def Lk(k):
    assert k >= 2
    return (1 - Fr(1, 2 ** (k - 1))) / (2 * (k - 1))


def digits(P, upto):
    """(1+t^2)-adic digits (u_j, v_j) for j=0..upto-1 and the remaining quotient."""
    ds = []
    Q = list(P)
    for _ in range(upto):
        Q, s0, s1 = pdivmod_1pt2(Q)
        ds.append((s0, s1))
    return ds, Q


def kint(P, c):
    """int_0^1 P/(1+t^2)^(c+1) -> (rat, ypi, yln)."""
    ds, Q = digits(P, c + 1)
    rat = pint01(Q) if Q else Fr(0)
    ypi = Fr(0)
    yln = Fr(0)
    for j, (u, v) in enumerate(ds):
        k = c + 1 - j
        r, p = J(k)
        rat += u * r
        ypi += u * p
        if k == 1:
            yln += Fr(v, 2)
        else:
            rat += v * Lk(k)
    return rat, ypi, yln
