"""Lemma B (divisibility / gap principle).  A = t^a (1-t)^b A1, A1 in Z[t]  ==>  b! | alpha(A),  a! | beta(A).
Proof: alpha(A) = sum_k (-1)^k A^(k)(1); A^(k)(1) = 0 for k < b and A^(k)(1) = k! * [(t-1)^k]A in k! Z for k >= b. Same at 0.
Consequence: in a 'flat' family R = t^a(1-t)^b (e^t (1+t^2) A1 + P~) either X = 0 or |X| >= b!, while
4Y = Re( i^a (1-i)^b P~(i) ) is divisible by 2^floor(b/2) only.
"""
import random
from math import factorial, comb
from core import *
random.seed(1)
ok = True
for _ in range(300):
    a, b = random.randint(0, 9), random.randint(0, 9)
    A1 = [random.randint(-9, 9) for _ in range(random.randint(1, 7))]
    A = pmul(pmul([0] * a + [1], [(-1) ** k * comb(b, k) for k in range(b + 1)]), A1)
    X, beta = e_part(A)
    ok &= (X % factorial(b) == 0) and (beta % factorial(a) == 0)
print("Lemma B verified on 300 random kernels:", ok)
