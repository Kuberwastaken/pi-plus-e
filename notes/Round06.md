# Round 6 — calibration, and two proposals closed on paper

No proof. `r6.py` / `output.txt` hold the numbers.

## 1. Retraction: the +0.5 exponent of Round 5 is not a coupling of e and pi
Pade of e^z at z = i*pi (a polynomial in pi ALONE) has eta = +0.23, +0.37, +0.46, +0.53
at n = 10, 20, 40, 80 — slightly better than the 1+i*pi form (+0.17 ... +0.51).
The 1+i*pi form is "e ~ rational function of pi" obtained from e^{i pi} = -1 and the addition law.

## 2. The trivial baseline is eta = +1
(q1 e - p1)(q2 pi - p2) from separate continued fractions gives eta = 1.00 in (1, e, pi, e*pi),
and the same holds in every fixed total degree. Nothing built in Rounds 3-6 reaches it at fixed degree.

## 3. Bar for any form (collapse criterion, total-degree version)
If pi + e = a/b, a form F in Z[e, pi] of total degree d becomes a polynomial in e of degree <= d with
denominators b^d. Hermite/Mahler's measure for e then forces F to be divisible by bX + bY - a as soon as
eta > d (d fixed). So: fixed total degree d, eta > d, F with no factor of that shape => irrational.
Dirichlet allows d(d+3)/2, so the required fraction is 2/(d+3). Degree 1 version:
forms a + b e + c pi with b != c and |L| * H * log H / log log H -> 0 suffice
(i.e. beat e's own convergents by an unbounded factor).

## 4. Neon's Hermite basis (1, e^z, ..., e^{Dz}) at z = 1 + i*pi
Raw eta peaks near 1.5 (D = 6, n = 48); needed D + n = 54. Ratio 1-5 %, falling with n.
Asymptotically eta <= about min(D, 0.6 log n): the degree in pi must exceed D for the remainder to be
small at all, and every power of pi is a new number. A Siegel-lemma construction in the same function
ring gives at most about D/2. This closes one-variable exponential constructions, including
"several directions j + i k pi", at the paper stage.

## 5. ChatGPT's algebra — confirmed
D_n N_{n+1} - D_{n+1} N_n = 2 (-1)^n z^{2n+1} (checked n = 0..4).
Consequence it did not draw: Re P_n, Im P_n, Re P_{n+1}, Im P_{n+1} have no common zero, the ideal is (1)
(Groebner basis [1] for n = 1, 2). "Landing in Z[e+pi]" is therefore no constraint at all; only the size of
the cofactors matters. Conjugate resultants (user's run, n <= 20): eta -> -0.93, i.e. no cancellation.

## 6. Certificate lattice — why it was not run
A W in Z[T] whose smallness at e+pi is explained by Pade forms at 1+i*pi and its conjugate is
automatically just as small at -e and e-pi (the other points where the two exponential curves meet).
Such W may exist, but one W proves nothing: under the hypothesis it is a multiple of bT - a.
Two coprime ones are needed, and the construction has no operation (derivative, shift) that maps
explained-small W to explained-small W.


> ERRATUM (Round 8): §2 "trivial baseline +1" is wrong for d ≥ 2 and the "needed" bars are understated. See docs/ERRATA-rounds-6-7.md.
