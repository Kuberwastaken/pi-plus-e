# Round 20 — ChatGPT's homogeneous-dynamics bet: implication correct, target is a π-only genericity statement

No proof of `Irrational (π + e)`.

## 1. The implication
H ⇒ the diagonal orbit of the lattice of π diverges on average. Correct, and it follows in two lines from
"e diverges on average" (partial quotients 1, 2n, 1) because the lattices of π = a/b − e and of e are
commensurable with index b². In continued-fraction terms, with N_x(Q) = number of convergents of x with
denominator ≤ Q:

    H  ⇒  N_π(Q) = O_b( log Q / log log Q ).

A typical number has N_x(Q) ≈ 0.8428·log Q (Lévy). What is provable for π today is N_π(Q) ≥ c·log log Q
(from the irrationality measure). So the proposed sufficient target is:

    (F)  N_π(Q)·log log Q / log Q is unbounded.

## 2. The stronger, exact structure behind it (Hurwitz)
Rational Möbius images of e have quasi-periodic continued fractions whose slots are constants or arithmetic
progressions (Hurwitz's theorem, quoted from memory). Verified numerically (`hurwitz.py`, 40,000 digits):

| a/b − e | quasi-period L | onset index | growing slots | growth per period |
|---|---|---|---|---|
| 6/1 | 3 | 2 | 1 | 2 |
| 11/2 | 10 | 6 | 2 | 1 |
| 17/3 | 90 | 15 | 18 | 4 |
| 23/4 | 40 | 25 | 8 | 1 |
| 29/5 | 290 | 77 | 50 | 4 |
| 41/7 | 514 | 149 | 98 | 4, 196, 9604 |
| 59/10 | 328 | 376 | 50 | 1 |
| 293/50 | not visible in 42,701 terms | | | |

The onset index grows like 3b². So:

    (G)  H ⇒ the continued fraction of π is eventually quasi-periodic with arithmetic-progression slots;
         in particular, for every M the set of indices k with a_k(π) ≤ M is eventually periodic.

(G) is the weakest natural statement about π alone that would finish: "the continued fraction of π is not
Hurwitzian". (F) is a corollary of (G). With b ≥ 10^100014 the structure would begin near index 10^200028.

## 3. The adversarial test ChatGPT asked for (dyn.py, 50,000 digits)
Density of convergents n(T)/T for ln q ≤ T (generic value 0.8428):

| x | T=100 | T=1000 | T=10000 | T=30000 |
|---|---|---|---|---|
| π | 0.810 | 0.849 | 0.849 | 0.845 |
| e | 0.790 | 0.535 | 0.396 | 0.351 |
| 41/7 − e | 0.760 | 0.866 | 0.683 | 0.611 |
| 293/50 − e | 0.800 | 0.847 | 0.857 | 0.918 |
| 920/157 − e | 0.790 | 0.819 | 0.849 | 0.841 |

The translate 920/157 − e, which agrees with π to 5 digits, is indistinguishable from π in this statistic
through denominators of 13,000 digits, and 293/50 − e is even denser. Divergence appears only when the e-index
n is much larger than b². No finite computation on π can bear on (F) or (G).

## 4. The theta-function step adds nothing
The Poisson identity is correct. The resulting sum Σ w(m,q)·e(π·m·q) is large exactly when many q ≤ e^s have
‖qπ‖ ≲ e^{−s}; bounding it IS bounding the number of good approximations. Cancellation in exponential sums
with a fixed frequency x is controlled by the rational approximations of x, which is the unknown.

## 5. Assessment
* Credit: this is not a restatement. (F) and (G) are statements about π alone that are expected to be true and
  that imply the target. That is a different kind of target from Rounds 11–18.
* But nothing is known about any infinite set of partial quotients of π. The methods of homogeneous dynamics give
  results for almost every point, for algebraic points, or for averages over families; none applies to one
  transcendental constant. A proof of (F) would be a major theorem about π in its own right.
* Relation to earlier cracks: (G) says π is not a limit of products of unimodular integer-polynomial matrices
  of factorial growth; such limits are ratios of E-function-type values, so (G) is a concrete face of "π is not
  in the field of E-values".
* The "p-adic specialization results at the end of Round 18" were not in the file I was given; I have not seen
  them and cannot audit them.

Score: 4/10. −4 no tool reaches a single transcendental point; −1 the theta/Poisson step is empty;
−1 presented as an entry point when the adversarial family shows no finite scale can discriminate.
