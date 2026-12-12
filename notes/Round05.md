# Round 5 (1 Dec 2026): criteria widened, G-world mixing closed, first positive number

All exponents are eta = -log|L| / log H for the primitive integer form L (H = largest coefficient).

## Run this round

**Interior point and unequal degrees (`grid.py`).** Functions e^{2z} and 6·arcsin z at z = 1/2, with the
e-multipliers given degree m_e and the others degree N, m_e in {0,1,2,3,N/3,N/2,N}, N up to 24.
- (1, e, pi): need eta > 1. Best -0.63 (N = 6, m_e = 0); equal degrees -0.75 -> -0.93.
- (1, e, pi, e·pi): need eta > 2. Best -0.71; equal degrees -0.71 -> -0.92.
- (1, e, theta, e·theta), theta = e + pi (collapses to (1, e)): need eta > 1 with AD - BC != 0.
  Best -0.77; equal degrees -0.86 -> -0.97. AD - BC != 0 in every case.
- Even with a constant e-multiplier (m_e = 0) the heights are large, so the loss is not caused by the
  factorial denominators of the e-polynomials alone.

**Quadratic slack (`slack.py`, part B).** Functions e^{kz}·arctan(z)^j, 0<=k<=K, 0<=j<=J, at z = 1.
Collapse needs eta > K+J. Measured (n = 2, 4, 6): (1,1) -0.31/-0.58/-0.69; (2,1) -0.58/-0.75/-0.83;
(4,1) -0.80/-0.88/-0.92; (3,3) -0.91/-0.95/-0.97. Control with J = 0 (powers of e only): +1.84..+1.96 for K = 2.
Enlarging the grid makes the mixed forms worse, not better.

**Coupled E-world form (`slack.py`, part C).** With N_n/D_n the diagonal Pade approximant of e^z,
evaluate at z = 1 + i·pi, where e^z = -e:  P_n(e, pi) = -e·D_n(1+i·pi) - N_n(1+i·pi).
This is a Gaussian-integer polynomial, degree 1 in e and n in pi.
- n = 10: eta +0.17, |P|^(1/n) = 0.62
- n = 20: eta +0.33, |P|^(1/n) = 0.33
- n = 40: eta +0.43, |P|^(1/n) = 0.17
- n = 80: eta +0.51, |P|^(1/n) = 0.088
First construction in this project containing both constants whose value tends to 0, and it does so
faster than any geometric rate in the degree.

## Reasoned, not run

- **Gap that remains.** The polynomial criterion (integer P_n with |P_n(theta)|^(1/deg) -> 0 and
  P_n(a/b) != 0) needs a polynomial in theta = e + pi alone. The coupled forms are polynomials in e and pi
  separately; under pi + e = r they become polynomials in e of degree n+1, whose smallness contradicts nothing.
- **Combining forms.** Integer combinations of the coupled forms that land in Z[e+pi] can be produced by
  linear algebra, but pigeonhole already gives small polynomials in theta. If pi + e = a/b, every sufficiently
  small one is a multiple of bT - a. A proof needs two small ones with no common rational root, which requires
  explicit structure. This certificate-lattice experiment was not run (needs lattice dimension in the thousands).
- **Gaussian pivot.** Full-line Gaussian integrals give only the product sqrt(pi)·e^(q); finite contours
  bring in erf, as in the closed form of x*. The proposal's own kill-switch applies.
- **Iterated exponential.** The ODE system does not rescue the scheme: F has infinite order, so a Schwarz
  estimate gains only about log log T per forced zero while each integrality condition costs about log T.
- **Dyadic case.** Even "pi + e is not of the form a/2^k" appears to be open: it says the binary digits of
  pi and e are eventually complementary.
