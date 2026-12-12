# Round 9 — two outside proposals tested; hand-off corrected

No proof.

## Corrections accepted (ChatGPT, all valid)
* HANDOFF v1 said all four sub-claims are equivalent to Q-independence of 1, e, π. Wrong: S1 (digits) and S3 (small
  polynomials) are equivalent to irrationality of π+e; S2 (shift) needs the stronger independence; S4 is only sufficient.
* HANDOFF v1 called the distance inequality "equivalent" to the digit statement. It is only sufficient
  (x = cosh 1 − 1 satisfies ‖m!x‖ ≤ (m+2)/(m+1)² for all m, yet e + x is transcendental).
  Fixed by a compiled theorem for the exact digit form: `lean/Criteria/Digits.lean`
  (`digit_of_rational`, `irrational_pi_add_e_of_digits`; standard axioms).
* Fixed-degree criterion: in coordinates (X, T) = (e, e+π) the bar is the degree in X only, not the total degree.
  Valid refinement; no measured construction lies in that class (the 1+iπ forms have X-degree n+1).

## ChatGPT's 3-adic branch
Verified (`padic.py`): (4+3i)^5 = −3116−237i; G(z) = 5·atan(3z/4) − atan(237z/3116) has G(1) = π over R and 0 over Q_3;
exp_3(3) ≡ 4 mod 9 is not a cube, so exp_3(3) − r³ ≠ 0 for every rational r.
Why it does not help:
* The proposed bridge "real zero ⇒ 3-adic zero" fails inside the same function system: K(z) = cos(G(z)) + 1 has
  rational Taylor coefficients, K(1) = 0 over R (Euler's identity) and K(1) = 2 over Q_3
  (`padic_output.txt`: real partial sums → 0, v_3(partial sum − 2) → ∞).
* Known theory (Bombieri–André global relations) restricts relations holding at ALL places; a relation at one place is free.
* Non-vanishing was already free (lean/Criteria/LeadCoeff.lean). The binding constraint is integrality against smallness, and
  the author's own table shows truncation loses by thousands of orders of magnitude.
* Vargas-Montoya (arXiv:2502.00768) is about algebraic independence of functions over p-adic analytic elements, not values.

## Neon's three directions
1. G_a × G_m × E^♮ (CM curve): Hom(G_m, E) = 0, no point of the lattice couples the factors, so zero estimates
   factor. Under the hypothesis e would be a quadratic polynomial in periods of E (Legendre); refuting that is algebraic
   independence of e, π, Γ(1/4) — stronger than the target and open. Argued on structure; the Philippon–Waldschmidt
   exponent was not computed.
2. Generating function of ⌈m!π⌉: under the hypothesis it equals (r − e^z)/(1−z) + polynomial, which is S1 coefficient by
   coefficient. frac(m!π) has no generating identity, so every functional of it is as unknown as the digits.
3. Wider E-function identity search (`elift.py`): 52 Q-independent E-values (exponentials, Bessel J/I, Si, Ein, 1F1 and
   0F1 with rational parameters, Struve, some products), relation A(ξ) + π·B(ξ) = 0 with integer linear A, B, 5200 bits:
   shortest vector has height 10^15.3 against 10^15.1 expected by chance. No relation. Control with π := 22/7 − e: detected.
