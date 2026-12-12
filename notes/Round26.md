# Round 26 — certificate searches: objects whose exact verification would settle the problem

**Status: no proof of `Irrational (π + e)`.** This round built and ran the searches whose hits would be provable
certificates, with controls, and verified the detection pipeline exactly on a control. Every search found the
controls and nothing involving π.

## 1. What counts as a certificate

* **(C1) A holonomic sequence.** A linear recurrence with polynomial coefficients whose integer solutions give
  either triples (q_n, p_n, s_n) with q_n·e − p_n → 0 and q_n·π − s_n → 0 (type II), or forms
  A_n + B_n·e + C_n·π → 0 fast (type I). Either proves the linear independence of 1, e, π once the limits are
  identified; identification is a finite computation with the recurrence.
* **(C2) An E-function identity.** By Beukers' lifting theorem, any identity putting π (or π times an E-value)
  into the Q̄-span of E-function values, with functions independent of e^z, makes π + e irrational. In Stokes form
  (Round 24): an E-value M in span{1, e, 1/e, cos 1, sin 1} ⊗ {1, π, √π} with a non-zero π- or √π-part.

Both are conjecturally non-existent. They are the only kinds of object I know whose discovery could be pushed
through an exact proof.

## 2. Search S-A (C1): four-term recurrences

`rec3.c`: d(n)·u_{n+1} = a(n)·u_n + b(n)·u_{n−1} + c(n)·u_{n−2}, integer polynomial coefficients, 18 shapes
(degrees up to (3,2,1), (2,3,3); leading coefficient 1 or linear; coefficient ranges 2 to 6; `run3*.sh`). For each
recurrence both directions are computed: the dominant direction of the three fundamental solutions (type II) and
the minimal solution by backward recurrence (type I). A hit is a direction that is a rank-3 rational image of
(1, x, y), entries |·| ≤ 3, for one of 24 triples.

* Recurrences tested: **410,215,094**.
* Hits on the 12 "news" triples — (1, e, π), (1, π, π²), (1, e, log 2), (1, π, log 2), (1, e, γ), (1, π, ζ(3)),
  (1, π, e^π), (1, π, πe), (1, e, πe), (1, e, e^e), (1, π, √π), (1, e+π, eπ): **0**.
* Hits on E-world controls: **644** — (1, cos 1, sin 1) 250, (1, e, e²) 138, (1, e, 1/e) 138,
  (1, I₀(2), I₁(2)) 56, (1, e, √e) 40, (1, e², e⁴) 22.

**Exact verification of the pipeline** (`verify_ctrl.py`, separate code, exact rationals, 300 digits): for the
hit (n−1)·u_{n+1} = −u_n + (n−1)·u_{n−1} + u_{n−2} the forms built from the three fundamental solutions and the
vector (1+e², 1−e², (1−e)²) are 10^(−17.7), 10^(−81.2), 10^(−198.1) at n = 20, 60, 120 while the solutions stay
of size 1. The detector finds real certificates in the exponential world.

Limits: the boxes are small. Natural period-side recurrences have larger coefficients (Aptekarev's recurrence for
Euler's constant has coefficients up to 256 and degree 5), and I have no period-side rank-3 control inside the
boxes, so sensitivity on that side is unvalidated.

## 3. Searches S-B and S-G (C2): is π in the span of E-function values?

* `evalues.py` (lattice reduction at 1,400 digits): 57 hypergeometric E-values at ±1 or ±¼ and the 91 pairwise
  products of 13 of them, against π times the 57 values, and against π², √π multiples. The relation lattice of the
  148 π-free numbers has rank 5, all classical (Kummer's transformation three times, I₀² as a ₁F₂, cos² + sin² = 1).
  Adding the π-multiples adds **no** relation (coefficients up to about 10⁶).
* `stokes_scan.py`, `stokes2.py`: 5,020 and then 32,568 values of ₀F₁, ₁F₁, ₁F₂, ₂F₂, ₂F₃ with rational parameters
  (denominators up to 12), each tested against span{1, e, 1/e, cos 1, sin 1} ⊗ {1, π, √π}. π-free relations
  (elementary values, the controls): 90 and 204. Relations with a π or √π part: **0** (coefficients below 10⁷–10⁸).

## 4. A small unconditional theorem (lean/Transcendence/OneDim.lean, compiled, standard axioms)

With e transcendental (proved in lean/Transcendence/Hermite.lean; a hypothesis in this file):
* `relation_unique`: if β₁π + f(e) and β₂π + g(e) are rational (β's rational, f, g ∈ ℚ[X]) then β₂f − β₁g is constant.
  The space of rational relations between π and ℚ[e] has dimension at most one modulo constants.
* `at_most_one_power`: at most one pair (β, m), β ≠ 0 rational, m ≥ 1, makes β·π + e^m rational. So at most one
  of π + e, π − e, 2π + e, π + e², 3π − e⁵, … is rational.
With the full Lindemann–Weierstrass theorem the same argument gives: at most one pair of non-zero algebraic
numbers (β, α) makes β·π + e^α algebraic. (Not formalised: Mathlib has only the analytic half.)

## 5. The classical method again: the logarithm is inherent

Gelfond's criterion needs smallness ≥ c·degree·size for a dense sequence of polynomials in π. For any scheme in
one variable on integer points with the functions z, e^z, e^{2πiz}:
* the degree in π (or e) of every value is ≥ N, because e^n appears;
* zeros number at most N·T, so smallness is at most N·T·O(1), which forces T ≳ N;
* derivatives of order T of exponentials with frequencies up to ≍ T cost T·log T in size.
So cost/gain ≥ log T for every choice of parameters; binomial bases, cyclotomic variants (e^{2πiz/L}), larger
discs, two-variable product versions and Hermite-type polynomial versions were each checked and either keep the
logarithm or lose a power of N. Round 25's "one logarithm short" is not a matter of tuning.

## 6. What the failures say

Low-complexity holonomic and hypergeometric couplings between e and π do not exist in the ranges searched,
while the same detectors find hundreds of exponential-world certificates. Together with Rounds 24–25 this leaves
no concrete object to construct: a proof needs either a period-side family with factorial arithmetic (never
observed in 1.2·10⁹ recurrences of orders 2 and 3) or a transcendence criterion that beats the logarithm in §5.
