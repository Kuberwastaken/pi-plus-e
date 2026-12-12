# Round 22 — bold hypotheses, run to the end

No proof of `Irrational (π + e)`. Four results, in decreasing order of interest.

## 1. A dichotomy between two famous open problems (Dichotomy.lean)

**Theorem.** If 1, e, π are linearly dependent over Q (in particular if π + e is rational), then e^e is
transcendental; in fact e and e^e are algebraically independent, and so are e, e^e, Γ(1/4).

Proof. From A·e + B·π = C with integers, B ≠ 0 (and A ≠ 0 since π is irrational): e^{Bπ} = e^C·(e^e)^{−A}, and
e = (C − Bπ)/A ∈ Q(π). If e^e were algebraic, e^π would be algebraic over Q(π), contradicting Nesterenko's theorem
(1996) that π and e^π are algebraically independent. ∎

Equivalently: **at least one of "π + e is irrational" and "e^e is transcendental" is true.** Both are open.
Companions that need only Gelfond's theorem (e^π transcendental):
* π/e rational ⇒ e^e transcendental;      * π·e rational ⇒ e^(1/e) transcendental.

Lean status: the three implications are machine-checked with Gelfond's and Nesterenko's theorems as explicit
hypotheses (`Dichotomy.Gelfond`, `Dichotomy.Nesterenko`; Mathlib does not contain them). Standard axioms, no sorry.
I have not found this stated in the literature; it is an easy corollary and I make no novelty claim.

## 2. A zero–one law for the Padé denominators of e (ZeroOne.lean, fully machine-checked)

Q_n = 1, 1, 7, 71, 1001, 18089, … are the Padé denominators of e.
* `Pade.rec_Q`, `Pade.rec_P`: Q_{m+2} = (4m+6)·Q_{m+1} + Q_m, same for P (proved from the integral, then
  transferred to integers by the irrationality of e).
* `Pade.irrational_exp_one`: e is irrational (self-contained; Mathlib has no such lemma at this revision).
* `Pade.rigidity`: for any real x and integer B, if B·Q_n·x is within 1/(8n+8) of an integer for all n ≥ m, then
  4·B·x ∈ Z + Z·e exactly.
* `Pade.linIndep_iff_far`: **1, e, π are Q-linearly independent ⟺ for every B ≥ 1, the numbers B·Q_n·π are at
  distance ≥ 1/(8n+8) from Z for infinitely many n.**
* `Pade.irrational_pi_add_e_of_far`: the right-hand side implies the target.
There is no middle ground: the distances are either ≥ 1/(8n+8) infinitely often or ≤ C/(4^n·n!) forever.
This replaces last round's threshold 3B/(4^n·n!) by 1/(8n+8) and makes the statement an equivalence.

## 3. A large continued-fraction search with working controls (pcf.c)

Hypothesis tested: some polynomial continued fraction a(0) + b(1)/(a(1) + b(2)/(…)), deg a ≤ 2, deg b ≤ 4,
coefficients |a_i| ≤ 6, |b_i| ≤ 4, converges to a Möbius image (integer coefficients up to 4) of an open
"mixed" constant. 129,669,408 fractions, 89,335,100 convergent to 18 digits, 186,080 target values from 69
constants.
* Controls found: e (104), e² (74), √e (22), π (58), log 2 (22), Catalan (4), tan 1 (44), I₁(2)/I₀(2) (110),
  e·E₁(1) (26), Ramanujan's √(πe/2)·erfc(1/√2) (8), √π·erf(1) (2), e^π through 2·coth(π/2) (4), √2, φ.
* Open targets: **zero hits** for α·e + β·π (all coprime 1 ≤ α ≤ 4, |β| ≤ 4), e·π, π/e, e + π², e² + π, e² + π²,
  e·π², π·e², e + log 2, e·log 2, e + ζ(3), e·ζ(3), e + Catalan, e + γ, π + γ, e + √π, e^e, π^e, cos e, sin e, …
Reading: second-order recurrences reach confluent-hypergeometric values, where π and e meet only inside
products with erf/erfc. Sums of an e-type and a π-type number do not occur in this range.
(A first run had a table-lookup bug that produced 20,408 false hits for one constant; fixed and rerun.)

## 4. Frontier (frontier2.py; Arb + LLL certificate, not Lean)
No relation A·e + B·π + C = 0 with |A|, |B| ≤ 10^99996 (300,000 digits). Lean-checked value remains 10^163.

## 5. Why approximation theory can never decide this, stated cleanly
If π = r − e with r rational, then every property of π that is invariant under rational affine maps and is
legal for e is automatically consistent. Roth-, Schmidt- and Ridout-type theorems all allow an exceptional
rational subspace; under H the good simultaneous approximations (q, p₁, p₂) to (e, π) lie in the plane
p₁ + p₂ = r·q, which is such a subspace. So no theorem of that family, however strong, separates H from its
negation: the proof must use that π is a period and e an exponential value.

The power-scale form of the target: writing ω(e, π) for the exponent of simultaneous approximation,
* H (or any relation) ⇒ ω = 1;   typical pairs have ω = 1/2;   what is provable today is ω ≤ 1 + ε.
So "ω(e, π) < 1" would finish, with room of a full power — but by the paragraph above it cannot come from
approximation arguments alone.

## 6. Other hypotheses pursued this round and where they ended
* Three functions z, e^z, e^{2πiz} over K = Q(π) (closed under d/dz because 2πi ∈ K), values in K at all integers
  under H: this is the (d, ℓ) = (2, 1) case of the Brownawell–Waldschmidt counts, 2 < 3. Exponent-level failure.
* Rank-2 lattice Z + 2πiZ where (z, e^z) take values of degree ≤ 1 in e under H, with Mahler's sharp measure
  for e: lower-bound exponent S^{3/2}·log S against an analytic gain S·log S. Fails by √S.
* Nesterenko at q = 1/e and its modular transform q′ = e^{−4π²}: gives trdeg Q(e, E₂, E₄, E₆ at 1/e) ≥ 3
  unconditionally; under H the transformed values lie in the same field; no contradiction.
* Six exponentials, strong six exponentials: under H the set of z with e^z algebraic over Q(e) is still
  Q + Q·iπ, and no rank-one 2×2 matrix with independent rows and columns has entries there.
* q-analogue (π_q = (1−q)θ₃(q)², e_q): the naive proof meets the same denominator mismatch; not pursued.
* The "exceptional line": D = {algebraic t : e^t and π algebraically dependent} is a Q-vector space of
  dimension ≤ 1 (Lindemann–Weierstrass). Exhibiting one irrational algebraic t in D would prove e and π
  algebraically independent; Schanuel predicts D is empty.

## 7. Score for this round: 4/10
−4 the target is untouched; −1 the zero–one law is an equivalence, not leverage; −1 the dichotomy trades one
open problem for another. Credit: two clean theorems with machine-checked reductions, a real negative
experiment with controls, and a precise reason why a whole family of methods cannot work.
