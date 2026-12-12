# Results

Everything here was produced between 30 Nov and 13 Dec 2026. θ = π + e; H is the hypothesis θ = a/b.
**None of it proves that θ is irrational.** See `POSTMORTEM.md` for what did.

Lean results: Lean 4.33.1, Mathlib `0df444a`, no `sorry`, no `native_decide`, no added axioms. All 27 files were re-compiled
in their current locations on 13 Dec 2026, and the axiom report of every theorem lists only `propext`,
`Classical.choice`, `Quot.sound` (log: `lean/COMPILE_LOG.txt`). File-by-file index: `lean/README.md`.

## A. Unconditional theorems (Lean)

| # | Statement | Theorem | File |
|---|---|---|---|
| A1 | H ⇒ b ≥ a 251-digit number (so b > 10^250); rungs at 10, 21, 31, 51, 101 digits | `PiPlusE.den_ge_d500` … `den_ge_d20` | `lean/PiPlusE/Basic.lean` |
| A2 | No integer relation A·e + B·π + C = 0 with \|A\|, \|B\| ≤ 10^163 except the zero relation | `PiPlusE.no_relation_height` | `lean/Bounds/HeightIndep_500.lean` |
| A3 | At most one rational s makes e + s·π rational; if one exists, max(\|num s\|, den s)·den(e + sπ) > 10^163 | `exceptional_slope_unique`, `exceptional_slope_height` | same |
| A4 | e is transcendental (Hermite), from Mathlib's Lindemann–Weierstrass analytic lemma | `Hermite.transcendental_exp_one` | `lean/Transcendence/Hermite.lean` |
| A5 | π + e or π·e is irrational (indeed transcendental) | `Hermite.irrational_add_or_mul`, `transcendental_add_or_mul` | same |
| A6 | e is not a quadratic irrational (Liouville 1840); θ or π·e is irrational, and likewise with π/e, π + 1/e, π² + e² in place of π·e | `R5Wild.exp_one_not_quadratic`, … | `lean/Transcendence/R5_Liouville.lean` |
| A7 | At least one of π + e, π − e is irrational | `PiPlusE.irrational_pi_add_e_or_pi_sub_e` | `lean/PiPlusE/Basic.lean` |
| A8 | Given only that e is transcendental: rational relations β·π + f(e) ∈ Q form a space of dimension ≤ 1 modulo constants; at most one pair (β, m) has β·π + e^m rational | `OneDim.relation_unique`, `at_most_one_power`; `Hermite.unique_exceptional` | `lean/Transcendence/OneDim.lean`, `Hermite.lean` |
| A9 | Explicit Padé integers with \|Q_n·e − P_n\| ≤ 3/(4^n·n!); recurrence; e irrational; under H, b·Q_n·π is within 3b/(4^n n!) of an integer for all n | `Pade.exp_one_approx`, `pi_inherits`, `rec_Q`, `rec_P` | `lean/Pade/Pade.lean`, `ZeroOne.lean` |
| A10 | Rigidity: if n·‖B_n·x‖ → 0 along e's Padé denominators then x ∈ Z + Z·(e−1)/2; sharp constant 1/4 | `forward_rigidity`, `rigid_iff`, `gap_quarter`, `quarter_sharp` | `lean/Pade/R3_Rigidity.lean`, `M5_GapQuarter.lean` |
| A11 | \|N·e − M\| ≥ 1/((N+1)(N−1)!) for integers N ≥ 1, M | `R15.exp_one_measure` | `lean/Criteria/Limit.lean` |
| A12 | A kernel-checked numerical instance with no digits of π or e used: 0 < 1512·θ − 8860 ≤ 133/715 | `PosKernel.certified_form_14` | `lean/PositiveKernel/PositiveKernel.lean` |
| A13 | Closed-form integral: for all real q and polynomials U, ∫₀¹ P·(e^t + 4/(1+t²)) dt = q·θ − (q + 9U(0) + 5U′(0)) | `FreeFamily.integral_free` | same |

## B. Equivalences and criteria (Lean): each reduces the target to another open statement

| # | Statement | Theorem | File |
|---|---|---|---|
| B1 | **θ irrational ⟺ arbitrarily small positive two-kernel certificates exist** (both directions) | `TwoKernel.iff` | `lean/PositiveKernel/TwoKernelLift.lean` |
| B2 | **1, e, π Q-independent ⟺ for every B ≥ 1, B·Q_n·π is ≥ 1/(8n+8) from Z for infinitely many n** | `Pade.linIndep_iff_far` | `lean/Pade/ZeroOne.lean` |
| B3 | Infinitely many factorial-base digits of π different from n − 2 ⇒ θ irrational; under H every digit past b equals n − 2 | `R9.irrational_pi_add_e_of_digits`, `digit_of_rational` | `lean/Criteria/Digits.lean` |
| B4 | Under H, b divides the top coefficient of every integer polynomial W with \|W(θ)\|·b^deg W < 1 | `PiPlusE.den_dvd_lead_of_small`, `irrational_of_small_polys` | `lean/Criteria/LeadCoeff.lean` |
| B5 | Shift criterion (N_k·π and (N_k+1)·e both → Z) and sharp factorial criterion | `R8.irrational_pi_add_e_of_shift`, `…_factorial_sharp` | `lean/Criteria/R8.lean` |
| B6 | Limit-point, fixed-gap, measure, primal and dual form criteria | `R15.irrational_pi_add_e_of_limit_point`, … (13 theorems) | `lean/Criteria/Limit.lean` |
| B7 | Positive single-kernel certificates ⇒ A·e + B·π irrational on a cone of integer pairs; the whole programme ⟸ a statement about fract(q·e) + fract(q·π) | `FreeFamily.irrational_combo_of_free`, `EndState.irrational_pi_add_e_of_fract` | `lean/PositiveKernel/Cone.lean` |
| B8 | Certificates ⇒ irrationality, in Bernstein, kernel and free-family forms | `PosKernel.irrational_pi_add_e_of_certificates`, `FreeFamily.irrational_pi_add_e_of_free` | `lean/PositiveKernel/PositiveKernel.lean` |
| B9 | Same-sign, coprime-consecutive, rough-denominator, reflection and simultaneous-approximation criteria | see index | `lean/Criteria/R4_SameSign.lean`, `R1_HermitePade.lean`, `M3_Reflection.lean`, `lean/PiPlusE/Basic.lean` |

B3 is one direction only. The full equivalence is due to R. Yu (arXiv:2606.17303, June 2026) and is not
formalised here; earlier notes in `docs/` call B3 "equivalent", which is true mathematically but overstates the Lean.

## C. Conditional theorems (Lean): a classical theorem enters as a named hypothesis

| # | Hypothesis (stated as a `Prop`, not proved here) | Conclusion | File |
|---|---|---|---|
| C1 | Nesterenko: e^π is transcendental over Q(π) | any Q-linear relation among 1, e, π makes e^e transcendental over Q(e); "θ irrational or e, e^e algebraically independent" | `lean/Transcendence/AlgIndep.lean`, `Dichotomy.lean` |
| C2 | Baker (exp form): e^{α+βπ} transcendental for algebraic α ≠ 0, β | a relation among 1, e, π makes e^{β·e} transcendental for every algebraic β ≠ 0 | `lean/Transcendence/BakerDichotomy.lean` |
| C3 | Baker (log form): 1, π, log α Q-linearly independent | π + e and e + log α are not both rational | same |
| C4 | Gelfond: e^π is transcendental | π/e ∈ Q ⇒ e^e transcendental; π·e ∈ Q ⇒ e^{1/e} transcendental | `lean/Transcendence/Dichotomy.lean` |
| C5 | `AlgebraicIndependent ℚ ![e, π]` (OpenAI's Dec 2026 statement) | θ, π·e, π − e irrational | `lean/Bridge/FromAlgebraicIndependence.lean` |

## D. Certified numerics (Arb ball arithmetic via python-flint; not Lean)

| Statement | Script |
|---|---|
| H ⇒ b ≥ 10^100014 | `experiments/01-denominator-frontiers/Round19-height-independence/frontier.py` |
| No relation A·e + B·π + C = 0 with \|A\|, \|B\| ≤ 10^99996 | `…/Round22-relation-frontier/frontier2.py` |
| No polynomial relation P(π, e) = 0 of degree ≤ 2 / 3 / 4 / 6 / 8 with coefficients ≤ 10^166665 / 10^49998 / 10^26665 / 10^7140 / 10^2219 | `…/Round23-polynomial-relation-frontier/algfront.py` |

## E. Measured negatives with controls

| Search | Size | Hits on π-type or mixed targets | Control hits |
|---|---|---|---|
| Polynomial continued fractions, low degree (Round 22) | 1.3·10⁸ | 0 on α·e + β·π, e·π, π/e and 40 others | e, π, log 2, Catalan, e^π all found |
| Factorial-rate continued fractions (Round 25) | 795,576,954 | 0 on 58 π-type constants | 1,339, all exponential-world |
| Four-term recurrences, both approximation types (Round 26) | 410,215,094 | 0 on 12 triples such as (1, e, π) | 644; one verified exactly to 10⁻¹⁹⁸ |
| π against E-function values and products (Round 26) | 148 values at 1,400 digits, then 32,568 hypergeometric values | 0 relations involving π or √π | 5 classical identities; 204 π-free relations |
| Catalan-type contact determinants, four designs (Round 24) | to n = 64 | p₆₄(θ) ≈ 10^3663 (needs to be small) | same code gives 10^−2360 for e + 1/e |
| Mixed Hermite–Padé forms in e and π (Rounds 3–6, 15) | many shapes | exponent −0.6 … −1.0: no cancellation | a π-only control does as well |

One period-side gap: the recurrence boxes in the last two searches are too small to contain the known
recurrences for π-type constants, so those searches have no positive control on the period side.

## F. Structural findings (argued in the notes, not formalised)

* **Invariance test.** If π = r − e, every approximation property of π is a legal property of e; theorems of
  Roth, Schmidt or Ridout type allow the exceptional plane. (`notes/Round22.md`)
* **Completeness of certificates.** By B1, a positivity certificate exists for every true inequality q·θ > m, so
  studying which certificates exist carries no information. (`notes/Round15-lift.md`)
* **Direct sums.** Any positive measure of the form (e-part) + (π-part) proves simultaneous approximation with
  exponent ceiling 1/2, not the target. (`notes/Round14.md`)
* **The twin test.** e^{3x} − e·e^{2x} vanishes at 1 with no hypothesis; a lifting argument that does not fail on
  it proves nothing. (`notes/Round18.md`)
* **Under H the continued fraction of π is Hurwitzian** from about index 3b², and rational translates of e imitate
  π at every computable scale. (`notes/Round20.md`)
* **Contact determinants factor** as det K₁·det K₂·det(θ − X_e − X_π); smallness is geometric, denominators are
  factorial. (`notes/Round24.md`)
* **The Gelfond–Lang count** for z, e^z, e^{2πiz} over Q(i, π) is short by one logarithm. (`notes/Round25.md` §4)

## What is and is not new

Classical, formalised here: A4, A6 (Hermite, Liouville); the Padé approximants in A9. Folklore or known, formalised
here: A5, A7, C1–C4. Priority elsewhere: B3 (R. Yu). To my knowledge new as formal statements, though elementary:
A2, A3, A8, A10, B1, B2, B7. None of these was checked against the literature by a specialist.
