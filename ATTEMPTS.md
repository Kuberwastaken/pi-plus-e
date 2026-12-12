# Every attempt, by kind

θ = π + e; H is the hypothesis θ = a/b. "Exponent" means the measured decay rate of a form against its
height; a proof needs it positive and it never was. Rounds are numbered in the order they happened
(`TIMELINE.md`); notes for round N are `notes/RoundNN.md`. Old paths that appear inside scripts are resolved by
`docs/PATHS.md`.

Verdict key: **dead** = failed a quantitative test; **circular** = shown equivalent to the target or to
something harder; **null** = a search with working controls found nothing; **kept** = produced a theorem.

## 1. Finite verification: how far can H be pushed back?

| Attempt | Outcome | Where |
|---|---|---|
| Farey bracket around certified digits of π and e, checked in Lean at 20 … 500 digits | **kept**: b > 10^250 | `lean/PiPlusE/Basic.lean`; generators in `experiments/01-denominator-frontiers/ladder-witnesses/` |
| Height-bounded independence of 1, e, π in Lean | **kept**: no relation up to 10^163 | `lean/Bounds/HeightIndep_500.lean`; Round 19 |
| Arb ball arithmetic with LLL-reduced lattices | **kept** (not Lean): b ≥ 10^100014; relations to 10^99996; polynomial relations to degree 8 | `experiments/01-denominator-frontiers/` |

No finite computation can prove irrationality; these only bound the hypothetical denominator.

## 2. Mixed Hermite–Padé forms and determinants

The idea: build integer forms in 1, e, π (or polynomials in θ) that are small for a structural reason.

| Attempt | Outcome | Where |
|---|---|---|
| Shared-denominator Hermite–Padé for e and π (Hunt R1) | **dead**: heights ≈ exp(cN²), both errors grow; factorial and lcm denominators are divisible by every b | `notes/Round00-01-original-readme.md`; `lean/Criteria/R1_HermitePade.lean` |
| Extend the μ(π) interpolation-determinant method (Hunt R2) | **dead**: needs w·λ² > ≈225, e-type approximations give < 4 | same; `lean/Criteria/R2_Determinant.lean` |
| Catalan-style mixed determinant, closed form for x* (Round 3) | **dead** | `notes/Round03.md`; `experiments/02-…/Round03-mixed-determinant/` |
| Type-I forms including e·π (Round 4) | **dead** | `notes/Round04.md`; `…/Round04-type-I-forms/` |
| Interior and unequal-degree grids, quadratic slack (Round 5) | **dead**; a positive headline was retracted in Round 6 | `notes/Round05.md`; `…/Round05-degree-and-slack-grids/` |
| Padé of e^z at 1 + iπ; Hermite basis (1, e^z, …, e^{Dz}) at 1 + iπ; directions j + ikπ (Round 6) | **dead**: a π-only control does equally well, so e's arithmetic is not used | `notes/Round06.md`; `…/Round06-pi-only-control/` |
| Resultants and elimination between small forms (Round 6) | **dead**: exponent → −0.93 | `notes/Round06.md` |
| Hermite–Padé mixing e^z with arctan, arcsin, log (Rounds 3–6) | **dead**: exponent −0.6 … −0.97 | notes above |
| Explicit degree-0 family W = Σ(−1)^k A_k ρ^(k)/k! (Round 10) | **dead**: \|W(θ)\| ≥ 10^2.8 and growing | `notes/Round10.md`; `…/Round10-anisotropic-family-and-zero-count/aniso.py` |
| Explicit two-kernel and Hermite–Padé families with conditions at ±i; free multipliers; product family (Round 15) | **dead**: coefficient ratio X/Y ≍ (p+q)!²/(p!q!) in every shape; product family is simultaneous approximation again | `notes/Round15-explicit.md`; `…/Round15-explicit-families/` |
| Audit of an outside certificate set and of the archive `highreading/e-plus-pi-open-research` (Round 15) | **dead**: best exponents −0.83 and −0.997; direct-sum weights only | `notes/Round15-audit.md`; `…/Round15-audit-of-outside-certificates/` |
| Interpolation determinant with 7-adic divisors, greedy columns, merged estimates (ChatGPT Round 22; audited in Round 23) | **dead**: the method needs approximations to π at a fixed exponent > 2, which H does not supply; congruences verified and sharpened | `notes/Round23.md`; `…/Round23-interpolation-determinant-audit/` |
| Catalan-type contact determinants in four designs (Round 24) | **dead**: determinant factors as det K₁·det K₂·det(θ − X_e − X_π); p₆₄(θ) ≈ 10^3663 while the same code gives 10^−2360 for e + 1/e; re-implemented independently | `notes/Round24.md`; `…/Round24-catalan-type-determinants/` |
| Lattice combinations landing in Z[θ] (Round 7) | **circular**: small polynomials exist by counting; excluding the root a/b is the continued fraction of θ | `notes/Round07.md` |

## 3. Positive-kernel certificates (Rounds 11–15)

The idea (from ChatGPT, Round 11): a polynomial P > 0 on (0,1) with ∫P·(e^t + 4/(1+t²)) = q·θ − m certifies
0 < q·θ − m; arbitrarily small certificates prove irrationality.

| Attempt | Outcome | Where |
|---|---|---|
| Framework verified, linearised in a Bernstein-type basis; lattice search (Round 11) | certified forms down to 10^−14.5 at degree 32, no family | `notes/Round11.md`; `experiments/03-…/Round11/` |
| Certificates ⇒ irrationality in Lean; a kernel-checked instance (Round 12) | **kept** | `lean/PositiveKernel/PositiveKernel.lean`; `notes/Round12.md` |
| Siegel's lemma on t^m(1−t)^m·Π; even polynomials only; quadratic congruence in a small box (Round 12) | **dead**: short solutions are trivial; none to degree 96 | `experiments/03-…/Round12/` |
| Free family with the arithmetic conditions solved in closed form (Round 13) | **kept** (identity), no small members | `lean/PositiveKernel/PositiveKernel.lean` (`FreeFamily`); `notes/Round13.md` |
| Frobenius (p-adic) structure of moment denominators; carry algorithm; Rodrigues determinant (ChatGPT Round 13) | **dead**: a rational control has the same cancellations; +1375 at order 20 | `notes/Round13.md`; `experiments/03-…/Round13/verify_frob.py` |
| Padé and Gauss quadrature for the positive measure; kernels t^n(1−4t)^n (ChatGPT Round 11) | **dead**: +608 at order 16 | `notes/Round11.md` |
| Classification of the whole programme (Round 14) | **circular**: each certificate is an integer q with fract(q·e) and fract(q·π) small together; brute force over q matches every certificate | `lean/PositiveKernel/Cone.lean`; `notes/Round14.md`; `experiments/03-…/Round14/` |
| Two-kernel family (Round 15) | **circular**, machine-checked both ways: `TwoKernel.iff` | `lean/PositiveKernel/TwoKernelLift.lean`; `notes/Round15-lift.md` |

## 4. Reformulations and criteria

| Attempt | Outcome | Where |
|---|---|---|
| Dominance, simultaneous-approximation and factorial criteria (Round 0) | **kept**; the dominance criterion restates the target | `lean/PiPlusE/Basic.lean` |
| Rigidity of approximations along e's Padé denominators (Hunt R3; Round 2) | **circular**: any incompatible property of π is equivalent to Q-independence of 1, e, π | `lean/Pade/R3_Rigidity.lean`, `M5_GapQuarter.lean` |
| Same-sign and coprime-consecutive criteria (Hunt R4) | **kept** as criteria | `lean/Criteria/R4_SameSign.lean` |
| Sequence-determinant and reflection utilities; Gompertz and carry ideas (Round 2) | **kept** as lemmas; ideas **dead** | `lean/Criteria/M2_SeqDet.lean`, `M3_Reflection.lean`; `notes/Round02.md` |
| Leading-coefficient criterion (Round 7) | **kept**; needs an explicit small family | `lean/Criteria/LeadCoeff.lean` |
| Pattern mining of best forms; Jacobi–Perron digits (Round 7) | **null** | `experiments/04-…/Round07-pattern-hunt/` |
| Independent audit of Rounds 6–7; shift and sharp factorial criteria (Round 8) | **kept**; errata issued | `lean/Criteria/R8.lean`; `docs/ERRATA-rounds-6-7.md` |
| Factorial-base digits of π (Round 9) | **circular** (one direction in Lean; equivalence due to R. Yu) | `lean/Criteria/Digits.lean` |
| Generating function of ⌈m!π⌉ (Round 9) | **circular**: coefficientwise restatement | `notes/Round09.md` |
| Limit-point, fixed-gap, measure, primal and dual criteria; e modulo π-adapted denominators (Round 15) | **kept** as criteria; provable bound 10^−560 against a needed 10^−102 | `lean/Criteria/Limit.lean`; `notes/Round15-limit.md` |
| Padé inheritance: π would inherit e's Padé approximations (Round 21) | **kept** | `lean/Pade/Pade.lean` |
| Zero–one law for Padé denominators (Round 22) | **circular**, machine-checked: equivalent to Q-independence of 1, e, π | `lean/Pade/ZeroOne.lean` |

## 5. E-functions, periods and identity searches

The idea: show π is not a value of an E-function, or find an identity A + π·B = 0 among E-values, after which
Beukers' lifting theorem would finish.

| Attempt | Outcome | Where |
|---|---|---|
| Identity search among E-function values (Rounds 9, 10) | **null**: 52 independent values, coefficients to 10^15 | `experiments/05-…/Round09-identity-search/`, `Round10-wider-identity-search/` |
| Fischler–Rivoal morphism Φ (ChatGPT Rounds 16–17) | **circular**: lands on the open E/G separation conjecture for √π | `notes/Round16-17.md` |
| Restricted Gaussian lifting (ChatGPT Round 18) | **circular**: the division step is the target; for the ring it is independence of e, π, erf(1); fails the twin test | `notes/Round18.md` |
| Stokes jump of Σ n! xⁿ, Gompertz, mixed E/Э-functions | **dead**: needs a statement about (E·D) ∩ E | `docs/HANDOFF.md`; `notes/Round24.md` |
| Literature review to Dec 2026 and identity checks (Round 24) | nothing on the target; corrections to earlier claims | `notes/Round24.md` |
| π against 57 E-values and 91 products at 1,400 digits; 5,020 and 32,568 hypergeometric values against {1, e, 1/e, cos 1, sin 1} ⊗ {1, π, √π} (Round 26) | **null**: every relation found is classical and π-free | `experiments/05-…/Round26-e-value-relation-lattices/` |

## 6. p-adic ideas

| Attempt | Outcome | Where |
|---|---|---|
| 3-adic certificate: exp₃(3) ≡ 4 mod 9 is not a cube, plus truncation (Round 9) | **dead**: non-vanishing was already free; denominators beat the error by 10^6000 at order 256 | `experiments/06-p-adic/Round09-3-adic-certificate/` |
| "Real zero ⇒ p-adic zero" comparison (Round 9) | **dead**: false in the same system | `notes/Round09.md` |
| Artin–Hasse and Dwork exponentials (Round 10) | **dead**: 3-integral but convergence at 1 is lost | `experiments/06-p-adic/Round10-artin-hasse/` |
| 7-adic periodicity of Padé numerators and denominators (ChatGPT Round 22; Round 23) | verified on 329,700 cases and sharpened to period M; no consequence for the target | `notes/Round23.md` |

## 7. Recurrence and continued-fraction searches

The idea: an Apéry-type recurrence or polynomial continued fraction whose limit is a combination of e and π
would be a certificate one can prove.

| Attempt | Outcome | Where |
|---|---|---|
| Ramanujan-Machine-style search (Hunt R4): 259 M continued fractions, ≈19 M order-3/4 recurrences | **null**: 0 for π ± e; 418 known identities rediscovered | `notes/Round00-01-original-readme.md` |
| Polynomial continued fractions, 1.3·10⁸ candidates, 43 mixed targets (Round 22) | **null** with working controls | `experiments/07-…/Round22-polynomial-continued-fractions/` |
| Factorial-rate continued fractions for 58 π-type constants, 7.96·10⁸ candidates (Round 25) | **null**: 1,339 hits, all exponential-world | `…/Round25-factorial-rate-continued-fractions/` |
| Four-term recurrences, simultaneous approximants and small forms, 4.1·10⁸ candidates (Round 26) | **null**: 644 hits, all controls; one verified exactly to 10^−198 | `…/Round26-four-term-recurrences/` |

Structural reason to expect nulls: e-recurrences have factorial growth and π-recurrences geometric growth.

## 8. Dynamics and the continued fraction of π

| Attempt | Outcome | Where |
|---|---|---|
| Homogeneous dynamics: under H the orbit of π diverges on average (ChatGPT Rounds 19–20) | implication correct, indeed the continued fraction of π would be Hurwitzian; **dead** because nothing is known about infinitely many partial quotients of π | `notes/Round20.md`; `experiments/08-…/Round20-hurwitz-structure/` |
| Logarithmic Flint Hills series (ChatGPT Round 20; Round 21) | correct sufficient condition; **dead**: needs a log-scale irrationality measure for π | `notes/Round21.md` |
| Roth, Schmidt, Ridout-type theorems for π or (e, π) | **dead** in principle: the invariance test | `notes/Round22.md` §5 |

## 9. Classical transcendence machinery (analysed on paper; counts in the notes)

| Attempt | Outcome | Where |
|---|---|---|
| Schneider–Lang with H written as e^{ibez} = e^{iaz}·e^{−ibπz} | **dead**: count 5/3 < 2 | `docs/HANDOFF.md` |
| Group varieties G_a × G_m × E^♮ with a CM curve; Tate curve at q = 1/e (Round 10) | **dead**: parameter deficit +1.75 / +4 / +2 | `experiments/02-…/Round10-anisotropic-family-and-zero-count/count.py` |
| Six exponentials, Brownawell–Waldschmidt, exponential-matrix theorems (Rounds 22, 24) | **dead**: H creates no rank-deficient matrix | `notes/Round24.md` |
| Nesterenko at q = 1/e; iterated exponentials; Gaussian pivot (Hunt R5; Rounds 4–5) | **dead**; a decoy function shows the iterated-exponential design cannot work | `notes/Round04.md`, `notes/Round05.md` |
| Stirling, Binet, Gamma reflection; π = 6·Im Ein(m e^{iπ/6}) + O(e^{−0.87m}) | **dead**: heights e^{cN log N} against accuracy e^{−2πN} | `docs/ERRATA-rounds-6-7.md`, `docs/HANDOFF.md` |
| Confluent bivariate hypergeometric families, matrix fields (Round 7) | **dead**: Ei-type periods appear instead | `notes/Round07.md` |
| Nesterenko's theorem as input (Rounds 22–23) | **kept**: H ⇒ e, e^e algebraically independent | `lean/Transcendence/Dichotomy.lean`, `AlgIndep.lean` |
| Baker's theorem as input (Round 25) | **kept**: H ⇒ e^{βe} transcendental for all algebraic β ≠ 0; exclusivity with e + log α | `lean/Transcendence/BakerDichotomy.lean` |
| Hermite's and Liouville's theorems in Lean (Hunt R5; Round 23) | **kept**: θ or π·e irrational | `lean/Transcendence/Hermite.lean`, `R5_Liouville.lean` |
| One-dimensionality of relations (Round 26) | **kept** | `lean/Transcendence/OneDim.lean` |
| Gelfond–Lang auxiliary function for z, e^z, e^{2πiz} on the integers over Q(i, π) (Rounds 25–26) | **dead**: one logarithm short; other bases, roots of unity, larger discs, two variables do no better | `notes/Round25.md` §4; `notes/Round26.md` |
| Function-field analogue (Round 25) | a theorem there (Denis); judged not to transfer. See `POSTMORTEM.md` §4 for why that judgement was the nearest miss | `notes/Round25.md` §3 |

## 10. Outside material that was audited

| Source | What was checked | Notes |
|---|---|---|
| ChatGPT, Rounds 11–22 (proposals pasted in by the user) | each proposal run to a number or reduced to a known open statement | rounds as cited above |
| OpenAI preprint "The irrationality exponent of π is 2" (Sep 2026) | its hypothesis and what H supplies; not verified as a proof | `notes/Round23.md` |
| OpenAI preprint on Catalan's constant (Sep 2026) | the determinant mechanism, margin 1.3·10⁻⁴; reused in §2 | `notes/Round24.md` |
| R. Yu, arXiv:2606.17303 | priority on the factorial-digit criterion | `docs/SYNTHESIS.md` |
| Fischler–Rivoal, arXiv:2610.16603, 2301.13518, 2312.12043 | statements used in §5 | `notes/Round16-17.md`, `notes/Round24.md` |
| `highreading/e-plus-pi-open-research` | best constructions measured | `notes/Round15-audit.md` |
