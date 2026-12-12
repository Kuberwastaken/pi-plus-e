> **Frozen document.** Written before OpenAI's release of 12 Dec 2026 (see `../POSTMORTEM.md`); file paths updated to the current layout, nothing else changed.
> One correction: S1 is marked EQUIVALENT. The Lean file proves one direction only; `digit_of_rational` is its contrapositive form, not a converse.

# Hand-off v16: Irrational (π + e) — what is needed, stated for a reader with no context

Goal: a Lean 4 + Mathlib proof of `Irrational (Real.pi + Real.exp 1)`. Open problem. Nothing below proves it.
Write θ = π + e and H for the hypothesis θ = a/b in lowest terms. Lean-proved: H ⇒ b > 10^250; no integer relation
A·e + B·π + C = 0 with |A|,|B| ≤ 10^163 (Round19). Arb-certified, not Lean: b ≥ 10^100014. Read docs/SYNTHESIS.md first.
(v2 corrects v1: which sub-claims are equivalent to what, and the exact form of S1.)

## Open sub-claims (each finishes the proof through a compiled Lean theorem unless marked)

S1. Factorial digits — EQUIVALENT to irrationality of θ.
    c_n = ⌊n!·π⌋ − n·⌊(n−1)!·π⌋. Claim: c_n ≠ n − 2 for infinitely many n.
    Lean: `R9.irrational_pi_add_e_of_digits` (lean/Criteria/Digits.lean); `R9.digit_of_rational` is the converse direction
    (under H every digit beyond max(b,1) equals n − 2).
    Stronger sufficient form (NOT equivalent): dist(m!·π, Z) > (m+2)/(m+1)² infinitely often
    (`R8.irrational_pi_add_e_of_factorial_sharp`).
S3. Small polynomials — EQUIVALENT to irrationality of θ.
    Integer polynomials W_k with |W_k(θ)|·b^(deg W_k) < 1 for the hypothetical b and top coefficient not divisible by b
    (monic, or 0 < |top| < 10^250, always qualifies; a top coefficient 2B qualifies only if b does not divide 2B). Lean: `PiPlusE.irrational_of_small_polys` (lean/Criteria/LeadCoeff.lean).
S2. Shifted denominators — STRONGER (needs Q-independence of 1, e, π).
    Integers N_k with N_k·π → Z and (N_k + 1)·e → Z. Lean: `R8.irrational_pi_add_e_of_shift`.
S4. Low degree in e — SUFFICIENT only, not formalised.
    P(X,T) = Σ_{i≤D} C_i(T)·X^i with integer polynomials C_i having no common rational root, D fixed, and
    |P(e, θ)| smaller than (height · b^K)^(−D−ε), K = max deg C_i. The bar depends on the degree D in e only
    (Mahler's measure for e; at growing D it is D + c·D²·log(D+1)/log log H). D = 0 is S3.
    Pure-e Hermite–Padé forms sit exactly at this bar, so π must contribute an unbounded gain.

S5. Free positive family — SUFFICIENT; fully machine-checked reduction (lean/PositiveKernel/PositiveKernel.lean).
    For an integer q and an integer polynomial U define
        L = (5t−1)·U + (t²−1)·U′,     G = (1+t²)²·(t−1)·L,     P = q + G + G′.
    Lean theorem `FreeFamily.integral_free` (holds for all real q, U):
        ∫₀¹ P(t)·(e^t + 4/(1+t²)) dt = q·(π+e) − (q + 9U(0) + 5U′(0)).
    Lean theorem `FreeFamily.irrational_pi_add_e_of_free`:
        if for every ε > 0 some integer q and integer polynomial U give 0 < P on (0,1) and P ≤ ε on [0,1],
        then π + e is irrational.  There is NO arithmetic side condition.
    CLAIM NEEDED: an explicit rule (q_n, U_n) with 0 < P ≤ ε_n → 0.  Equivalently: integer polynomials U_n
    approximating q_n·Φ, Φ the analytic solution of G + G′ = −1 (Φ(0) = 1 − e + π/4, Φ′(0) = 2e − π/4 − 2),
    closely enough in C² near 0 and with the weight (t−1)² near 1, from one side.
    STATUS (Round 14): S5 is now CLASSIFIED and is circular.  With u = ∫P e^t = q·e + m, v = ∫4P/(1+t²) = q·π + n,
    positivity forces u, v > 0 and 1/4 < u/v < e/2, so each certificate IS an integer q with fract(q·e) and
    fract(q·π) simultaneously small; the form value u + v depends on q alone.  Conversely (ChatGPT R14, density
    of the trivial lattice + positivity lift; read and not faulted, not formalised) every such q has a certificate.
        S5 ⟺ S6:  for every ε > 0 there is an integer q with 0 < fract(q·e) + fract(q·π) < ε (ratio in the cone).
    Lean: `EndState.irrational_pi_add_e_of_fract` (S6 ⇒ target), `FreeFamily.irrational_combo_of_free`
    (S5 ⇒ A·e + B·π irrational for all integers with 0 < A + 4B, 0 < A·e + 2B) — lean/PositiveKernel/Cone.lean.
    S6 holds iff 1, e, π are Q-independent or satisfy a relation with slope in the cone; no polynomial
    construction helps to prove it.  A brute-force loop over q reproduces or beats every certificate found.
    DO NOT send more positive-polynomial constructions for this weight: they are equivalent to S6.
    Earlier forms (three arithmetic conditions, Round 12; single measure on [0,1/4], Round 11) are in the notes.

S7. Two-kernel family — EQUIVALENT to irrationality of θ, both directions machine-checked (lean/PositiveKernel/TwoKernelLift.lean).
    W = e^t(q + H + H') + 2q·t(1−t)²/(1+t²), q ∈ Z, H ∈ Z[t], H(1) = 0;  ∫₀¹ W = q(θ − 4) − H(0).
    `TwoKernel.iff`: θ irrational ⟺ for every ε some (q, H) has 0 < W on (0,1) and W ≤ ε on [0,1].
    `TwoKernel.exists_pos_small`: every pair (q, m) with q(θ−4) − m > 0 has such an H, sup W ≤ that value + η.
    CONSEQUENCE: the certificate layer is complete and carries no information beyond the pair (q, m).
    DO NOT send polynomial-certificate constructions of any kind: existence is settled and equivalent to the target.
S8. Limit point — EQUIVALENT (lean/Criteria/R8.lean, lean/Criteria/Limit.lean): an irrational limit of Y_kθ + Z_k; or
    integer forms X e + Y π + Z → 0 with X − Y fixed nonzero (no sign condition); or |Λ|·(measure of e at b|X−Y|) → 0.
    Lean also has `irrational_exp_one` and |N e − M| ≥ 1/((N+1)(N−1)!).

Finite-precision numerics always "confirm" these and prove nothing: the hypothetical denominator exceeds 10^250
and is unbounded. What is missing is an EXPLICIT infinite family with proofs.

## What a real crack would look like
- An unconditional identity placing π, √π or another G-/Stokes constant in Frac(E); or algebraic independence of
  e, π, erf(1) (equivalently a division property for the Gaussian ring, notes/Round18.md). Both are stronger than the target.
  A test for any proposed 'lifting' argument: it must fail for the twin e^{3x} − e·e^{2x}, which vanishes at 1.
- A representation of θ (or of a relation between e and π) that is NOT a direct sum of an e-part and a π-part.
  The only known coupling is e^{iπ} = −1; under H it reads e^{ie} = −e^{ia/b}, a value of exp at a transcendental point.
- A handle on π modulo e-adapted integers (m!, or e's Padé denominators), or on e modulo π-adapted integers.
- Any provable statement about infinitely many factorial-base digits of π beyond "not eventually 0 or n−1".
- An identity A(ξ) + π·B(ξ) = 0 among values of E-functions at algebraic points (Beukers' lifting then refutes H).
  Searched: 52 independent values, coefficients up to 10^15: none.
- A construction scoring above the pure-e baseline in the S4 metric.

## Tested and failed — resubmit only with a new ingredient (these are tested families, not impossibility theorems)
| Idea | Why it failed (measured or argued) |
|---|---|
| Hermite–Padé / determinants mixing e^z with arctan, arcsin, log | exponent −0.6 … −0.97: no cancellation |
| Padé of e^z at 1+iπ; Hermite (1,e^z,…,e^{Dz}) at 1+iπ; directions j+ikπ | degree in π (hence in e after substitution) grows with the order; π-only control does as well |
| Resultants / elimination between small forms | exponent → −0.93 |
| Lattice combinations landing in Z[e+π] | small polynomials exist by counting; excluding a common root a/b is the continued fraction of θ |
| μ(π) = 2 machinery (incl. the Sep 2026 interpolation determinant, with extra divisors / greedy columns / merged estimates) | its hypothesis is 'arbitrarily large q with \|π − p/q\| ≤ q^(−ν), ν > 2 fixed', false under H; needs m ≳ ε^(−2) approximants at exponent 2+ε, H supplies ≈ (ε log 1/ε)^(−3/2) counting multiples and Σ ε_k² converges (notes/Round23.md) |
| Schneider–Lang with H as e^{ibez} = e^{iaz}e^{−ibπz} | rank 1: count 5/3 < 2 |
| G_a × G_m × E^♮ with a CM curve; Tate curve at q = 1/e | parameter count computed (experiments/02-mixed-pade-and-determinants/Round10-anisotropic-family-and-zero-count/count.py): deficit +1.75 / +4 / +2 against +1 without the curve |
| Stirling / Binet / Gamma reflection | heights e^{cN log N} against accuracy e^{−2πN} |
| Stokes jump of Σ n! xⁿ, Gompertz, mixed E/Э functions | needs a statement about (E·D) ∩ E (open) |
| Catalan-type determinants (Sep 2026): two moment families with contact, entries in Q + Qθ, determinant = integer polynomial p_n(θ) | Δ_n ∝ det(θ − X_e − X_π): smallness geometric (−0.25 n²), denominator factorial (0.635 n² log10 n); p_64(θ) ≈ 10^3663; same code gives 10^(−2360) for e + 1/e (notes/Round24.md) |
| Six-exponentials / Brownawell–Waldschmidt / exponential-matrix theorems | H creates no rank-deficient matrix (x_i·y_j) with entries in Q + Q·iπ, so these theorems never apply |
| Factorial-rate continued fractions for a π-linear constant (crack A) | 7.96·10⁸ scanned, 0 hits on 58 π-type constants, 1,339 hits on E-world controls (Round25) |
| Holonomic certificates of order 3 (simultaneous approximants or small forms for 1, e, π from four-term recurrences) | 4.1·10⁸ recurrences, both directions: 0 hits on 12 π/mixed triples, 644 on exponential-world controls; one control verified exactly (Round26) |
| π in the span of E-function values (Beukers lifting / Stokes criterion) | 148 E-values and products at 1,400 digits plus 32,568 hypergeometric values against {1, e, 1/e, cos 1, sin 1} ⊗ {1, π, √π}: no relation with π (Round26) |
| Gelfond–Lang auxiliary function for z, e^z, e^{2πiz} on the integers over K = Q(i, π) (all values and derivatives lie in K under H) | N·T zeros against degree × height ≳ N²·log N: one logarithm short with an optimal measure, more with known ones (notes/Round25.md §4) |
| π = 6·Im Ein(m e^{iπ/6}) + O(e^{−0.87m}) | evaluation at the point m costs exp(c·m·log m) |
| Confluent bivariate hypergeometric families, matrix fields | Ei-type periods appear instead of coupled forms |
| Nesterenko at q = 1/e; iterated exponentials; Gaussian pivot | e enters as nome / infinite order / only products |
| 3-adic certificate (exp_3(3) ≡ 4 mod 9 not a cube) + truncation | non-vanishing was already free; denominators beat the error by 10^6000 at order 256 |
| Artin–Hasse / Dwork exponentials | 3-integral, but the full denominator is unchanged and convergence at z = 1 is lost (experiments/06-p-adic/Round10-artin-hasse/ah.py) |
| Explicit degree-0 family W = Σ(−1)^k A_k ρ^(k)/k! | with LLL-reduced (not proven optimal) approximations |W(e+π)| ≥ 10^+2.8, growing with the degree (experiments/02-mixed-pade-and-determinants/Round10-anisotropic-family-and-zero-count/aniso.py); a value below 10^(−250·deg) would be necessary, not sufficient |
| Padé / Gauss quadrature for the positive measure ν; kernels t^n(1−4t)^n | +608 at order 16; cleared kernel +458 at n = 64 (ChatGPT Round 11) |
| Quadratic congruence C(U²) ∈ Z in a small box | small-solution theorems reach modulus^(1/2) only; superseded by the linear form S5 |
| Siegel's lemma on P = t^m(1−t)^m·Π with the S5 conditions | all short solutions are trivial (q = 0, integral 0); informative ones have height 10^22 at m = 20 (experiments/03-positive-kernel-certificates/Round12/siegel2.py) |
| Even polynomials only (no ln 2 term) | no small certificates up to degree 96 (experiments/03-positive-kernel-certificates/Round12/even_search2.py) |
| Operators preserving the certificate lattice | F ↦ T·F with T(1)=T(i)=1, T′(i)=0 only adds trivial elements |
| p-adic (Frobenius) structure of the single-measure moment denominators (ChatGPT R13) | verified, but the rational control (1+t)dν has the same first-layer cancellations; no denominators remain in S5 |
| Explicit two-kernel / Hermite–Padé families with conditions at ±i (Round 15) | e-coefficient X and π-coefficient Y satisfy X/Y ≍ (p+q)!²/(p!q!) in every shape; free multipliers give all of Z³ (no structure); product family q_i(e)·Q_j(π) is S6 again |
| e modulo π-adapted denominators (Hata, Salikhov, Zeilberger–Zudilin, t^{4n}(1−t)^{4n}) | denominators are geometric, largest factorial factor 1!–11!; provable ‖N e‖ bound 10^−560 against a needed 10^−102 at n = 60; with factorial structure it is S1 |
| External archive highreading/e-plus-pi-open-research (Oct 2026) | audited: best constructions have exponent −0.83 and −0.997; direct-sum weight only; no formal proofs |
| Fischler–Rivoal morphism Φ: E → exponential polynomials (arXiv:2610.16603; ChatGPT R16–17) | under H, π ∈ E with Φ(π) = r − e^z; a contradiction needs 'a phase coefficient algebraic over Frac(E) is Φ-constant' for √π, a case of the open E/G separation conjecture and stronger than the target; the quantitative Gaussian bound |4n·I_n² + e − c| ≥ C e^{−n} is equivalent to θ ≠ c |
| Restricted Gaussian lifting: M_r = 4x(F+D)² + e^{3x} − r·e^{2x}, divide by x−1, contradict E-operator singularity rules (ChatGPT R18) | M_r = (π−r)e^{2x} + e^{3x}; the twin e^{3x} − e·e^{2x} vanishes at 1 unconditionally with the same operator, so the division step for this function IS the target; for the Gaussian ring it is equivalent to algebraic independence of e, π, erf(1); outside Fischler–Rivoal's Conjecture 3 (quadratic, products not mixed) |
| Homogeneous dynamics: H ⇒ the orbit of π diverges on average; prove non-escape for π via theta sums (ChatGPT R19/20) | implication correct (and stronger: H ⇒ CF of π is Hurwitzian from index ≈ 3b²); but non-escape for π needs information on infinitely many partial quotients of π, of which none exists; the Poisson/theta sum is the count of good approximations again; rational translates of e imitate π at every computable scale (Round20) |
| Logarithmic Flint Hills: Σ_{n≤X} 1/(n² sin² n) = o((log X/log log X)³) along a sequence (ChatGPT R20) | correct sufficient condition about π alone; needs a log-scale irrationality measure for π, strictly better than e's; no period has one; the claimed μ(π) = 2 method gives no rate (Round21) |
| Polynomial continued fractions (deg a ≤ 2, deg b ≤ 4, 1.3·10^8 candidates) for α·e + β·π, e·π, π/e and 40 other open mixed constants | zero hits; controls (e, π, log 2, Catalan, erfc-type, e^π via coth) all found (Round22) |
| Any Roth/Schmidt/Ridout-type approximation theorem for π or for the pair (e, π) | cannot separate H: under H the good approximations lie in an allowed exceptional rational plane (Round22 §5) |
| Positive polynomial certificates against e^t + 4/(1+t²) (Rounds 11–13, Bernstein and free family) | classified in Round 14: equivalent to simultaneous approximation of (e, π); exponent ceiling 1/2; the measure is a direct sum and the halves never interact |
| Same density argument for a single positive measure (ChatGPT's proposed next step) | predicted to give 'certificates exist ⟺ θ irrational', a completeness statement with no construction |
| Carry algorithm for nonnegative weights; Rodrigues determinant annihilating the arctan part | best form 1.45; +1375 at order 20 (ChatGPT R13) |
| "real zero ⇒ p-adic zero" comparison | false in the same system: cos(G(z)) + 1 is 0 over R and 2 over Q_3 at z = 1 |
| Generating function of ⌈m!π⌉ | coefficientwise restatement of S1 |
| Pattern mining of best forms, Jacobi–Perron digits | no structure visible (instrument weak) |

## Ground rules for proposals
State which sub-claim you target, give the explicit family, and give the proof of smallness AND of the arithmetic
side condition for all members. A plan ending in "then LLL finds…" or "numerically one checks…" does not reach the target.
