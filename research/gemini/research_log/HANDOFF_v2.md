# Hand-off v2: Irrational (π + e) — what is needed, stated for a reader with no context

Goal: a Lean 4 + Mathlib proof of `Irrational (Real.pi + Real.exp 1)`. Open problem. Nothing below proves it.
Write θ = π + e and H for the hypothesis θ = a/b in lowest terms. Lean-proved: H ⇒ b > 10^250.
(v2 corrects v1: which sub-claims are equivalent to what, and the exact form of S1.)

## Open sub-claims (each finishes the proof through a compiled Lean theorem unless marked)

S1. Factorial digits — EQUIVALENT to irrationality of θ.
    c_n = ⌊n!·π⌋ − n·⌊(n−1)!·π⌋. Claim: c_n ≠ n − 2 for infinitely many n.
    Lean: `R9.irrational_pi_add_e_of_digits` (Round9/Digits.lean); `R9.digit_of_rational` is the converse direction
    (under H every digit beyond max(b,1) equals n − 2).
    Stronger sufficient form (NOT equivalent): dist(m!·π, Z) > (m+2)/(m+1)² infinitely often
    (`R8.irrational_pi_add_e_of_factorial_sharp`).
S3. Small polynomials — EQUIVALENT to irrationality of θ.
    Integer polynomials W_k with |W_k(θ)|·b^(deg W_k) < 1 for the hypothetical b and top coefficient not divisible by b
    (monic, or 0 < |top| < 10^250, always qualifies). Lean: `PiPlusE.irrational_of_small_polys` (Round7/LeadCoeff.lean).
S2. Shifted denominators — STRONGER (needs Q-independence of 1, e, π).
    Integers N_k with N_k·π → Z and (N_k + 1)·e → Z. Lean: `R8.irrational_pi_add_e_of_shift`.
S4. Low degree in e — SUFFICIENT only, not formalised.
    P(X,T) = Σ_{i≤D} C_i(T)·X^i with integer polynomials C_i having no common rational root, D fixed, and
    |P(e, θ)| smaller than (height · b^K)^(−D−ε), K = max deg C_i. The bar depends on the degree D in e only
    (Mahler's measure for e; at growing D it is D + c·D²·log(D+1)/log log H). D = 0 is S3.
    Pure-e Hermite–Padé forms sit exactly at this bar, so π must contribute an unbounded gain.

Finite-precision numerics always "confirm" these and prove nothing: the hypothetical denominator exceeds 10^250
and is unbounded. What is missing is an EXPLICIT infinite family with proofs.

## What a real crack would look like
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
| μ(π) = 2 machinery | needs exponent > 2 strictly; H predicts exactly 2 |
| Schneider–Lang with H as e^{ibez} = e^{iaz}e^{−ibπz} | rank 1: count 5/3 < 2 |
| G_a × G_m × E^♮ with a CM curve; Tate curve at q = 1/e | parameter count computed (Round10/count.py): deficit +1.75 / +4 / +2 against +1 without the curve |
| Stirling / Binet / Gamma reflection | heights e^{cN log N} against accuracy e^{−2πN} |
| Stokes jump of Σ n! xⁿ, Gompertz, mixed E/Э functions | needs D ∩ E = Q̄ (open) |
| π = 6·Im Ein(m e^{iπ/6}) + O(e^{−0.87m}) | evaluation at the point m costs exp(c·m·log m) |
| Confluent bivariate hypergeometric families, matrix fields | Ei-type periods appear instead of coupled forms |
| Nesterenko at q = 1/e; iterated exponentials; Gaussian pivot | e enters as nome / infinite order / only products |
| 3-adic certificate (exp_3(3) ≡ 4 mod 9 not a cube) + truncation | non-vanishing was already free; denominators beat the error by 10^6000 at order 256 |
| Artin–Hasse / Dwork exponentials | 3-integral, but the full denominator is unchanged and convergence at z = 1 is lost (Round10/ah.py) |
| Explicit degree-0 family W = Σ(−1)^k A_k ρ^(k)/k! | |W(e+π)| ≥ 10^+2.8, growing with the degree (Round10/aniso.py) |
| "real zero ⇒ p-adic zero" comparison | false in the same system: cos(G(z)) + 1 is 0 over R and 2 over Q_3 at z = 1 |
| Generating function of ⌈m!π⌉ | coefficientwise restatement of S1 |
| Pattern mining of best forms, Jacobi–Perron digits | no structure visible (instrument weak) |

## Ground rules for proposals
State which sub-claim you target, give the explicit family, and give the proof of smallness AND of the arithmetic
side condition for all members. A plan ending in "then LLL finds…" or "numerically one checks…" does not reach the target.
