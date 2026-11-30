# Hand-off: Irrational (π + e) — what is needed, stated for a reader with no context

Goal: a Lean 4 + Mathlib proof of `Irrational (Real.pi + Real.exp 1)`. Open problem. Nothing below proves it.
Write θ = π + e and H for the hypothesis θ = a/b in lowest terms. Lean-proved: H ⇒ b > 10^250.

## The four open sub-claims (each one finishes the proof through a compiled Lean theorem)

S1. Factorial digits. Let c_n = ⌊n!·π⌋ − n·⌊(n−1)!·π⌋ (the factorial-base digits of π).
    Claim: c_n ≠ n − 2 for infinitely many n.
    Equivalent: dist(m!·π, Z) > (m+2)/(m+1)² for infinitely many m.
    Plugs into `R8.irrational_pi_add_e_of_factorial_sharp` (Round8/R8.lean).
    Why: under H, for every m ≥ b, frac(m!·π) = 1 − Σ_{k>m} m!/k! exactly, so every digit beyond b equals n − 2.
S2. Shifted denominators. Integers N_k with N_k·π → Z and (N_k + 1)·e → Z.
    Plugs into `R8.irrational_pi_add_e_of_shift`. (Then (N_k+1)·θ ≡ π mod 1 in the limit; under H it stays in (1/b)Z.)
S3. Small polynomials. Integer polynomials W_k with |W_k(θ)|^(1/deg W_k) → 0 whose top coefficient is not divisible
    by b (monic, or |top| < 10^250). Plugs into `PiPlusE.irrational_of_small_polys` (Round7/LeadCoeff.lean).
S4. Fixed degree. Integer forms in the monomials e^j π^m, j + m ≤ d (d fixed), genuinely involving π, whose
    smallness beats the pure-e Hermite-Padé forms of the same degree and height by an unbounded factor
    (d = 1: a + b·e + c·π with b ≠ c and |L|·H·log H / log log H → 0). Not yet formalised.

All four are EQUIVALENT in strength to Q-linear independence of 1, e, π. Finite-precision numerics always "confirm"
them and prove nothing (e.g. N with 308 digits and both errors ~1e-155 exists; it only excludes b < 1e77).
What is missing is an EXPLICIT infinite family with a proof.

## What a real crack would look like
- A handle on π modulo e-adapted integers (m!, or e's Padé denominators B_n = Σ_k (2n−k)!/(k!(n−k)!)),
  or on e modulo π-adapted integers (lcm(1..n)-type denominators of explicit π approximations).
- Any provable statement about infinitely many factorial-base digits of π other than "not eventually 0 or n−1".
- An identity π = g1(1)/g2(1) with g1, g2 E-functions (algebraic Taylor coefficients × 1/n!) whose ratio is not
  (A − B·e^z)/C: Beukers' lifting theorem then refutes H. (LLL over 20 natural E-values found none.)
- A construction scoring above the baseline on `Round6/r6.py`-style exponent tests (see corrected bar in ERRATA.md).

## Already dead — do not resubmit without a new ingredient
| Idea | Why it fails (measured or argued) |
|---|---|
| Hermite-Padé / determinants mixing e^z with arctan, arcsin, log (any degrees, interior points, (1,e,θ,eθ) basis) | exponent −0.6 … −0.97: no cancellation at all |
| Padé of e^z at 1+iπ, Hermite (1,e^z,…,e^{Dz}) at 1+iπ, several directions j+ikπ | degree in π grows with the order; exponent ≤ ~D against Mahler's bar ≥ D+n; π-only control does as well |
| Resultants / eliminating e or π between small forms | exponent → −0.93 |
| Lattice ("certificate") combinations landing in Z[e+π] | small polynomials exist by counting but may all vanish at a/b; ruling that out is the continued fraction of θ |
| μ(π) = 2 machinery (separated-weight interpolation) | needs exponent > 2 strictly; H predicts exactly 2; H is the exceptional subspace of any Schmidt-type extension |
| Schneider-Lang / multi-exponential counts using H as e^{ibez} = e^{iaz}e^{−ibπz} | rank 1: best count 5/3 < 2 |
| Stirling / Binet / Gamma reflection | relates log π to logs; heights e^{cN log N} against accuracy e^{−2πN} |
| Stokes jump of Σ n! xⁿ, Gompertz, mixed E/Э functions | no recessive solution on the Stokes line; needs D ∩ E = Q̄ (open) |
| π as limit of an E-function: π = 6·Im Ein(m e^{iπ/6}) + O(e^{−0.87m}) | evaluation at the point m costs exp(c·m·log m) |
| Confluent bivariate hypergeometric families, conservative matrix fields | new Ei-type periods appear instead of coupled forms in 1, e, π |
| Nesterenko (π, e^π, Γ(1/4)) at q = 1/e | e enters as the nome, not as a value |
| iterated exponential F_{a,b}, Touchard/Bell congruences, Gaussian pivot | infinite order / only products √π·e^q |
| Pattern mining of best forms a + b·e + c·π (exponent ≈ 2), Jacobi-Perron digits | no structure visible (instrument weak) |

## Ground rules for proposals
State which of S1-S4 you target, give the explicit family, and give the proof of smallness AND of the arithmetic
side condition for all members. A plan that ends in "then LLL finds…" or "numerically one checks…" does not reach
the target: the hypothetical denominator exceeds 10^250 and is unbounded.
