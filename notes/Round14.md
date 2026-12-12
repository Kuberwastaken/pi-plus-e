# Round 14 — the positive-kernel programme is complete, and it is circular

No proof of `Irrational (π + e)`.

Input: ChatGPT Round 14 (operator T, density of the trivial certificate lattice, positivity lift, exact
classification of the infinite-certificate claim S5). Checked here independently, then tested against
every certificate from Rounds 12–13 and against a brute-force Diophantine search.

## 1. ChatGPT's claims: what was checked and how

| Claim | Check | Result |
|---|---|---|
| T Q = A′ + A = (1+t²)·B′, T = adjoint of L, L kills e^t and 4/(1+t²) | sympy, `verify.py` | exact |
| T(w^k R), k ≥ 2, has all five coordinates (α, β, σ, τ, ρ) zero | my Lean-side recurrences, 120 random R | 120/120 |
| endpoint values 6R(0), 24R(1) for k = 3; 0, 0 for k = 4 | sympy | exact |
| the three sample polynomials lie in Γ₀ with the stated triples; det 384 | my recurrences | exact |
| ∫ T Q·e^t = [A e^t]₀¹, ∫ 4·T Q/(1+t²) = 4[B]₀¹, both 0 if Q, Q′ vanish at 0, 1 | **Lean**, `Trivial.trivial_moments` | compiled |
| Theorem 1 (density), Theorem 2 (positivity lift) | read line by line; not formalised | no error found |
| Theorem 3, necessity half (the cone) | **Lean**, `FreeFamily.irrational_combo_of_free` | compiled |
| Theorem 3, sufficiency half | rests on Theorems 1–2 + Kronecker; not formalised | no error found |

Correction to ChatGPT: the arithmetic image is far larger than 384·Z³. By exact HNF (`predict.py`),
φ(Γ) = Z³ and φ(Γ₀) = 4Z × Z × Z for every degree N ≥ 8.

## 2. What the classification means

For a positive certificate P write u = ∫P e^t = q·e + m and v = ∫ 4P/(1+t²) = q·π + n (integers q, m, n).
Positivity forces u > 0, v > 0 and 1/4 < u/v < e/2. So every certificate is a single integer q for which the
fractional parts of q·e and q·π are small at the same time, and the value of the form q(π+e) + (m+n) = u + v
is a function of q alone. The polynomial contributes a proof of the inequality and nothing else.

ChatGPT's Theorems 1–2 give the converse: any such q (in the cone, on the image lattice) has a positive
certificate. Hence

    S5  ⟺  for every ε there is an integer q with fract(q·e) + fract(q·π) < ε and ratio in the cone.

`EndState.irrational_pi_add_e_of_fract` (Lean) is the one-line implication from that statement to the target.
Nothing in the polynomial layer helps to prove it: it is a statement about simultaneous rational
approximation of e and π, which is the classical wall (products of an e-denominator and a π-denominator
destroy both approximations; recorded in Rounds 5–7).

The measure e^t dt + 4dt/(1+t²) is a direct sum. The two halves never interact; the only coupling is the
sign condition, and that is exactly the cone.

## 3. Numbers

**All 21 stored certificates lie in the cone** (`predict_output.txt`): u/v between 0.43 and 0.61.

**The lattice searches were rediscovering simultaneous denominators** (`rec.c`, `compare_output.txt`).
Brute force over all q up to 4·10¹¹ (no polynomials at all) for the smallest s(q) = u + v in the cone:

| family | certificate (lattice search) | best q′ ≤ q by brute force | ratio |
|---|---|---|---|
| Bernstein N=14 | q = 1512, form 0.130 | q′ = 756, s = 0.065 | 2.0 (1512 = 2·756) |
| Bernstein N=24 | q = −516644, form 8.1e-3 | q′ = 122012, s = 5.3e-3 | 1.5 |
| Bernstein N=36 | q = 1650324576, form 4.7e-4 | q′ = −739276568, s = 1.6e-4 | 3.0 |
| Bernstein N=48 | q = 364719251520, form 4.4e-5 | q′ = −195379178620, s = 4.3e-6 | 10.4 |
| free, deg U=42 | q = −144541570944, form 2.6e-3 | q′ = −134592636700, s = 1.2e-5 | 219 |

Three rounds of certificate search are matched or beaten by a loop over q that runs in 6 to 9 minutes.

**Ceiling of the framework.** Along the records, −log s / log q stays in 0.41–0.48 (Dirichlet's 1/2 for two
numbers). The best forms for θ alone found in Round 7 have exponent ≈ 1 in the same normalisation
(|qθ − p| ≈ 1/q). Positive-kernel certificates can only ever see the weaker, simultaneous ones.

## 4. Lean (lean/PositiveKernel/Cone.lean; axioms propext, Classical.choice, Quot.sound; no sorry)

* `FreeFamily.integral_free_AB` — for all real A, B, q and polynomial U:
  ∫₀¹ P·(A e^t + 4B/(1+t²)) = A·(q e − (q + U(0) + U′(0))) + B·(q π − (8U(0) + 4U′(0))).
* `FreeFamily.irrational_combo_of_free` — the hypothesis of the Round-13 criterion implies
  `Irrational (A·e + B·π)` for every integer pair with 0 < A + 4B and 0 < A·e + 2B.
* `FreeFamily.consequences` — in particular e+π, e+2π, 3e+π, 5e−π, −e+2π all at once.
* `Trivial.trivial_moments` — ChatGPT's operator T.
* `EndState.irrational_pi_add_e_of_fract` — the end state.

## 5. Consequences for earlier rounds (mine)

* Round 12 "certified form 0 < 1512(π+e) − 8860 ≤ 133/715 without digits": true, but 1512 is just twice the
  simultaneous denominator 756; the certificate carries no information beyond that.
* Round 13 "what remains is a pure approximation statement with no number theory in it": wrong emphasis.
  The approximation statement is equivalent to the Diophantine one; the number theory did not go away.
* Round 7 §5 "only direct sums" was retracted as "not an obstruction". For this programme it is precisely the
  obstruction, now a theorem.

## 6. Prediction for ChatGPT's proposed next step

"Return to the single-measure Stieltjes framework with the density machinery": the same argument will give
"positive certificates exist ⟺ θ is irrational" there (one coordinate, so the cone is a half-line). That is a
completeness theorem for the method and gives no way to produce the certificates. Not worth a round unless
it comes with an explicit family.
