# Round 15 / limit — "convergence to an irrational limit" instead of non-vanishing

**NOT PROVED.** Nothing here proves `Irrational (π + e)`. Everything below is a reduction (Lean, compiled)
or a measured obstruction. Finite numerics prove nothing: the hypothetical denominator b exceeds 10^250.

Files: `Limit.lean` (compiles, no sorry, axioms propext / Classical.choice / Quot.sound),
`families.py` (exact π-forms), `dual.py` + `dual_output.txt`, `structure.py` + `structure_output.txt`,
`primal.py` + `primal_output.txt`.

## 0. Correction to the brief

L1 and the π-limit case of L2 were already formalised in Round 8 (`R8.irrational_of_tendsto_irrational`,
`R8.irrational_pi_add_e_of_shift`). They are not new this round. New in Lean here: general filter, the
fixed/bounded-gap forms, an irrationality proof and effective measure for e, L3, and both L4 reductions.

## 1. Lean (`Limit.lean`, namespace `R15`)

| name | statement |
|---|---|
| `irrational_of_tendsto_irrational` | L1, any `NeBot` filter: `Y_k θ + Z_k → ξ`, ξ irrational ⇒ θ irrational |
| `irrational_pi_add_e_of_limit_point` | L1 for θ = π + e |
| `irrational_pi_add_e_of_forms_fixed_gap` | L2: `X_k e + Y_k π + Z_k → 0`, `X_k − Y_k = d ≠ 0` (limit used is d·π, so only `irrational_pi` is needed) |
| `irrational_pi_add_e_of_forms_minus_e` | L2 as in the brief: `(Y+1) e + Y π + Z → 0` |
| `factorial_mul_exp_one` | `N!·e = A + r`, `1/(N+1) ≤ r ≤ (N+2)/(N+1)²` |
| `exp_one_measure` | for N ≥ 2: `|N e − M| ≥ 1/((N+1)·(N−1)!)` |
| `exp_one_measure'` | for N ≥ 1: `|N e − M| ≥ 1/((N+3)·N!)` |
| `irrational_exp_one` | `Irrational (exp 1)` — Mathlib at this revision has no such theorem and no effective measure for e |
| `irrational_pi_add_e_of_measure` | L3: for any μ with `μ N ≤ ‖N e‖`: if for every b ≥ 1 some form with X ≠ Y has `b·|Λ| < μ(b·|X−Y|)`, then irrational. Λ = 0 allowed |
| `irrational_pi_add_e_of_forms_factorial` | L3 with the proved μ: need `b·|Λ| < 1/((D+3)·D!)`, D = b·|X−Y| |
| `irrational_pi_add_e_of_forms_bounded_gap` | forms → 0 with `0 < |X−Y| ≤ D` suffice |
| `irrational_pi_add_e_of_dual` | L4 dual: for every b some (N, M) with `b·|Nπ − M| < ‖b N e‖` |
| `irrational_pi_add_e_of_primal` | L4 primal: for every b some (N, M) with `b·|N e − M| < ‖b N π‖` |

### What smallness L3 needs
* With the proved factorial measure: `|Λ| < 1/(b·(D+3)·D!)`, D = b|X−Y| — super-exponential in X − Y. Only useful
  when |X − Y| is bounded, and then it is L2.
* With the true measure for e (Davis: `|e − p/q| > c·loglog q/(q² log q)`, not in Mathlib, not proved here):
  `|Λ| < c·loglog(D)/(b²·|X−Y|·log D)`. In exponent terms η = −log|Λ| / log|X−Y| must exceed 1.
  This is HANDOFF S4 with D = 1, K = 1.
* Measured η (`primal_output.txt`): LLL forms have η = 2.01–2.13 at heights 10^6…10^40 (metric
  |Λ|·|X−Y|·log|X−Y| = 6e-6 … 4e-39) — non-explicit, proves nothing. Explicit families: pure π-forms
  (X = 0) have η = 0.17–0.19; pure e-forms sit at η = 1 exactly (they are the bar); products
  u·(e-form) + v·(π-form) have |Λ|·|X−Y| ≥ u² ≥ 1. No explicit family reaches η > 1.

## 2. L4 dual: exact π-families against e

Families (exact rational arithmetic, cross-checked against quadrature to 15 digits):
* F1: ∫₀¹ t^{4n}(1−t)^{4n}/(1+t²) dt = ρ_n + (−4)^n π/4, reduced to a primitive form N π − M = ε.
* ZZ: Zeilberger–Zudilin, −i∫_{−1−2i}^{−1+2i} x^{4n}(x⁴+6x²+25)^{4n}/(25−x²)^{6n+1} dx (μ(π) ≤ 7.1032).
* Sal: Salikhov, exponents (6n, 10n+1).

### 2a. The test ‖m·N_k·e‖ > m·ε_k, m ≤ 10^4 (`dual_output.txt`)

| family | n | log10 N | log10 ε | κ = −log ε / log N | failures m ≤ 10^4 | min_m ‖mNe‖/(mε) | min_m m·‖mNe‖ |
|---|---|---|---|---|---|---|---|
| F1 | 5 | 15.9 | +0.67 | −0.04 | 10000 | 1e-9 | 0.072 |
| F1 | 40 | 157.2 | +36.1 | −0.23 | 10000 | 1e-44 | 0.133 |
| ZZ | 1 | 7.5 | −3.42 | 0.456 | 9345 (first m = 48) | 1e-3 | 9e-4 |
| ZZ | 2 | 15.6 | −7.19 | 0.462 | 7 (first m = 3167) | 0.13 | 0.073 |
| ZZ | 4 | 36.1 | −10.78 | 0.299 | 0 | 875 | 0.017 |
| ZZ | 20 | 190.1 | −44.75 | 0.235 | 0 | 6e36 | 0.072 |
| ZZ | 60 | 601.0 | −102.47 | 0.171 | 0 | 6.6e94 | 0.049 |
| Sal | 30 | 443.2 | −76.76 | 0.173 | 0 | 1.4e69 | 0.032 |

* F1 is not a convergent family: ε grows (e^8/4^5 > 1). It fails for every m.
* ZZ and Sal pass for all m ≤ 10^4 as soon as ε < 10^-8. This is the generic behaviour and nothing more:
  min m·‖mNe‖ stays in 0.001–0.13 (a generic real), so the first failure is at m ≈ ε^(−1/2).
  Measured (`structure_output.txt`): n = 1…5, ε^(−1/2) = 10^1.71, 10^3.60, 10^3.66, 10^5.39, 10^6.89;
  first failing m = 48, 3167, 5230, 187376, 4965444.
* So at fixed k the criterion fails from m ≈ ε_k^(−1/2) on. For a proof one needs, for EVERY m, some k with a
  PROVED lower bound ‖m N_k e‖ > m ε_k.

### 2b. Is there structure in N_k·e mod 1? (`structure_output.txt`)

Exact reduction: N e = N·A_T/T! + N·r_T/T!, A_T = ⌊T! e⌋, A_T ≡ A_{T mod p} (mod p). Hence
‖N e‖ ≥ gcd(T!, N·A_T)/T! − N/(T·T!). T must satisfy N/(T·T!) < ε, i.e. T! ≈ N/ε.

| family | n | log10 N | log10 ε | T | log10 T! | log10 gcd(T!, N·A_T) | proved lower bound | needed | deficit |
|---|---|---|---|---|---|---|---|---|---|
| ZZ | 5 | 44.9 | −13.8 | 46 | 57.7 | 15.8 | 10^−41.9 | 10^−13.8 | 28 orders |
| ZZ | 20 | 190.1 | −44.8 | 137 | 234.7 | 54.8 | 10^−179.9 | 10^−44.8 | 135 |
| ZZ | 60 | 601.0 | −102.5 | 335 | 702.1 | 141.8 | 10^−560.3 | 10^−102.5 | 458 |
| Sal | 30 | 443.2 | −76.8 | 261 | 519.0 | 111.8 | 10^−407.2 | 10^−76.8 | 330 |

The actual ‖N e‖ is 10^−0.3 … 10^−2.6 in every row: the truth is generic, the provable bound is ≈ 1/N.
The deficit grows linearly in n (6–8 orders per unit n for ZZ). It closes only if gcd(T!, N) ≈ N, i.e. N is
a factorial up to a small cofactor.

Factorial content of the actual N_k: the largest J with J! | N is J = 1 for every ZZ and Salikhov form (N is
odd) and J = 8–11 for F1 (n = 10…80, N up to 10^313). Granting free powers of 2 and 3, J ≤ 19.
The convergent families are not smooth either: P⁺(N) = 3.3·10^10 at ZZ n = 2 (N ≈ 10^15.6); for n = 4–6 a cofactor of
size 10^15–10^24 with no prime factor below 10^6. (F1 is smooth, P⁺ = 113 at n = 15, but does not converge.)

### 2c. Factorial lift, the trade-off in numbers (`dual_output.txt`, last four columns)

N′ = lcm(N_k, J!), ε′ = ε_k·J!/gcd(N_k, J!), cofactor c = N′/J!. J* = largest J with ε′ < 1/(2(J+1)).
"Depth" I = number of terms of Σ_{i≥1} c/((J+1)…(J+i)) needed before the terms drop below 1; N′e mod 1 is explicit
only if I = O(1).

| ZZ n | J* | log10 c | depth I | I/J* |
|---|---|---|---|---|
| 2 | 13 | 10.5 | 9 | 0.69 |
| 10 | 29 | 82.3 | 49 | 1.69 |
| 20 | 48 | 171.4 | 88 | 1.83 |
| 40 | 69 | 367.8 | 170 | 2.46 |
| 60 | 93 | 556.9 | 242 | 2.60 |

Closing needs c < J (I = 1). Measured c = 10^557 against J* = 93 at n = 60, and I/J* rises towards
log N / log(1/ε) ≈ 6.1.

**The trade-off cannot close for any family of geometric type** (N_k | K^n·lcm(1..Cn)·B). Closing requires
N_k | c·J! with c < J and ε_k < N_k·c/(J·J!). For geometric N_k the largest prime forces J ≳ n while
log N_k = O(n), so ε_k < exp(−(1+o(1))·n log n) = N_k^(−c′·loglog N_k): π would be a Liouville number,
contradicting μ(π) ≤ 7.1032 (Zeilberger–Zudilin). For ZZ, with J = 4n and the asymptotic constants, size alone
excludes it from n ≈ 20 on (even if b_n were smooth, which it is not).
A closing family would need denominators of factorial growth with error o(1/J) — an E-function-type
construction for π. None is known; conjecturally π is not such a value.

The requirement itself, ‖c·J!·π‖ < c/(J+1) for small c and arbitrarily large J, is the negation of the
Round-8 sufficient condition and is exactly what H predicts. The dual form with factorial structure is the
primal form.

## 3. L4 primal (`primal_output.txt`)

Any decomposition π = R_n + T_n with R_n ∈ (1/n!)Z and n!·|T_n| < 1/2 has R_n = round(n!π)/n!: it IS the
factorial-digit expansion (S1). Classical series, cut where the partial sum's denominator still divides n!:

| series | n = 100: log10(n!·tail) | n = 400 | needed |
|---|---|---|---|
| Leibniz | +156.3 | +866.5 | < −2.0 / −2.6 |
| Euler 2Σ2^k k!²/(2k+1)! | +142.6 | +808.0 | |
| 4atan(1/2)+4atan(1/3) | +142.0 | +807.7 | |
| BBP | +140.7 | +804.6 | |
| arcsin(1/2) | +140.2 | +805.0 | |

log10 n! = 158.0 and 868.8. Every geometric series recovers only 11% (n = 100) to 7% (n = 400) of the digits of n!; the gap is
exp(n log n − O(n)). Only a series with factorially small terms would do, which again means an E-type series for π.

Digits: c_n = n − 2 (what H forces for all n > b) holds for n ∈ {2, 53, 85, 128, 2519} out of 2 ≤ n ≤ 3000
(random model: Σ1/n = 7.6). n·(1 − frac(n!π)) ∈ (0.5, 1.5) for n ∈ {2, 84, 127, 229} only. Finite; proves nothing.

## 4. A consequence worth recording (not a route)

With e's convergents q_j (next partial quotient 2m): H ⇒ ‖b·q_j·π‖ ≤ b·|q_j e − p_j| ≈ b/(2m·q_j), so a
divisor of b·q_j is a convergent denominator of π whose next partial quotient is ≳ m/b². Thus
"a_{k+1}(π) = o(log q_k / loglog q_k)" would finish — but that is false for almost every real
(Borel–Bernstein) and far beyond μ(π) ≤ 7.1. Same wall as "μ(π) = 2 machinery" in the HANDOFF table.

## 5. Verdict

L1/L2 remove the sign and non-vanishing conditions and nothing else. Every reduction lands on one of:
(i) explicit linear forms in 1, e, π with exponent η > 1 and X ≠ Y (best explicit: 1.0 = pure e),
(ii) anti-approximation of π at e-adapted integers (n!, Padé denominators of e),
(iii) π-approximations with factorial denominators.
Known π-constructions are of geometric (G-function) type; e-explicit integers are of factorial (E-function)
type. The mismatch is n·log n against n in the exponent and is unconditional for geometric families.

Most promising unexplored lead: none in this direction.
