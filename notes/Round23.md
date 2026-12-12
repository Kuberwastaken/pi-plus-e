# Round 23 — Hermite's theorem in Lean; audit of ChatGPT's determinant round; dichotomy upgraded; algebraic-relation frontier

**Status: no proof of `Irrational (π + e)`.** Nothing below changes that.

## 0. Hermite's theorem, machine-checked (lean/Transcendence/Hermite.lean, standard axioms, no sorry)

The pinned Mathlib has only the analytic half of Lindemann–Weierstrass (`exp_polynomial_approx`). Applying it to
f = ∏_{k=1..d}(X − k) and a prime p beyond the constant term gives, with no hypotheses:

* `transcendental_exp_one : Transcendental ℚ (rexp 1)` — e is transcendental.
* `transcendental_add_or_mul` — π + e or π·e is transcendental.
* `irrational_add_or_mul` — **π + e or π·e is irrational.** This is the strongest unconditional statement about
  π + e in the literature; it is now a compiled theorem here.
* `unique_exceptional` — if π + f(e) and π + g(e) are both rational (f, g ∈ ℚ[X]), then f − g is a constant.
  So at most one rational t makes π + t·e rational, and at most one n ≥ 1 makes π + eⁿ rational.

These are classical. Upstream Mathlib may contain Hermite's theorem by now; I did not check.

## 1. Audit of ChatGPT "Round 22" (interpolation determinant for μ(π) = 2)

| Claim | Verdict | How checked |
|---|---|---|
| A_{n+2M} ≡ A_n, B_{n+2M} ≡ B_n (mod M) for the Padé numerators/denominators of e | **True for all M ≤ 300, n ≤ 1400−2M** (329,700 checks) and stated too weakly: the period is M, with A_{n+M} ≡ A_n and B_{n+M} ≡ (−1)^M·B_n. Reason: the product of the transfer matrices over one residue period is the constant involution [[2,−3],[1,−2]] mod M for odd M and the identity for even M (M ≤ 12 displayed, sharpened form checked for M ≤ 300). | `audit.py`, own code |
| 7-adic zeros: v_7(B_n) ≥ r has density 2/7^r | consistent for r = 1, 2 (28 of 98, 28 of 686) | `audit.py` |
| Supply asymptotic N_x(ε) ~ (2√π·ḡ/b)(ε log 1/ε)^(−3/2) for x = a/b − e | **Order of magnitude consistent, constant not confirmable.** Exact counts at ε = 0.05 … 0.005: ratio to the claim rises 0.69 → 0.87 for b = 1, but is 1.25, 1.11, 3.5 for b = 3, 7, 9 and still falling. The O_b(1/ε) term dominates at reachable ε for b ≥ 3. The qualitative statement that matters (supply ≪ ε^(−2)) holds: 714 pairs at ε = 0.005 against ε^(−2) = 40,000. | `supply.py`, exact enumeration over convergents and extreme intermediate fractions |
| Confluent-Vandermonde divisor, greedy columns, merged analytic estimate (its §§2–5) | **Not audited.** Internal identities I spot-checked are right (distinct-degree sum; simplex integral 2λ^(m+2)/(m+2)!). I did not check them against the preprint's determinant. Its tests are on synthetic matrices. | — |

**Why the whole direction cannot reach the target.** I read the parameter section of the preprint
(`conclusion.tex`). Its contradiction hypothesis is: *arbitrarily large q with |π − p/q| ≤ q^(−ν), ν > 2 fixed*, and
it consumes m = m(ν) such approximants at successively separated scales, with m fixed before the degree limit.
Under H that hypothesis is simply false for every ν > 2, because H gives π the irrationality measure of e. So the
theorem, and any constant-factor improvement of it, is silent about H. To contradict H the method would have to
work with ν = 2 + ε(q), ε(q) ≈ log log q / log q, i.e. with m → ∞ together with q: a different theorem (an
effective logarithmic-scale measure for π), which is exactly the open statement recorded in Round 21.
ChatGPT's §6 reaches the same conclusion quantitatively; the hand-off already listed this family as failed.

A sharper way to see the gap (my heuristic, not derived from the preprint): write the k-th approximant's
quality as q^(−2−ε_k). The collision saving is quadratic in ε, and the comparison needs roughly
Σ ε_k² ≳ log m. Under H, ε_k ≈ log(2k·g²/b²)/(k log k), so **Σ ε_k² converges** (multiples included: Σ k^(−3/2)).
Almost every real number also has Σ ε_k² < ∞. The determinant excludes only non-generic approximation behaviour;
H makes π generic at that level.

## 2. Dichotomy, upgraded (lean/Transcendence/AlgIndep.lean, compiled, standard axioms)

Given Nesterenko's theorem as a hypothesis (π and e^π algebraically independent):

* `transcendental_over_e`: any relation A·e + B·π = C with B ≠ 0 makes **e^e transcendental over ℚ(e)**. With
  Hermite's theorem this reads: *e and e^e are algebraically independent*.
* `irrational_or_algIndep`: π + e is irrational, or e^e is transcendental over ℚ(e).
* `transfer`: under a relation, any real g transcendental over ℚ(π, e^π) is transcendental over ℚ(e, e^e).
  With Nesterenko's three-number theorem and g = Γ(1/4): *e, e^e, Γ(1/4) are algebraically independent*.

So "π + e rational" would settle, positively, the algebraic independence of e and e^e — a problem regarded as
far out of reach. This is a stronger price tag than Round 22's "e^e transcendental", not progress on the target.
No literature search done; no novelty claim.

## 3. Algebraic-relation frontier (experiments/01-denominator-frontiers/Round23-polynomial-relation-frontier/algfront.py; Arb + LLL + exact Gram–Schmidt; not Lean)

No polynomial relation P(π, e) = 0 with integer coefficients, total degree ≤ d, all non-constant coefficients
bounded by H:

| degree ≤ | monomials | digits used | H |
|---|---|---|---|
| 2 | 5 | 1,000,000 | 10^166665 |
| 3 | 9 | 500,000 | 10^49998 |
| 4 | 14 | 400,000 | 10^26665 |
| 6 | 27 | 200,000 | 10^7140 |
| 8 | 44 | 100,000 | 10^2219 |

Degree 2 covers π + e, π − e, π·e, π/e at once: none is a ratio of integers below 10^166665.
The certificate is basis-independent: every nonzero lattice vector is at least min‖b_i*‖ long, and ‖b_i*‖² is
computed exactly as a ratio of Gram determinants. Finite evidence only.

## 4. Ideas run and discarded this round

* H ⟺ tan(e) = tan(r) for a rational r ⟺ e^{2i} and e^{2ie} multiplicatively dependent. A clean restatement
  (Schanuel for {1, e, i, ie}); nothing known reaches α^β with both α = e^i and β = e transcendental.
* Schneider–Lang with z, e^z, e^{iz} on ℤ + ℤπ: values lie in ℚ(e^{1/b}, e^{i/b}, e^e), transcendence type ≥ 3,
  three functions. One function short, as in Round 22.
* Transfer in the other direction (a number provably algebraic over ℚ(π) and provably transcendental over ℚ(e)):
  Siegel–Shidlovskii values (√π·erf(1), Bessel values) are transcendental over ℚ(e), none is known algebraic
  over ℚ(π). Would need "π is not an E-function value", which is the open E/G separation again.
* p-adic continuity of n ↦ A_n, (−1)^n B_n (they are Bessel polynomials y_n(±2)): gives the congruences above,
  no archimedean information about π.

## 5. Scores

ChatGPT Round 22: **5/10**. −2 the method was already known to need a hypothesis H makes false (hand-off table);
−1 the determinant improvements are tested only on synthetic matrices; −1 "genuinely improved lower bound"
oversells a gain capped at 1/(m+2); −1 the asymptotic constant is not confirmable and lower-order terms dominate
for b ≥ 3. Credit: honest status line, a real congruence theorem, a correct obstruction.

This round (mine): **4/10**. −4 target untouched; −1 Hermite's theorem and its corollaries are 150 years old; −0.5 the upgrade is a corollary of last round's argument;
−0.5 the frontier is finite evidence. Credit: Hermite's theorem and the classical π + e / π·e disjunction compiled without
hypotheses, an independent audit with a sharpened congruence, a compiled stronger dichotomy, the largest relation
frontier so far.
