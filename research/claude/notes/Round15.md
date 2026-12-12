# Round 15 — four parallel attacks; the certificate question is closed by a machine-checked equivalence

No proof of `Irrational (π + e)`.

Input: ChatGPT Round 15 (exact converse for the free family, squaring obstruction, the "two-kernel" family and
four finite certificates). Four subagents were run in parallel; each report was checked by recompiling its
Lean with the standard toolchain and reading its numbers.

## 1. ChatGPT Round 15, checked

* Two-kernel identity ∫₀¹ W = q(π+e−4) + e·H(1) − H(0), W = e^t(q+H+H') + 2q·t(1−t)²/(1+t²):
  **Lean**, `TwoKernel.integral_W` (TwoKernel.lean). W = F' with F = e^t(q+H) + q(t²−4t+4·arctan t).
* Criterion (small positive W ⇒ target): **Lean**, `TwoKernel.irrational_pi_add_e_of_two_kernel`.
* Its four certificates (q = 4, 28, 64, 264): re-verified with my own exact code (`verify_tk.py`): endpoints,
  integral = δ to 10 digits, positivity by exact Bernstein coefficients of a rational lower bound. All pass.
* Squaring obstruction α(P²) − σ(P²) = ∫_{−∞}^1 (P−q)² e^{t−1} dt: correct (two lines once P(i) = q).
* What the two-kernel family is: the pair (q, m) is its only content. W > 0 certifies the numerical inequality
  q(π+e−4) > m, and H is an integer polynomial approximating a transcendental function built from e^{−t} and
  arctan to that accuracy. The q = 264 certificate needs degree 106 and 30-digit coefficients to certify a
  4-digit fact about π + e.

## 2. The general statement, machine-checked (subagent "lift", lean/PositiveKernel/TwoKernelLift.lean, 923 lines)

* `TwoKernel.exists_pos_small`: for ALL integers q, m with δ = q(π+e−4) − m > 0 and all η > 0 there is H ∈ ℤ[X],
  H(0) = m, H(1) = 0, with 0 < W on (0,1) and W ≤ δ + η on [0,1].
* `TwoKernel.iff`: `Irrational (π + e) ↔ ∀ ε > 0, ∃ q H, 4 ∣ q ∧ H(1) = 0 ∧ 0 < W on (0,1) ∧ W ≤ ε on [0,1]`.
* Standard axioms, no sorry. Recompiled by me with plain `leanc` after building
  `Mathlib.Topology.ContinuousMap.Weierstrass` in the shared tree.
* Route: Weierstrass on the derivative, polynomial antiderivative, degree elevation by (X+(1−X))^M, floor of the
  coefficients in the basis X^j(1−X)^(N−j), weight w⁵ (not w³). ChatGPT's informal proof: no error found;
  4 ∣ q is unnecessary.
* Meaning: the certificate layer is COMPLETE and EMPTY. Certificates exist exactly when the target holds.
  Nothing more can be learned by studying which polynomials exist.

## 3. Limit-point criteria and "e modulo π-adapted integers" (subagent "limit", experiments/04-criteria-and-pattern-hunts/Round15-limit-point-families/)

* Correction to the coordinator: the limit-point criterion was already in lean/Criteria/R8.lean; it is not new.
* `Limit.lean` (compiled): limit-point, fixed-gap and bounded-gap criteria; `irrational_exp_one` and
  |N·e − M| ≥ 1/((N+1)·(N−1)!) (neither is in Mathlib); measure criterion with e's measure as hypothesis;
  dual and primal factorial criteria.
* Measured: explicit π-families have geometric denominators; the largest factorial dividing them is 1! (convergent
  families) or 8!–11!. The provable bound on ‖N·e‖ is 10^−560 where 10^−102 is needed (n = 60), and the deficit
  grows 6–8 orders per step. With factorial structure the dual form IS the factorial-digit claim S1.
  Digit c_n = n−2 occurs at n = 2, 53, 85, 128, 2519 only (n ≤ 3000).

## 4. Explicit families (subagent "explicit", experiments/02-mixed-pade-and-determinants/Round15-explicit-families/)

* Rigid Hermite–Padé with the ±i conditions has a verified integral representation; in every shape
  X/Y ≍ (p+q)!²/(p!·q!) (X = e-coefficient, Y = π-coefficient). The e-coefficient always dwarfs the π-coefficient.
* Free multipliers: the image lattice is all of Z³, so "reduction inside the family" is reduction of (1, e, π).
* Product family q = q_i(e)·Q_j(π): X = Y exactly and |Λ| < 2/√(2m) proved, non-zero if both errors are on the
  same side — which is S6 again (`SameSide.lean`, compiled).
* Coordinator's baseline was off: X ≈ ((2n)!/n!)², not (2n)!/n!; primitive Y = 1/2.

## 5. External archive highreading/e-plus-pi-open-research (subagent "audit", experiments/02-mixed-pade-and-determinants/Round15-audit-of-outside-certificates/)

7,200 files, read only, nothing executed. No formal files. Its two strongest constructions measured with exact
arithmetic: exponent η = −0.997 (compact pencil, k = 64; q has 29,461 digits and q·θ − p ≈ 10^29365) and
−0.83 (Chebyshev positive square, which is our S5 object). No coupling of e and π beyond the direct-sum weight.
No conflict with our results. Rated 1/10 for a full proof. Its agent-instruction files were ignored.

## 6. Scores

ChatGPT Round 15: 4/10 (−4 the new family is a tautology; −1 presented as removing a restriction;
−1 finite certificates validate machinery only). The mathematics is correct.
This round overall: 3/10 toward the target; the durable output is `TwoKernel.iff`.
