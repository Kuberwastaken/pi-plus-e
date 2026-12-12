# Round 7 — literature sweep, pattern hunt, leading-coefficient criterion

No proof of Irrational (π + e).

## 1. New Lean theorem (`LeadCoeff.lean`, compiles, standard axioms only)
* `den_dvd_lead_of_small`: θ = a/b in lowest terms, W ∈ Z[T] of degree ≤ d, |W(θ)|·b^d < 1  ⇒  b | (top coefficient of W).
* `irrational_of_small_polys`: given a proved denominator bound B (shape of `den_ge_d500`), θ is irrational as soon as
  for every b ≥ B some integer polynomial has |W(θ)|·b^deg < 1 and top coefficient not divisible by b.
* `irrational_of_monic_small_polys`: monic version.
Effect: "two small polynomials with no common rational root" (Rounds 5-6) weakens to "top coefficient not
divisible by b". With the ladder, any top coefficient below 10^250 in absolute value qualifies.
What is still missing is unchanged: an explicit family with |W_n(π+e)|^(1/deg) → 0.

## 2. Why explicit families fail and counting families do not help (argument, not machine-checked)
Explicit: W = Σ_k Ã_k (-1)^k V^(k)/k! with V a polynomial small at π and Ã_k/B̃ simultaneous approximations to e^k is
integral with top coefficient 2B̃, but needs B̃·ε exponentially small while Dirichlet forces B̃·ε ≥ B̃^(1-1/m) ≥ 1.
Counting: the lattice {Q : ρ_m Q ∈ S_n(Z[T])} has index B_n^(d+1) and rank d-m+1, so short vectors exist and give
integer W small at π+e. Under the hypothesis they all lie in the hyperplane W(a/b) = 0; "evaluate at a/b" is then a
short dual vector. Irrationality ⇔ these lattices have no such dual vector, i.e. their last minimum is small.
Rational approximations of π+e are exactly the short dual vectors, so this is the continued fraction of π+e again.

## 3. Pattern hunt on the true best forms (`mine.py`, `mine_output.txt`)
441 distinct best forms a + b e + c π up to height 2^1100: exponent 1.99-2.49, median 2.006 (Dirichlet saturated).
Heights grow geometrically (mean log step 1.08-1.21), recurrence multipliers look random, 1000-smooth part of the
coefficients is 1.7 % of their size, Jacobi-Perron digits of (e, π) show no pattern.
Caveat: the control (1, e, e²), which does have Hermite structure, looks the same in these statistics,
so this instrument is weak. Result: nothing found, not "nothing there".

## 4. Literature (searched 2026-12-01)
* Yu, arXiv:2606.17303 — states the problem is open; no-go audit for low-complexity Apéry-type certificates.
* OpenAI, "The irrationality exponent of π is 2" (24 Sep 2026) — separated-weight interpolation on the exponential
  curve, rows at RATIONAL approximations of the period, ineffective. Liu-Jiang-Zhang arXiv:2610.10192: μ(log r)=2.
  arXiv:2610.28079 §9: the method loses a factor d when the target has degree d ("degree loss"). Under
  π + e = a/b the approximants of π lie in Q + Ze, degree infinite. Also μ(π)=2 is exactly what the hypothesis
  predicts (π would inherit e's exponent 2), so it gives no contradiction.
* Ramanujan Machine, arXiv:2610.27799 — 1, ζ(3), ζ(4) linearly independent via one conservative matrix field;
  e/π mixtures not treated; raw forms needed an arithmetic refinement. Works inside ONE hypergeometric family.
* arXiv:2610.16603 — E (values of E-functions) is not a field; exponential sums are units only if α e^β.
  Consequence under the hypothesis: π = a/b - e ∈ E but 1/π ∉ E. Neither half is known or refutable today.
* Fischler-Rivoal arXiv:2301.13518 — every G-value is a polynomial in E-values and Э-values; conditional results only.
* Calegari-Dimitrov-Tang (ICM 2026) — holonomy bounds, G-functions only.
* Catalan's constant: the OpenAI preprint is listed as unverified (Wikipedia); a separate claimed proof (Sun) has a
  published critique (arXiv:2609.22339). Earlier rounds treated it as settled; treat as claimed.
Nothing found that handles one exp-value (e) and one exp-period (π) together.

## 5. Why no single integral gives a coupled form in 1, e, π
For ∫ e^f ω on a chain made of a segment (boundary terms give e) and a loop (residue gives 2πi): if ω is exact the
loop contributes nothing; if ω has a residue the segment contributes Ei / erf-type constants. So a + b e + c π only
arises as a direct sum of two unrelated integrals. Every 2024-26 linear-independence proof found above uses a single
non-split object.


> ERRATUM (Round 8): §2 misstates the direction of Dirichlet's bound and §5's stated reason is not an obstruction. See docs/ERRATA-rounds-6-7.md.
