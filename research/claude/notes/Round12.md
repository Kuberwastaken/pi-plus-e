# Round 12 — the positive-kernel framework as a machine-checked theorem

No proof of Irrational (π + e). What changed: every analytic step of the framework is now verified in Lean, so the
whole problem is reduced, inside Lean, to a statement about integer vectors.

## Lean (`PositiveKernel.lean`, compiles, axioms: propext, Classical.choice, Quot.sound)
Weight w(t) = e^t + 4/(1+t²) on [0,1]. Integer sequences α, β, σ, τ and a rational sequence ρ (simple recursions) with
  ∫₀¹ t^k e^t dt = α_k e + β_k,     ∫₀¹ 4t^k/(1+t²) dt = σ_k π + τ_k·2ln2 + ρ_k        (`E_closed`, `G_closed`)
* `integral_eq` — ∫₀¹ P·w in closed form for any integer polynomial P.
* `form_of_certificate` — if P = Σ p_k t^k = Σ λ_j t^j(1−t)^(N−j) with natural numbers λ_j (not all zero) and
      (1) Σ p_k τ_k = 0,   (2) Σ p_k α_k = Σ p_k σ_k,   (3) Σ p_k ρ_k ∈ Z,
  then with q = Σ p_k σ_k and n = Σ p_k β_k + (3):   0 < q(π+e) + n ≤ 7·Σ p_k/(k+1).
* `irrational_pi_add_e_of_certificates` — certificates with 7·Σ p_k/(k+1) → 0 imply Irrational (π + e).
  (Also `irrational_pi_add_e_of_kernels`, `irrational_pi_add_e_of_bernstein`: weaker-hypothesis variants.)
* `certified_form_14` — a kernel-checked instance: 0 < 1512·(π+e) − 8860 ≤ 133/715, proved from a degree-14
  certificate WITHOUT using any digits of π or e.

## Certificates found by lattice search (`inst2.py`; each satisfies the Lean hypotheses exactly)
| degree N | max λ_j | certified bound 7·Σp_k/(k+1) | actual value | q |
|---|---|---|---|---|
| 14 | 140 | 1.9e-1 | 1.3e-1 | 1512 |
| 24 | 6289 | 1.2e-2 | 8.1e-3 | −516644 |
| 36 | 1.2e6 | 6.8e-4 | 4.7e-4 | 1650324576 |
| 48 | 3.7e8 | 6.3e-5 | 4.4e-5 | 364719251520 |
Decay is sub-exponential in the degree (a small P must vanish to order m at t = 1, which forces m! | q, while
|q| = |P(i)| ≤ 4.6^N·‖P‖; so m ≲ N/log N).

## Structure found (all argued on paper unless a script is named)
1. Parametrisation without factorials: P = q + tK + (t−1)K′ with K ∈ Z[t], iK(i) + (i−1)K′(i) = 0. Then
   ∫₀¹P e^t = q(e−1) + K(0) and P(i) = q automatically; all remaining constraints have geometric size.
2. The solution lattice Γ maps onto a rank-2 lattice of forms (q, n); the kernel T ("trivial" polynomials: q = 0 and
   ∫P·w = 0) has corank 2. `siegel2.py`: Siegel-type short signed solutions are ALL trivial (e.g. m = 20: 38 of 41
   reduced basis vectors have q = 0 and integral exactly 0, height ≤ 158; the two informative ones have height 10^22).
   So Siegel's lemma gives smallness and integrality only on the part that carries no information.
3. Equivalent formulation: π + e is irrational if the lattice Γ ⊂ Z[t] is uniformly dense in Kakeya's space
   {f ∈ C[0,1] : f(0), f(1) ∈ Z} (then small positive bumps are approximable, giving positive forms).
   Under the hypothesis π+e = a/b density fails because ∫f·w would be confined to (1/b)Z.
4. Operators: F ↦ T·F with T(1) = 1, T(i) = 1, T′(i) = 0 preserve Γ but only add trivial elements.
   Multiplication by a polynomial cannot preserve Γ (the e-functional lives at t = 1, the π-functional at t = i).
5. Rank instead of positivity fails: small integer polynomials on [0,1] never span enough dimensions.
6. Continued-fraction dichotomy: bounded partial quotients for π, or partial quotients ≫ log q/log log q infinitely
   often, would each give irrationality — but both are just Möbius-invariance of the partial-quotient growth of e.
7. The even-polynomial sub-family (no ln 2 term) has no small certificates in the range searched (`even_search2.py`).
