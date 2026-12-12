# Round 15 / lift — sharp lifting for the two-kernel family

**NOT PROVED: `Irrational (π + e)`.** What is proved is the converse ("general statement") of the
two-kernel criterion, hence the full equivalence. An equivalence carries no arithmetic information.

## Files

| File | Purpose |
|---|---|
| `TwoKernelLift.lean` | the deliverable (923 lines, no `sorry`, no `native_decide`) |
| `leanl` | compile wrapper: same as `hunch/leanc` but with the private olean mirror `dep/` |
| `build_dep.sh` | rebuilds `dep/` from scratch (33 s) |
| `src/Mathlib/...` | unmodified copies of the 8 Mathlib sources compiled privately |
| `dep/Mathlib/...` | symlink mirror of the shared olean tree + those 8 modules (135 MB of symlinks) |

### Compile caveat (read this)

`TwoKernelLift.lean` imports `Mathlib.Topology.ContinuousMap.Weierstrass`. The shared prebuilt tree
(`/home/claude/mathlib/.lake/build`, 2479 oleans) does not contain it, nor `Analysis.SpecialFunctions.Bernstein`
(the module the brief told me to use), nor `NumberTheory.DiophantineApproximation.Basic`.
So `hunch/leanc TwoKernelLift.lean` fails with "object file ... Weierstrass.olean does not exist".

I did not write into the shared tree (rule: own directory only). Instead:

    /home/claude/hunch/r15/lift/leanl /home/claude/hunch/r15/lift/TwoKernelLift.lean      # 38 s, prints the 5 axiom lines

To make plain `leanc` work, someone with authority over the shared tree has to build 8 modules there, e.g.
`cd /home/claude/mathlib && lake build Mathlib.Topology.ContinuousMap.Weierstrass` (NOT run by me, untested;
compiling the same 8 files privately took 33 s). Shared tree verified unchanged after my work (2479 oleans, 0 new files).

## What is proved (all: axioms `propext, Classical.choice, Quot.sound`)

* **(a) `TwoKernel.exists_int_poly_near`** — PROVED. f continuous on [0,1], f = 0 on [0,δ₀] ∪ [1−δ₀,1]
  ⇒ ∀ ε ∃ R ∈ ℤ[X], |R − f| ≤ ε on [0,1].
* **(b) `TwoKernel.round_poly`, `TwoKernel.exists_int_poly_C1`** — PROVED. With w = t(1−t):
  for every real polynomial P (resp. every ρ with continuous derivative σ on [0,1]) and ε > 0 there is
  R ∈ ℤ[X] with w³|R − ρ| ≤ ε and w³|R′ − σ| ≤ ε on [0,1].
* **(c) `TwoKernel.small_of_irrational_of_lifting`** — PROVED. `LiftingStatement → Irrational (π+e) → ∀ ε>0 ∃ q ∈ 4ℤ, H, ...`.
* **(d) `TwoKernel.exists_pos_small`** — PROVED. ∀ q m : ℤ, δ = q(π+e−4) − m > 0, ∀ η > 0,
  ∃ H ∈ ℤ[X], H(0) = m, H(1) = 0, 0 < W on (0,1), W ≤ δ + η on [0,1]. No divisibility hypothesis on q.
* **`TwoKernel.iff`** — PROVED. `Irrational (π + e) ↔ ∀ ε>0, ∃ q H, 4 ∣ q ∧ H(1) = 0 ∧ (0 < W on (0,1)) ∧ (W ≤ ε on [0,1])`.
  (m is H(0); the ← direction is the coordinator's `irrational_pi_add_e_of_two_kernel`, copied verbatim as Part 0.)

Nothing among (a)–(d) is left unproved.

## Route chosen for (b) — and why it is not the one in the brief

The brief suggested Bernstein polynomials of f with rounded coefficients and an exponential bound on the
rounding error. I used a two-stage route that needs no property of Bernstein operators:

1. Mathlib's Weierstrass theorem (`exists_polynomial_near_of_continuousOn`) applied to the *derivative* σ,
   then a polynomial antiderivative (`exists_antideriv`) and the mean value inequality: a real polynomial P
   with |P − ρ| ≤ ε, |P′ − σ| ≤ ε.
2. Rounding a real polynomial (`round_monomial`, `round_poly`): c·Xⁱ = Σ_l c·C(M,l)·X^{i+l}(1−X)^{M−l}
   (degree elevation by (X + (1−X))^M = 1), replace each coefficient by its floor. The error is
   Σ_l e_l X^{i+l}(1−X)^{M−l} with |e_l| ≤ 1; with M = 3n+1 each term, multiplied by w³, is ≤ 1/n³ in value
   and ≤ (i+M)/n³ in derivative, by the elementary inequality t(1−t)ⁿ ≤ 1/n (Bernoulli). There are 3n+2 terms,
   so both errors are ≤ 5(i+4)/n.

The weight w³ replaces "vanishing near the end points" in the rounding step, so the rounding lemma holds for
ALL real polynomials. Price: the error is O(1/n), not exponential, and the lifting uses H = H0 + w⁵R
(three powers for the rounding weight, one for the derivative, one for the final weight w) instead of w³R.

## Proof of (d) as formalised

1. `H0 q m c d` = (m + (−q−m)X + cX²)(1 − 10X³ + 15X⁴ − 6X⁵) + (−q(X−1) + d(X−1)²)(10X³ − 15X⁴ + 6X⁵),
   jets H0(0)=m, H0′(0)=−q−m, H0″(0)=2c, H0(1)=0, H0′(1)=−q, H0″(1)=2d (`H0_jets`).
   With c = |m|+|q|+1, d = −|q|−1: s0 = q−m+2c > 0, s1 = q−2d > 0, and (`hasDerivAt_W`)
   W0(0) = W0(1) = 0, W0′(0) = s0, W0′(1) = −s1·e.
   Hence (`local_bounds_zero/one`) c0·min(t,1−t) ≤ W0 ≤ C0·min(t,1−t) for min(t,1−t) < r.
2. `exists_target`: a = min(r/4, 1/8, δ/(4C0), η/(8δ+4η)); θ(t) = max(0, min(1, 2 − min(t,1−t)/a));
   λ = (δ − ∫θW0)/∫(1−θ); c = (1−θ)(λ − W0). Then c is continuous, zero within a of the ends, ∫₀¹c = 0,
   and μ·w ≤ W0 + c ≤ δ + η/2 on [0,1] with μ = min(c0, λ).
3. `exists_rho_sigma`: Ψ = ∫₀ᵗ c vanishes on (−∞,a] ∪ [1−a,∞) (uses ∫₀¹ c = 0);
   ρ = Ψ/(eᵗw⁵), σ = quotient-rule expression; HasDerivAt ρ σ everywhere, σ continuous,
   and eᵗw⁴(wσ + (w + 5(1−2t))ρ) = c.
4. R from (b) with ε₁ = min(μ/42, η/42); H = H0 + (X(1−X))⁵R. `W_add` gives
   W − (W0 + c) = eᵗ·w·[w·w³(R′−σ) + (w+5(1−2t))·w³(R−ρ)], so |W − (W0+c)| ≤ 3·w·7ε₁ = 21ε₁w.
   Positivity: W ≥ (μ − μ/2)w > 0 on (0,1). Upper bound: W ≤ δ + η/2 + η/2.

## Check of the informal proof (the other model's sketch)

No error found. Precise remarks:

* **4 ∣ q is not needed, and neither is 2 ∣ q.** The sketch needs q even only because it fixes H0″(1) = q−2.
  Any integers c, d with q−m+2c > 0 and q−2d > 0 work, so the lifting theorem holds for every integer q.
  (4 ∣ q is kept in `iff` only to match the stated family.)
* Step 1 (jets, endpoint values s0 and 2e of W0/w): correct; formalised in the generalised form above.
* Step 2 + 4: correct. I replaced the abstract target W* = w·h by the explicit cut-off target, which makes
  the correction vanish near the end points *by construction*.
* Step 3 (the sup-closure of {(D+1)(w³R)/w} equals {h : h(0)=h(1)=0, ∫eᵗwh = 0}) was NOT formalised as stated
  and is not needed: only one instance is used, and with the cut-off target the "reduce to compactly supported h
  while keeping ∫eᵗwh = 0" step disappears. I read the argument and found no error, but the closure
  characterisation itself is unverified by machine.
* The sketch's phrase "rounding error is exponentially small" is about C¹, where the derivative of each basis
  element costs a factor N; still exponentially small. The sketch also uses, without proof, C¹ convergence of
  Bernstein polynomials (true, not in Mathlib). Neither is a gap; both are bypassed here.

## What this does and does not mean

`TwoKernel.iff` is a completeness theorem: a pair (q, m) with 0 < q(π+e−4) − m < ε ALWAYS lifts to a positive
certificate. So "find a positive W" has exactly the content of "find q with ‖q(π+e)‖ small and nonzero", i.e. the
irrationality of π + e itself. No route to the target comes out of this file.
Lead: none from this direction.
