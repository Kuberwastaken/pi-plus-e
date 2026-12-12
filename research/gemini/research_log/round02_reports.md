# Round 2 claims to audit (all agent-reported; Lean files compile per the coordinator)

## m1_gompertz (no Lean)
- **Laguerre recurrence for Gompertz.** Q_{n+1} = (2n+2)Q_n − n²Q_{n−1}, with Q_n = Σ C(n,j)²j!.
  - Casoratian: Q_{n+1}P_n − Q_nP_{n+1} = −(n!)².
  - R_n = Q_nδ − P_n ≈ √π·e^{1/2}·n^{−1/4}·n!·e^{−2√n}.
  - The max observed gcd(P_n,Q_n) is far too small (log gcd ≤ 29 for n < 3000).
- **Stokes line.** Q_n² + (e/π)²R_n² = (e/π)·n!²·n^{−1/2}·(1 − κ/n + …) with κ → 5/32. This is claimed to carry no arithmetic content.
- **Congruences.** Q_n ≡ Q_{n mod p} (mod p), via Lucas. Hence 3 ∤ Q_n, 5 ∤ Q_n, and 7 | Q_n iff n ≡ 2 mod 7.
- **Meta-obstruction.** Every congruence or divisibility for an integer recurrence holds for all aQ_n − bP_n, so it cannot distinguish δ from a rational. The remaining gap is large-prime factorisation (abc-type).
- **Verdict claimed:** the Gompertz gate is closed, so the mechanism is dead for π+e.

## m2_seqdet (Lean: /home/claude/hunch/m2_seqdet/SeqDet.lean, category (a) infrastructure)
- **The gap is unbounded.** The round-1 gap "w·λ² ≈ 225 needed vs < 4" is not a constant factor; it grows like w/log²w. Required/available ≈ 10^3.9 at w = 10³, and ≥ 10^995 at the w forced by q > 10^500.
- **No extra saving from the inherited structure.**
  - The recurrence adds no vanishing or collisions.
  - Consecutive centres are Liouville-saturated (Wronskian ±2q²).
  - Exact signs help only by a constant.
  - The arithmetic of B_n works against a Ridout gain: many small primes never divide B_n.
- **Pincherle.** By Pincherle, the full structure is equivalent to H.

## m3_lifting (Lean: /home/claude/hunch/m3_lifting/Reflection.lean)
- **`M3.irrational_add_of_reflection`**, category (a).
  - Statement: let A be a commutative ring and χ, χ' : A →+* ℝ with ker χ ⊆ ker χ'. Suppose xe, xp ∈ A with χ xe = χ' xe = x, χ xp = y, χ' xp = −y, and y ≠ 0. Then Irrational (y + x).
- **`M3.irrational_pi_add_e_of_signSym`.** SignSym (every P ∈ ℚ[X0,X1] with P(e,π) = 0 also has P(e,−π) = 0) implies Irrational(π + e). Category (b).
- **`signSym_of_injective`.** Algebraic independence of e and π implies SignSym.
- **`pi_not_mem_Qe_of_signSym`.** SignSym implies π ∉ ℚ(e), so SignSym is strictly stronger than the target.
- **Correct identity.** E₁(iz) − E₁(−iz) − 2i·Si(z) ≡ −iπ (the reviewer's version had the opposite sign on 2i·Si).
- **Failing input in Beukers' lifting.** The trivial-zero step (Cor 2.2 / Prop 4.1) fails, not André's singularity theorem.
  - For mixed systems the realisation brings in Stokes constants (π) into coefficients.
  - The R-ring version of FR's Conjecture 3 would imply the target via the Stokes reflection χ'.
  - It is stronger than Gompertz-hard, and it is a fragment of the Fresán–Jossen exponential period conjecture.
- **Calegari–Dimitrov–Tang (arXiv:2510.04156 §3.3).** Their π-transcendence proof needs π in a number field and has no exp anywhere. Under π = r − e the coefficients land in ℚ̄[e], so the route is blocked.

## m4_qtestbed (no Lean)
- **Fixed q.** Type-II Padé for mixed q-pairs has heights ~N³ at fixed q = 1/2, 1/3. The controls (E+E, G+G) also give N³, so this is not specific to mixing.
- **Literal shared-pole pair.** The pair (1/(z;q)_∞, Σzⁿ/(1−qⁿ)) gives N² heights but fails by a fixed p^{N²/2} (effective δ = 7/8 < 1).
- **Scaling window q = e^{−c/N}.** Nothing survives; even single-function Padé dies.
- **Obstruction.** You need denominator(q) = 1/|q|, which requires 1/q to be an integer (or Pisot / imaginary-quadratic). Admissible |q| ≤ 0.755 (plastic number).
- **Literature.** No result on linear independence of {1, e_q, π_q} was found.

## m5_modone (Lean: /home/claude/hunch/m5_modone/M5_ModOne.lean)
- **`gap_quarter`, category (a), claimed new and sharp.** For any real x: either x ∈ ℤ + ℤ(e−1)/2, or limsup n·‖B_n x‖ ≥ 1/4.
- **`xstar_spec`.** Take k_{n+1} = (4n+2)k_n + k_{n−1} + 1 with k_0 = k_1 = 0, and x* = lim k_n/B_n ≈ 0.1558983204098….
  - Then n·‖B_n x*‖ ≤ 1/4 for all n ≥ 1.
  - 1, e, x* are ℚ-linearly independent.
  - So 1/4 is sharp, and "B_nπ mod 1 has infinitely many accumulation points" is strictly stronger than the target.
- **No finite certificate is possible.** Numbers r − e are dense.
- **Exponential sums are a dead end.** B_n grows super-exponentially.
- **Under H.** The number of accumulation points is |R_b|, the number of residues of B_n mod b, which is unbounded for b > 10^250.

# Adversarial review verdict (Claude Fable)

**Overall.** No route from rounds 1–2 is live, and none of the reported obstructions, even the wrong ones, reopens a route.

**Keep:**
- M5 `gap_quarter` and `xstar_spec`: a sharp 1/4 constant for e-convergent rigidity. It improves the ~1/16 that the Kraaikamp–Liardet criterion gives here. Whether the 1991 paper already has the sharp constant is unverified.
- M5 `Bs_mul_exp_sub_As`, `lattice_of_rec`.
- The m1 exact identities: Gompertz Laguerre closed form, the Casoratian −(n!)², and the Lucas congruence.
- `irrational_add_of_reflection`, but only as a small utility.

**Discard:**
- M2 `pair_integer_of_errors`: vacuous, an identity that holds for any reals.
- The SignSym family as "progress": it is ⇔ π ∉ ℚ(e, π²).
- m1's "congruences can't help" principle: false in general. Apéry-type proofs use common divisors, so the Gompertz CF is dead only empirically.
- m4's "1/q must be an integer": overstated.
- The m3 Stokes-lifting narrative: circular. Φ₀ is a formal constant, and the real χ' is not ℝ-valued.

**Corrections:**
- The identity E₁(iz) − E₁(−iz) − 2iSi(z) = −iπ holds only for Re z > 0 (branch cuts).
- The κ → 5/32 constant belongs to the z = −1 Euler-series recurrence, not the Gompertz Q_n.
- `gap_quarter`'s Lean conclusion 2x ∈ ℤe + ℤ is slightly weaker than the reported lattice; this is harmless.

**New pointer.** Gosper's π_q is a modular form and 1/(q;q)_∞ is an eta value, so Nesterenko plausibly gives the q-analogue of algebraic independence for algebraic q. This is the reviewer's own derivation, with no citation located. The q-world proof is modular, not Padé, and it degenerates as q → 1.
