> **Historical.** This was the repository's README through Round 26, before OpenAI's release of 12 Dec 2026. File paths are updated to the current layout; the text is otherwise unchanged. The current front page is `../README.md`.

# π + e: a Lean layer

Whether π + e is irrational is open. This repo does **not** prove it.

It contains:
- a ladder of Lean-checked results that rule out ever-larger denominators,
- two reduction theorems that isolate exactly what a proof would need,
- an analysis of why every currently available tool falls short.

Everything in `lean/PiPlusE/Basic.lean` compiles against Lean 4.33.1 and Mathlib `0df444a` (the revision DeepMind's formal-conjectures pins), with no `sorry` and no `native_decide`.
`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for every theorem.

## What is proved

| Theorem | Statement |
|---|---|
| `den_ge_d20` … `den_ge_d500` | If π + e = p/q with q > 0, then q ≥ N, where N has 10 / 21 / 31 / 51 / 101 / 251 digits at 20 / 40 / 60 / 100 / 200 / 500 certified digits of π and e |
| `farey_bound` | A rational strictly between Farey neighbours p₁/q₁ < p₂/q₂ has denominator ≥ q₁ + q₂ |
| `irrational_pi_add_e_of_simultaneous` | If qₙπ and qₙe both tend to integers and every b ≥ 2 fails to divide qₙ infinitely often, then π + e is irrational (contributed by the independent review) |
| `irrational_of_dominance` | If qₙx and qₙy tend to integers and the errors fail to cancel infinitely often, then x + y is irrational. This restates irrationality (non-cancellation ⇔ qₙ(x+y) ∉ ℤ) rather than reducing it |
| `factorial_mul_exp_one_near_int` | m!·e lies within (m+2)/(m+1)² of an integer |
| `irrational_pi_add_e_of_factorial` | If, for every b > 0, the numbers b·m!·π stay ε away from the integers infinitely often, then π + e is irrational. This is the formalised easy direction of the factorial/Cantor criterion; Yu (arXiv:2606.17303) proves full equivalences |
| `irrational_pi_add_e_or_pi_sub_e` | At least one of π + e and π − e is irrational |

### How the denominator ladder works

- **π bounds.** `experiments/01-denominator-frontiers/ladder-witnesses/piwitness.py` ports Mathlib's own Mathematica witness generator. It reproduces Mathlib's 20-digit lists exactly, re-checks every witness in exact rational arithmetic, and extends them to 500 digits.
- **e bounds.** These come from `Real.exp_bound`, the Taylor remainder for exp, using up to 254 terms.
- **Farey bracket.** `experiments/01-denominator-frontiers/ladder-witnesses/farey.py` finds the deepest Farey pair around the certified interval for π + e, and Lean checks the bracket.
- **One workaround.** Mathlib's `norm_num` refuses powers with exponents above 256. The 200- and 500-digit rungs therefore split 2⁸³⁷ and similar powers into products before evaluating.

More digits never lower the bound, but no finite-precision numerical certificate can prove irrationality. The value of the ladder is formal certification, not a record: the trillions of known digits of π and e give far larger bounds informally by the same Farey argument.

## Why it isn't finished: the barrier

Suppose π + e = s, a rational. Then π = s − e. A proof needs a property of π that contradicts this.

**Transported to s − e, every proved property of π becomes a statement about e that is either known or open and expected true.** None of them gives a contradiction:

- Irrationality, transcendence (Lindemann), and the irrationality measure μ(π) < 7.1033 (Zeilberger–Zudilin 2020; a 2026 preprint by Bai claims 7.1019) all hold for s − e, which has μ = 2.
- Nesterenko (π, e^π, Γ(1/4) algebraically independent) becomes "e and e^e are algebraically independent". So rationality of π + e would imply that e^e is transcendental, itself a famous open problem. This is a folklore one-line argument.
- Baker (e.g. π/log 2 and π + log α transcendental) and e^{iπ} = −1 transport to statements about e, log 2 and e^{ie} that are open.

**Generic arguments cannot work.** Pigeonhole and Dirichlet apply to s − e just as well as to π.

**What rationality would force on π:**

1. **Factorial behaviour.** b·m!·π would approach the integers like b/m, mirroring m!·e.
2. **A Hurwitzian continued fraction.** π would be a rational Möbius image of e, with quasi-periodic partial quotients of e-type, aₙ = O(n). The believed-true sufficient condition is that π's partial quotients satisfy aₙ > Cn infinitely often for every C. The margin is thin: a generic real only has aₙ > n log n infinitely often. Even "π has unbounded partial quotients" is open.

**Structural form of the obstruction.** Every classical proof about π goes through exp, with iπ as an argument, since e^{iπ} = −1. Separating π from e therefore means mixing an exp-value at an algebraic point (Lindemann–Weierstrass territory) with a logarithm of an algebraic number (Baker territory).

- **Schanuel.** Independence of π and e is the n = 2 instance of Schanuel's conjecture with x = (1, iπ).
- **Fischler–Rivoal.** Equivalently, it follows from their conjecture E ∩ G = Q̄, which they describe as out of reach (arXiv:2301.13518). Since π is a G-value and G is a ring, π + e ∈ Q̄ would put e = s − π in E ∩ G.
- **Neighbours are known.** π + log 2 (Baker), e + e^{√2} (Lindemann–Weierstrass) and π + e^π (Nesterenko) are all settled; π + e is exactly the mixed exp/log case.
- **No crossed construction works.** No known Hermite–Padé or Apéry-type construction lives in both worlds, and crossed constructions fail to synchronise (Yu, arXiv:2606.17303).

A proof therefore needs a new theorem: a genuinely mixed E/G approximation construction, or new Diophantine information about π. More precision or search won't supply it.

An independent review (Claude Fable) ranked every candidate route at 1/10 or below. That included mixed linear forms, a Ramanujan-Machine-style search, factorial-base equidistribution, and contradictions from Nesterenko or Baker. The review's recommended next deliverable is a formalisation of Liouville's 1840 theorem that e is not a quadratic irrational. That would give the classical unconditional fact that π + e and π·e are not both rational.

## The hunt (30 Nov 2026): five parallel attack routes, all dead

Five agents each attacked the full theorem on a different route, behind a tamper-resistant checker (`tools/check.sh`).
- **The checker.** It accepts only `theorem PiPlusE_main : Irrational (Real.pi + Real.exp 1)`, restated with fully qualified Mathlib names in a separate file. It rejects `sorry`, `axiom`, `native_decide`, macros, shadowing tricks and non-standard axioms.
- **Controls.** It was tested against three cheats, which it rejects, and against a genuine proof of a true theorem, which it accepts.
- **Result.** Nothing passed. Every Lean file in `Hunt/` compiles, with only `propext`, `Classical.choice` and `Quot.sound`.

| Route | Where it died | Lean worth keeping |
|---|---|---|
| R1 mixed Hermite–Padé (shared denominator for e and π) | Mixed E/G Padé systems have heights ~exp(cN²) and both errors grow; factorial and lcm denominators make q_n divisible by every b, killing the divisibility criterion | `den_dvd_eventually_of_rational` (necessity theorem), `irrational_pi_add_e_of_rough` |
| R2 extend the 2026 μ(π)=2 interpolation-determinant method | Roth-type gap needs w·λ² > ~225, but e-type approximations give w·λ² < 4 (≤ 0.022 observed); exact-value Gelfond count is one exponential direction short (dℓ = 2 < d+ℓ = 3) | obstruction certificates only |
| R3 rigidity of approximations via e's Padé denominators B_n | Proved that n·‖B_n x‖ → 0 already forces x ∈ ℤ + ℤ(e−1)/2, so any incompatible property of π is equivalent to ℚ-independence of 1, e, π: no slack | `Bs_mul_exp_sub_As` (exact integral error formula), `forward_rigidity`, `rigid_iff`, `rigid_pi_iff_dependent` |
| R4 Ramanujan-Machine search (259M continued fractions, ~19M order-3/4 recurrences) | Found 0 identities for π±e (418 known π/e ones rediscovered as control); combining separate schemes needs δ_π·δ_e ≥ 1 while explicit π schemes reach δ ≈ 0.16 | `irrational_pi_add_e_of_same_sign`, `irrational_pi_add_e_of_coprime_consecutive` |
| R5 wildcard (double exponentials, Nesterenko, E-value units, modular forms, …) | Every known theorem about π is a genericity lower bound that π = r − e inherits from e; the Fischler–Rivoal unit bridge needs 1/π ∈ E, conjecturally false | **`exp_one_not_quadratic` (Liouville 1840), `irrational_exp_one`, π+e or π·e irrational** (and π/e, π+1/e, π²+e² variants) |

**Shared diagnosis.** A proof needs a positive structural property that π has and e lacks. Examples would be a mixed E/G-function approximation system, exceptional approximations to π, or "e is not a G-value". No current tool supplies any of these. The strongest unconditional statement, π + e and π·e are not both rational, is now formalised in `lean/Transcendence/R5_Liouville.lean`.

## Build

```bash
lake update && lake build      # compiles Mathlib's dependency cone from source if no cache is available (about 1 hour on 2 cores)
cd scripts && python3 gen_lean.py 20 40 60 100 200 500 && mv lean/PiPlusE.lean ../PiPlusE/Basic.lean   # regenerate from the witnesses
```

Credits: Kuber Mehta, with Claude (Anthropic), 30 Nov 2026.


## Rounds 6-7 (Dec 2026)

* `experiments/02-mixed-pade-and-determinants/Round06-pi-only-control/` — calibration: the trivial baseline is exponent +1; Padé-at-a-point constructions reach at most ~D against a need of D+n.
* `lean/Criteria/LeadCoeff.lean` — leading-coefficient criterion (Lean, standard axioms): if π+e = a/b then b divides the top coefficient of every integer polynomial W with |W(π+e)|·b^deg < 1. Nonvanishing reduces to the top coefficient; the missing ingredient is an explicit small family.
* `notes/Round07.md` — literature sweep (searched 2026-12-01), pattern hunt on best forms (nothing found), lattice reformulation.
* `Round8/` — independent review. `ERRATA.md` corrects Rounds 6-7 (baseline at fixed degree is η → d, not 1). `R8.lean`: b-free factorial criterion and the "shift" criterion. `HANDOFF.md`: the four equivalent open sub-claims and the list of dead routes.
* `Round9/` — two outside proposals tested (3-adic certificate; CM group, generating function, wider E-function identity search): all negative. `Digits.lean`: exact factorial-digit criterion. `docs/HANDOFF.md` is now v2 (equivalences corrected).
* `Round10/` — the six outside directions taken to a number (zero-estimate count, Artin–Hasse, explicit anisotropic family, wider E-function identity search): all fail their first quantitative test. See `notes/Round10.md`.
* `experiments/03-positive-kernel-certificates/Round11/` — positive-measure framework (ChatGPT) verified and made linear via a Bernstein-type basis; lattice search yields certified positive integer forms down to 10^-14.5 at degree 32, but no explicit family. Sub-claim S5 added to `docs/HANDOFF.md` (v3).
* `lean/PositiveKernel/PositiveKernel.lean` — the positive-kernel framework fully formalised: `irrational_pi_add_e_of_certificates` reduces π+e to the existence of integer "certificates"; `certified_form_14` is a kernel-checked instance (0 < 1512(π+e) − 8860 ≤ 133/715, no digits used). `notes/Round12.md` has the structure results; `docs/HANDOFF.md` is v4.
* `Round13/` — `FreeFamily.integral_free` and `irrational_pi_add_e_of_free` (Lean): a two-parameter family (integer q, integer polynomial U) for which the integral equals q(π+e) minus an integer with no side condition; the open part is now a pure approximation statement. ChatGPT's Frobenius structure verified. `docs/HANDOFF.md` is v5.
* `Round14/` — ChatGPT's density/classification theorems checked; `Cone.lean`: the Round-13 hypothesis implies irrationality of every A·e + B·π in a cone, and the whole positive-kernel programme reduces to a one-line statement about fract(q·e) + fract(q·π). Brute force over q matches every certificate. The programme is closed as circular. `docs/HANDOFF.md` is v6.
* `Round15/` — four parallel attacks. `lift/TwoKernelLift.lean`: machine-checked equivalence `TwoKernel.iff` (π+e irrational ⟺ small positive two-kernel certificates exist), which closes the certificate question as complete and empty. `limit/Limit.lean`: limit-point criteria, `irrational_exp_one`. `explicit/`, `audit/`: measured negatives.
* `experiments/05-e-function-identities/Round16-17-fischler-rivoal-morphism/` — ChatGPT's Fischler–Rivoal-morphism route checked against the source; it lands on the open E/G separation conjecture. 
* `experiments/05-e-function-identities/Round18-gaussian-lifting/` — ChatGPT's restricted Gaussian lifting: identities verified; the division step is the target for the single function and algebraic independence of e, π, erf(1) for the ring.
* `Round19/` — `HeightIndep_500.lean`: 1, e, π have no integer relation with coefficients up to 10^163 (Lean); at most one exceptional rational slope; Arb frontier b ≥ 10^100014. `docs/SYNTHESIS.md` at the top level collects all verified results, the consequences of the hypothesis, four tests for any proposed proof, and the ranked cracks.
* `experiments/08-dynamics-and-continued-fraction-of-pi/Round20-hurwitz-structure/` — ChatGPT's dynamics proposal: under the hypothesis the continued fraction of π is Hurwitzian (quasi-periodic with arithmetic-progression slots); verified on rational translates of e, which imitate π at every computable scale.
* `Round21/` — `Pade.lean`: explicit Padé approximations of e in Lean and the theorem that π would inherit them; ChatGPT's logarithmic Flint Hills target audited; synthesis corrected for the claimed μ(π) = 2 result.
* `Round22/` — `Dichotomy.lean`: π + e irrational or e^e transcendental (reduced to Nesterenko's theorem); `ZeroOne.lean`: zero–one law for the Padé denominators of e, equivalent to Q-linear independence of 1, e, π; a 1.3·10^8 continued-fraction search with controls (no hits for mixed constants). `docs/HANDOFF.md` is v12.
* `Round23/` — `Hermite.lean`: e is transcendental, and π + e or π·e is irrational, with no hypotheses; audit of ChatGPT's determinant round (congruence sharpened to period M; supply count checked; why μ(π) = 2 machinery is silent under H); `AlgIndep.lean`: a relation among 1, e, π makes e and e^e algebraically independent (given Nesterenko); `algfront.py`: no polynomial relation P(π, e) = 0 of degree ≤ 2 with coefficients ≤ 10^166665 (degree ≤ 8: 10^2219). `docs/HANDOFF.md` is v13.
* `Round24/` — literature review to Dec 2026 (nothing on the target; no theorem linking an E-value and a period; corrections and a priority note for R. Yu, arXiv:2606.17303); a Catalan-type determinant attempt in four designs, all failing at the E/G divide, with a working control for e + 1/e. `docs/HANDOFF.md` is v14.
* `Round25/` — crack A tested on 7.96·10⁸ factorial-rate continued fractions (no π-linear limit); `BakerDichotomy.lean` (the dichotomy from Baker's theorem alone, for every algebraic exponent; π + e and e + log α not both rational); the function-field analogue (Denis); why the classical auxiliary-function method is one logarithm short. `docs/HANDOFF.md` is v15.
* `Round26/` — certificate searches with controls: 4.1·10⁸ four-term recurrences (no holonomic certificate for 1, e, π; 644 exponential-world controls, one verified exactly); π against 148 + 32,568 E-function values (no relation); `OneDim.lean` (at most one of β·π + e^m is rational). `docs/HANDOFF.md` is v16.
