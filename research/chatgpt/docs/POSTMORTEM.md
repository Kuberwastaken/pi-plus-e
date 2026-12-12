# What the reported Schanuel proof changes

**Retrospective dated December 13, 2026.** This is a source-level comparison, not a verification of OpenAI's proof or an independent proof of Schanuel's conjecture.

## 1. The new result and the short corollary

OpenAI's December 12 release announces Schanuel's conjecture in result family 382, with supporting work on arithmetic tensor geometry, adelic comparison, and monodromy of periods. It is a much stronger assertion than irrationality of π+e. The linked Lean `Proof.lean` declares `OAI.NumberTheory.Transcendence.Schanuel.Conjecture.holds`.

Here is the classical deduction from the standard mathematical statement of Schanuel's conjecture. The complex numbers 1 and iπ are linearly independent over Q: the real and imaginary parts of a rational relation vanish separately. Their exponentials are e and −1. Schanuel gives

    trdeg_Q Q(1, iπ, e, −1) ≥ 2.

Adjoining the algebraic number i does not change transcendence degree, so `trdeg_Q Q(π,e) = 2`. Consequently π and e are algebraically independent. If π+e were algebraic, its nonzero minimal polynomial P over Q would give the nonzero two-variable polynomial relation P(X+Y) at (π,e), a contradiction. Thus π+e is transcendental and in particular irrational. The same argument rules out algebraicity of π−e and πe.

This is a complete mathematical implication **from Schanuel**, not an independent unconditional proof and not a newly compiled Lean corollary. The exact upstream statement and transitive axioms were not obtained in this pass; the announcement is attributed rather than certified here.

## 2. What the available upstream Lean source suggests worked

The December 12 release explicitly connects number theory with the tensor geometry developed in the November 24 complexity release. At the end of the readable Lean assembly file, the dependency structure is approximately:

1. Arithmetic transfer laws, robust tensor prices and wire geometry feed the tensor-price laws. Jet certificates and meromorphic transport/height estimates supply arithmetic-analytic inputs.
2. These enter a much larger apparatus of calibrations, state-space comparisons, path transport, interpolation, and return estimates.
3. A specialization measurement system is assembled from these components. `ArithmeticPlane.NoApproxData.holds` follows via `Specialization.no_premise` and additional moment-packing, flags and jet-certificate inputs.
4. `NoCounterexample.holds` combines that result with polynomial-gap sheets, orbit information and place-packet bounds.
5. The final `Conjecture.holds` uses the no-counterexample result together with the assembled exponential/logarithm independence input.

That is a reading of the visible theorem dependency chain, not a derivation of the underlying estimates. Names such as `Orbit.Kummer`, `TensorHeight`, `Places`, `Monodromy`, and `PeriodComparisonEstimates` indicate scope, but their names alone do not prove mathematical equivalence with any earlier lemma of ours. We could access the assembly file but not the full Statement file or all imported bodies, and did not run the upstream Lean build or Comparator.

## 3. Comparison with the independent search

| Our research direction | Relation to the announced approach | Assessment |
|---|---|---|
| R1–10: mixed Hermite–Padé, polynomial smallness, factorial digits, sequence rigidity | Diophantine approximations and height constraints are part of the broader landscape | Useful calibration, but the actual proposed constructions failed or only restated the target. No identified direct counterpart. |
| R11–15: positive moments and kernels | Upstream includes moment packing, jet certificates and interpolation | Conceptual overlap only. Our finite positivity systems did not supply a noncircular infinite family. |
| R16–18: E/G separation and Gaussian lifting | Upstream includes mixed period and exponential/logarithm comparison | Strong overlap in the obstruction being addressed. Our functional identities did not establish value-level comparison. |
| R19–22: finite height exclusion, dynamical/Padé consequences | Upstream uses arithmetic height and approximation estimates | Finite exclusion and conditional signatures are logically insufficient. No direct derivation of their global bound. |
| R23–25: p-adic specialization, Kummer fibers and norm compatibility | Upstream names arithmetic transfer, place-packet and Kummer components | Closest thematic match. Our residue/norm discrepancy was conditional on an unproved compatibility theorem; the external argument uses a far larger comparison system. R25 survives as report only. |
| R26–32: interpolation, monodromy, Laplace support, differential descent, iterated integration | Upstream names path transport, monodromy, holonomy, specialization and period comparison | Again thematic overlap, but no common theorem or quantitative inequality identified. These rounds are report only here. |
| R33: exponential-field predimension | Schanuel directly controls transcendence degree of exponential arguments and values | Closest conceptual target, not a proof mechanism. Abstract defect models do not preserve the arithmetic and analytic structure of actual complex numbers. Report only. |

## 4. Were we close?

The earlier synthesis had correctly identified that finite approximation bounds cannot settle the problem. It explicitly named the dimension-two Schanuel instance and the E/G separation issue. The local specialization programme subsequently narrowed this to a specific missing compatibility between arithmetic E-value evaluations and nested exponential analytic values. That is a useful diagnosis, and the external architecture appears to address a related global obstruction.

But a diagnosis is not a proof of the bridge. We did not have a global arithmetic tensor comparison construction, the associated height/packing estimates, or a mechanism for excluding every counterexample. The eventual theorem is much stronger than our target, and the source-level similarities cannot establish that we were quantitatively close or that any of our lemmas was used upstream. Our strongest presentation is an honest research archive of formal partial results and documented failures, not a near-miss proof claim.

## 5. Sources (accessed December 13, 2026)

- OpenAI, [release history](https://github.com/openai/math/blob/main/history.md), December 12 entry, families 382–384.
- OpenAI, [Schanuel assembly source](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/Schanuel/Proof.lean), main branch. The branch is mutable; no commit SHA was obtained in this pass.
- OpenAI, [repository verification and scope caveats](https://github.com/openai/math).
- Independent project's [round-22 synthesis](SYNTHESIS-round22.md), [handoff v12](HANDOFF-v12.md), [local specialization notes](../research/round23/RESEARCH.md), and [Kummer-fiber notes](../research/round24/RESEARCH.md).

OpenAI describes its manuscripts as research outputs at different verification stages. This postmortem does not certify that the formalization faithfully states Schanuel's conjecture, has no trust escapes, or has passed independent peer review. The short corollary above applies if the standard conjecture is established.
