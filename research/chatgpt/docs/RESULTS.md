# Partial results and evidence

This catalogue identifies the strongest recoverable outcomes. A result can be useful without being a new research theorem. Novelty has not been established by a comprehensive literature audit.

## A. Unconditional formal partial results (historical checks reported)

The original project's README and synthesis record Lean 4.33.1 with mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and standard axioms `propext`, `Classical.choice`, `Quot.sound` for its completed results. This packaging run did not reproduce the kernel checks.

| Result | Source |
|---|---|
| Finite rational-denominator exclusion: a positive denominator for a rational representation of π+e must exceed 10^250 | [`PiPlusE/Basic.lean`](../lean/pi-plus-e/PiPlusE/Basic.lean) and witness scripts |
| If A,B,C are integers with |A|,|B| ≤ 10^163, then A e + B π + C = 0 forces A=B=C=0 | [`Round19/HeightIndep_500.lean`](../lean/pi-plus-e/Round19/HeightIndep_500.lean), `no_relation_height` |
| At most one rational slope s makes e+sπ rational; a height exclusion for that slope and the rational value | Same file, `exceptional_slope_unique`, `exceptional_slope_height` |
| e is not a root of any nonzero integral polynomial of degree at most two (historical Liouville proof) | [`Hunt/R5_Liouville.lean`](../lean/pi-plus-e/Hunt/R5_Liouville.lean), `exp_one_not_quadratic` |
| At least one of π+e and πe is irrational, with related disjunctions involving π/e, π+1/e, and π²+e² | Same file, `irrational_pi_add_e_or_pi_mul_e` and neighboring theorems |
| At least one of π+e and π−e is irrational | [`PiPlusE/Basic.lean`](../lean/pi-plus-e/PiPlusE/Basic.lean) |
| Exact integral formula and rigidity for e's Padé approximants | [`Hunt/R3_Rigidity.lean`](../lean/pi-plus-e/Hunt/R3_Rigidity.lean) and [`Round21/Pade.lean`](../lean/pi-plus-e/Round21/Pade.lean) |

The disjunction involving sum and product has a short classical explanation: if both were rational, e would be a root of a monic quadratic with rational coefficients. This contradicts the transcendence of e, or the weaker formalized nonquadratic theorem. It does not say which of the two expressions is irrational.

## B. Formal reductions and exact identities

These are valid targets for checking in the archived code, not solutions of the main theorem.

- [Factorial digits](../lean/pi-plus-e/Round9/Digits.lean): exact equivalence with a non-eventually-prescribed factorial digit sequence of π.
- [Small polynomial leading coefficients](../lean/pi-plus-e/Round7/LeadCoeff.lean): a rationality hypothesis imposes a divisibility condition on suitably small polynomials.
- [Positive kernel](../lean/pi-plus-e/Round12/PositiveKernel.lean): integral moments reduce to integer/rational recurrences. A finite degree-14 instance is reported formalized: `0 < 1512(π+e) − 8860 ≤ 133/715`.
- [Free family](../lean/pi-plus-e/Round13/PositiveKernel.lean): for `L=(5X−1)U+(X²−1)U′`, `G=(1+X²)²(X−1)L`, `P=q+G+G′`, the mixed integral is `q(π+e) − (q+9U(0)+5U′(0))`.
- [Cone criterion](../lean/pi-plus-e/Round14/Cone.lean): the infinite positive single-kernel hypothesis implies irrationality across an integer cone; stronger than the specific target.
- [Two-kernel equivalence](../lean/pi-plus-e/Round15/lift/TwoKernelLift.lean): arbitrary small positive certificates are equivalent to the target. This closes off the claim that finite search by itself supplies progress to an infinite proof.
- [Zero–one law](../lean/pi-plus-e/Round22/ZeroOne.lean): Padé-denominator criterion equivalent to rational linear independence of 1,e,π.
- [Dichotomies](../lean/pi-plus-e/Round22/Dichotomy.lean): implications using Nesterenko/Gelfond results **as hypotheses** in the formal statements. Do not advertise these as unconditional kernel proofs of those external theorems.

## C. Finite computational results (reported, not rerun here)

- Arb frontier: denominator at least 10^100014 if π+e is rational (`Round19/frontier.py`).
- Arb bounded coefficient exclusion through 10^99996 (`Round22/frontier2.py`). These are finite bounds, not a proof of irrationality.
- Mixed recurrence/continued-fraction searches: negative results with positive controls, preserved in the Hunt and Round22 logs.
- Positive integral certificate searches: explicit finite solutions and independent arithmetic controls in Rounds 11–15. No infinite construction was obtained.

## D. Mathematical notes, obstruction studies and failures

See the [chronological index](ATTEMPT-INDEX.md). In particular, the original Round23 and Round24 notes discuss conditional specialization discrepancies and local Kummer degree calculations. The later Round25–33 results are recorded only in recovered conversation summaries, without original proofs or logs. None is claimed to be verified by this archive.

## E. Corrections worth preserving

- A favorable mixed approximation exponent can be reproduced by a π-only control (Round6).
- The positive-kernel criterion requires more than finite existence; its complete two-kernel version is equivalent to the target (Rounds14–15).
- Vanishing of a mixed function at one evaluation point does not imply a pure-class division theorem (Rounds16–18).
- An irrationality exponent of 2 for π is compatible with the hypothesis π=r−e, so it cannot distinguish the constants (Rounds20–22).
- Local specialization maps do not automatically commute with nested transcendental functions (Rounds23–24).

All of these are recorded as part of the research history, rather than as blanket impossibility results for future methods.
