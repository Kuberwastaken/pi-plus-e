# Hunt brief: prove `Irrational (Real.pi + Real.exp 1)` (open problem)

You are one of five agents attacking the same famous open problem, each on a different route. The user explicitly asked for maximally ambitious, "delusional" attempts. Wild hunches are welcome **because a Lean checker guards correctness**.

## The only thing that counts as success
A Lean 4 file containing exactly
`theorem PiPlusE_main : Irrational (Real.pi + Real.exp 1) := ...`
for which `/home/claude/hunch/check.sh <file>` prints `PASS`.

The checker rejects `sorry`, `axiom`, `native_decide`, macros and notation, shadowing tricks, and non-standard axioms. **Never claim success without a PASS line, and never edit `check.sh`, `leanc` or `target.lean`.**

## Tools
- **Lemma compiles.** `/home/claude/hunch/leanc file.lean` compiles any Lean file against Mathlib (rev 0df444a, Lean 4.33.1). Compiles are serialized across agents by a lock, so keep files small. Mathlib modules already built, and therefore cheap to import:
  - `Mathlib.Analysis.Real.Pi.Bounds`
  - `Mathlib.Analysis.Complex.ExponentialBounds`
  - `Mathlib.Analysis.Real.Pi.Irrational`
  - everything they import, including `Real.exp_bound`, `Irrational`, `Filter.Tendsto` and basic analysis

  Importing other Mathlib modules (e.g. interval integrals) triggers a long rebuild that blocks the other agents. Only do it if your route truly needs it, and say so in your report.
- **Existing proved lemmas, free to reuse.** `/home/claude/pi-plus-e/PiPlusE/Basic.lean` contains:
  - `irrational_pi_add_e_of_simultaneous`: if `q_n π → ℤ`, `q_n e → ℤ`, and every `b ≥ 2` fails to divide `q_n` infinitely often, then the target holds. This is probably the best Lean landing pad.
  - `irrational_of_dominance`
  - `factorial_mul_exp_one_near_int`: `m!·e` lies within `(m+2)/(m+1)²` of an integer.
  - `irrational_pi_add_e_of_factorial`
  - the Farey denominator ladder `den_ge_d*`
- **Prior research notes worth reading first:** `/tmp/codex2/pi_e_round2/RESEARCH.md` (log-scale approximation spectrum) and `/home/claude/pi-plus-e/README.md` (barrier analysis).
- **Python** with `mpmath` installed; exact arithmetic via `fractions`.
- **Web search and fetch** are available for literature. Shell network access is mostly blocked, except GitHub and package registries.

## Known landscape (do not re-derive)
- **Rationality forces e-type approximations on π.** If π + e = p/q, π's continued fraction is a rational Möbius image of e's (Hurwitzian, partial quotients O(n)). So π would inherit e's approximations at log scale: q²|π − P/Q| ≍ loglogQ / logQ along e-type denominators.
- **The open-problem framing.** Linear independence of 1, π, e is a weak form of Schanuel at (1, iπ). Waldschmidt lists algebraic independence of e and π as open.
- **What the 2026 μ(π) = 2 result does and doesn't give.** It is an ineffective lower bound (OpenAI, Sept 2026, interpolation determinants with centres (1, 2πij)), so it is the wrong direction by itself.
- **Why naive mixing fails.** e-approximations are factorial-type (E-function); π-approximations come from G-functions with lcm denominators. Naive mixed integrals fail to synchronise (Yu, arXiv:2606.17303). Fischler–Rivoal conjecture E ∩ G = Q̄, which would imply the result.
- **Uniform-fitting obstruction (Codex note, unverified).** For mixed kernels P(x)eˣ + 4A/(1+x²), the uniform norm cannot decay faster than ≈ 0.682ⁿ.

## How to work
- **Be bold.** Pursue your route hard. Run numerical experiments to test each hunch before formalising, then formalise the pieces that survive.
- **Pivot when dead.** If your route dies, find the precise obstruction, then pivot to a variant of it.
- **Watch for vacuous lemmas.** For every lemma that compiles, state whether its hypothesis is (a) known true, (b) open but plausible, or (c) merely a restatement of the target. Category (c) lemmas are worthless and must be labelled as such.
- **Budget.** Stop after roughly 2 hours of work, or earlier if the route is conclusively dead.
- **Workspace.** Work only in your own directory under `/home/claude/hunch/`.

## Final report (short)
1. Did anything PASS the checker? Paste the PASS line if so.
2. Best compiled lemmas: file path, statement, and hypothesis category (a), (b) or (c).
3. The precise obstruction where your route stopped, and any numerical evidence.
4. One sentence on the most promising continuation, if any.
