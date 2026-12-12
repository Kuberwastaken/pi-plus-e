# π + e: the record of a failed proof attempt

Between 30 Nov and 13 Dec 2026 this project tried to prove, in Lean 4, that π + e is irrational. **It did not
succeed.** On 12 Dec 2026 OpenAI published a preprint and Lean sources claiming Schanuel's conjecture, which
gives the algebraic independence of e and π and therefore the irrationality of π + e. That release has not been
independently verified as far as I could find, and it was not re-verified here.

What this repository holds is everything the attempt produced along the way: machine-checked partial results,
large searches with controls, and a catalogue of about sixty attacks with the reason each one stopped.

| Start here | |
|---|---|
| [`RESULTS.md`](RESULTS.md) | every proven or certified statement, with the exact Lean theorem and its hypotheses |
| [`ATTEMPTS.md`](ATTEMPTS.md) | every attack, grouped by kind, with its verdict and where the files are |
| [`POSTMORTEM.md`](POSTMORTEM.md) | what OpenAI's proof does, and an honest account of how far this project was from it |
| [`TIMELINE.md`](TIMELINE.md) | the 27 rounds in order |

## Headline partial results

All Lean results: Lean 4.33.1, Mathlib `0df444a`, no `sorry`, no `native_decide`, standard axioms only.

1. **If π + e = a/b then b > 10^250** (Lean, `lean/PiPlusE/Basic.lean`); b ≥ 10^100014 with certified ball arithmetic.
2. **No integer relation A·e + B·π + C = 0 with |A|, |B| ≤ 10^163** (Lean, `lean/Bounds/HeightIndep_500.lean`);
   10^99996 with ball arithmetic; no polynomial relation P(π, e) = 0 up to degree 8 within stated heights.
3. **e is transcendental, and π + e or π·e is irrational**, with no hypotheses (Lean, `lean/Transcendence/Hermite.lean`).
4. **At most one of the numbers β·π + e^m (β ∈ Q nonzero, m ≥ 1) is rational** (Lean, `lean/Transcendence/OneDim.lean`).
5. **Two machine-checked equivalences**: π + e is irrational ⟺ arbitrarily small positive "two-kernel"
   certificates exist (`TwoKernel.iff`); 1, e, π are Q-independent ⟺ a zero–one law for the Padé denominators of e
   (`Pade.linIndep_iff_far`). Both closed research directions by showing they were restatements.
6. **Conditional dichotomies** (classical theorems entered as hypotheses): given Nesterenko, a relation among
   1, e, π makes e and e^e algebraically independent; given Baker, it makes e^{βe} transcendental for every
   algebraic β ≠ 0 (`lean/Transcendence/`).
7. **Searches with controls, all null on the target**: 1.3·10⁸ + 7.96·10⁸ continued fractions, 4.1·10⁸ four-term
   recurrences, and π tested against 32,000+ values of E-functions. The controls found every known identity in range.
8. **The bridge**: `Irrational (π + e)` from OpenAI's statement `AlgebraicIndependent ℚ ![e, π]`, taken as a
   hypothesis (`lean/Bridge/FromAlgebraicIndependence.lean`).

Scope, stated plainly: items 1, 2 and 7 are finite or empirical and prove nothing about irrationality. Item 3
formalises 19th-century theorems. Items 4–6 are elementary once stated. Nothing here was reviewed by a number
theorist.

## Layout

```
lean/          27 self-contained Lean files, about 270 declarations, grouped by theme; index in lean/README.md
experiments/   95 Python scripts, 4 C programs and their saved outputs, in 8 categories; index in experiments/README.md
notes/         the lab notebook: one file per round, written at the time
docs/          SYNTHESIS.md and HANDOFF.md (the state of play before the OpenAI release), errata, briefs, old→new path table
tools/         check.sh, the acceptance test no file ever passed
```

The repository was organised by round until 13 Dec 2026 and regrouped by kind of work afterwards. Files were
moved with `git mv` and are byte-identical to the originals; `docs/PATHS.md` maps old paths to new ones.

## Checking the Lean

```bash
cd lean && lake update && lake exe cache get
lake build                                 # the denominator ladder
lake env lean Transcendence/Hermite.lean   # any other file
```

`lean/COMPILE_LOG.txt` records a full re-compile of all 27 files in this layout, with axiom reports.

## Credits

Kuber Mehta, working with Claude (Anthropic). Several proposals assessed here came from ChatGPT (OpenAI) and
are marked as such in `ATTEMPTS.md`. Sub-agents (also Claude) ran the five-route hunt, the Round 15 attacks and
the Round 24 literature review and determinant construction.
