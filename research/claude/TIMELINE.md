# Timeline

27 rounds, 30 Nov – 13 Dec 2026. Each round is one commit; `git show <hash>` gives the original round-based
layout. Notes for round N are in `notes/RoundNN.md`. Proposals marked (ChatGPT) were pasted in by the user and
assessed here.

| Round | Commit | What happened | Outcome |
|---|---|---|---|
| 0 | `426d7ca`, `c4ffada` | Denominator ladder in Lean to 500 digits; dominance and factorial reductions; independent review | b > 10^250; barrier analysis |
| 1 | `689d5d5` | "The hunt": five parallel routes behind a tamper-resistant checker | all five dead; Liouville's theorem in Lean |
| 2 | `d24cef9` | Sharp gap-1/4 rigidity theorem; reflection utility; adversarial review | Lean lemmas; no route |
| 3 | `4c3b4a1` | Closed form for x*; digit dictionary; Catalan-style mixed determinant | negative |
| 4 | `c7b86d0` | Type-I forms including e·π; decoy function against iterated exponentials | negative |
| 5 | `38770d0` | Interior and unequal-degree grids; quadratic slack; coupled E-world form | a positive exponent, retracted next round |
| 6 | `6bf81d2` | π-only control | Round 5 headline retracted; trivial baseline measured |
| 7 | `7afd5bd` | Leading-coefficient criterion (Lean); literature sweep; pattern hunt | criterion kept; no pattern |
| 8 | `e05d15d` | Independent review; errata to Rounds 6–7; shift and sharp factorial criteria; first hand-off brief | errata; Lean criteria |
| 9 | `fc4ff7d` | Factorial-digit criterion (Lean); 3-adic branch; three outside directions | all negative |
| 10 | `07c7805` | Six outside directions computed to a number: zero-estimate count, Artin–Hasse, anisotropic family, wider identity search | all fail their first quantitative test |
| 11 | `8f02cd4` | Positive-measure framework (ChatGPT) verified and linearised | certified forms to 10^−14.5; no family |
| 12 | `5939169` | Positive-kernel criterion in Lean; kernel-checked instance | Lean reduction |
| 13 | `eee381e` | Free family with conditions solved in closed form (Lean); Frobenius structure (ChatGPT) verified | pure approximation statement left |
| 14 | `e144ecf`, `11b7dd3` | Classification of the positive-kernel programme | circular: equivalent to simultaneous approximation of (e, π) |
| 15 | `994dcb3` | Four parallel attacks: two-kernel lift, limit-point criteria, explicit families, audit of outside material | `TwoKernel.iff`: certificates are complete and carry no information |
| 16–17 | `994dcb3` | Fischler–Rivoal morphism route (ChatGPT) | lands on an open conjecture stronger than the target |
| 18 | `b5e082c` | Restricted Gaussian lifting (ChatGPT) | division step is the target; the twin test |
| 19 | `f02ca93` | Height-bounded independence of 1, e, π in Lean; Arb frontier; `SYNTHESIS.md` | 10^163 (Lean), 10^100014 (Arb) |
| 20 | `54e5edb` | Homogeneous-dynamics proposal (ChatGPT); Hurwitz structure | H ⇒ continued fraction of π Hurwitzian; no handle on π |
| 21 | `c85e222` | Padé inheritance in Lean; logarithmic Flint Hills target (ChatGPT) audited | Lean theorem; target needs an unavailable measure |
| 22 | `776f1b4` | Dichotomy from Nesterenko; zero–one law in Lean; 1.3·10⁸ continued fractions | Lean theorems; null search; invariance test |
| 23 | `2fae6c2` | Hermite's theorem and the π + e / π·e disjunction in Lean; audit of the interpolation-determinant round (ChatGPT); polynomial-relation frontier | unconditional Lean theorems |
| 24 | `550de84` | Literature review to Dec 2026; Catalan-type determinants in four designs; independent recheck | fails at the factorial/geometric divide; corrections to earlier claims |
| 25 | `8dcf244` | 7.96·10⁸ factorial-rate continued fractions; dichotomy from Baker (Lean); function-field analogue; Gelfond–Lang count | null search; one logarithm short |
| 26 | `55602bd` | 4.1·10⁸ four-term recurrences; E-value relation lattices; one-dimensionality theorem (Lean) | null searches; Lean theorem |
| — | this commit | OpenAI's release read; bridge lemma; repository regrouped by kind of work | `POSTMORTEM.md` |
