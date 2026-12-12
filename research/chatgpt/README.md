# π + e: an unsuccessful proof search, with partial results

**Kuber Mehta · AI-assisted mathematical research with Claude and ChatGPT · November–December 2026**

> Research archive, not a proof of the target. The independent project sought a Lean 4 proof of `Irrational (Real.pi + Real.exp 1)` and did not obtain one. On December 12, 2026, OpenAI announced a proof of Schanuel's conjecture, which would imply the stronger conclusion that π and e are algebraically independent. The external proof has not been independently built or audited in this archival pass.

This repository collects the recoverable work from 33 numbered research passes: formal partial results, exact arithmetic experiments, candidate mechanisms, failed constructions, and the reasons they failed. It retains the original research rather than retroactively treating a failed proof search as a solution.

## Start here

| Document | Purpose |
|---|---|
| [Results and evidence](docs/RESULTS.md) | Strongest partial results, with their verification status |
| [Attempt index](docs/ATTEMPT-INDEX.md) | All 33 round numbers, with links and the unresolved step |
| [Postmortem and OpenAI comparison](docs/POSTMORTEM.md) | What the reported Schanuel proof achieves and where the two projects intersect |
| [Synthesis after round 22](docs/SYNTHESIS-round22.md) | Original consolidated theorem table and diagnostic tests |
| [Claude handoff v12](docs/HANDOFF-v12.md) | Original open subclaims, prior attacks and corrections |
| [Reproduction and provenance](docs/REPRODUCIBILITY.md) | Toolchain, evidence rules, replay commands, and missing artifacts |

## Highlights

The archived Lean project reports formal checks for a denominator lower bound exceeding 10^250 for any rational representation of π+e, nonexistence of bounded integer linear relations among 1, e and π with the e/π coefficients at most 10^163, and the unconditional disjunction that at least one of π+e and πe is irrational. It also includes several formally stated reductions via factorial digits, Padé approximants and positive integral kernels. The reported Arb computations push finite exclusion much further; they do not imply irrationality.

The positive-kernel programme is a useful negative result: after finding increasingly small certificates, the team isolated and formalized an equivalence showing that obtaining an infinite family would itself require the original irrationality statement. Later work explored arithmetic specialization, monodromy, E/G values and the local/global gap. These later mathematical notes vary in verification status and should not be treated as formal theorems without audit.

## Repository layout

```text
pi-plus-e-research/
├── README.md
├── docs/                   # Editorial indexes, original handoff, postmortem
├── lean/pi-plus-e/          # Original cumulative Lean project through round 22
│   ├── PiPlusE/            # Certified finite bounds and reductions
│   ├── Hunt/               # Five attack routes and historical checker
│   ├── Round2/ … Round22/  # Historical rounds, code, logs and corrections
│   └── scripts/            # Exact witness generation and Farey calculations
├── research/               # Early standalone and later independent research
│   ├── early/              # Three original standalone bundles
│   ├── round13/ … round24/ # Recoverable original notes and experiments
│   └── round25/ … round33/ # Conversation summaries only; originals missing
└── archive/                # Original snapshots, standalone notes, inventory
```

Not every round has a separate directory under `research/`: many are in the cumulative Lean project. The attempt index resolves the locations. Historical round numbers overlap across the two research streams. The original snapshot archives retain the superseded versions as well.

## Evidence policy

- **Historical Lean:** source and reported standard-axiom checks preserved; no new kernel build in this packaging environment.
- **Historical exact/interval computation:** source and outputs where recoverable; finite tests are not infinite proofs.
- **Mathematical notes:** proofs and proposed lemmas, including conditional and failed results; not necessarily independently checked or novel.
- **Report only:** rounds 25–33 are represented by historical conversation summaries, not original proof artifacts. The original files could not be retrieved; they must be restored before any result is relied upon.

The historical files retain their original wording, including assertions that the target was open at the time and occasional subsequently corrected claims. The new editorial pages distinguish the December 12 announcement from the earlier research. See the provenance notes before citing or publishing. No upstream OpenAI proof is vendored, and no priority or contribution to that proof is claimed.
