![Is π + e rational? An almost-knot drawn with a winding of (π + e)/2 turns](site/cover.png)

# Is π + e rational?

**Kuber Mehta · 13 December 2026**

A few hours ago I saw a tweet about [OpenAI’s maths repo](https://github.com/openai/math/pull/8). I could finally go back to the same chats I’d been trying to solve an open problem in, give the models the solution and ask how close we’d been.

What I really wanted to know was whether one of them had suggested the right direction and I’d asked it to work on something else.

[Annotated edition](STORY.md) · [The two walks explained](analysis/first-principles.md) · [How OpenAI’s proof works](analysis/release.md) · [Open the offline site](#the-interactive-story)

We didn’t prove the original statement. The archive preserves what we could verify, where each attempt stopped and how the maths moved between chats.

The story also follows a second question, whether a tower of four πs can be an integer. [PiTower](https://kuber.studio/pitower/) formalises the deduction in Lean 4 with Schanuel as a hypothesis. There’s a [short guide to the induction and related examples](analysis/pitower.md).

## What came out of the search

| What survived | Where to inspect it |
| --- | --- |
| A sharp threshold of ¼ for a recurrence related to e | [The Lean file](research/claude/lean/Pade/M5_GapQuarter.lean) and [why the constant appears](analysis/threads.md) |
| At least one of the sum and product is transcendental | [Hermite.lean](research/claude/lean/Transcendence/Hermite.lean) |
| No nontrivial integer relation Ae + Bπ + C = 0 with both A and B of absolute value at most 10¹⁶³ | [Three simultaneous witnesses](research/claude/lean/Bounds/HeightIndep_500.lean) |
| Arbitrarily small two-kernel certificates exist exactly when the sum is irrational | [The reverse arrow](research/claude/lean/PositiveKernel/TwoKernelLift.lean) |
| Any denominator for the sum needs at least 100,019 digits | [New integer calculation for this retrospective](analysis/frontier.md). The shared Lean witness needs 251 digits. |
| 1,205,792,048 candidates in two late searches with zero target hits | [Continued fractions](research/claude/notes/Round25.md) and [four-term recurrences](research/claude/notes/Round26.md). The searches had limited control coverage. |

Historical Lean claims refer to the [archived compile log](research/claude/lean/COMPILE_LOG.txt). This edition independently checks selected computations. It does not rebuild the historical development or OpenAI’s release. The [local bridge](research/claude/lean/Bridge/FromAlgebraicIndependence.lean) explicitly takes algebraic independence as a hypothesis.

## Who was flying?

I had Claude Fable 5.2, GPT Astra 6.2 and Gemini Neon. Some days I passed suggestions between all three. Other days Claude sent five agents off at once while I tried to keep track of what counted as progress. The [prompt breakdown](analysis/prompts.md) counts 71 requests. I spent 36 of them passing work around.

The first direct question and the last Claude research reply were almost six days apart. I can account for **about 20½ model-hours** by adding response windows, including 13 worker estimates. The main chats account for 16 h 55 min. Parallel runs count separately. [What the timestamps can actually tell us](analysis/time.md) explains the missing timers and why this isn’t a measure of private reasoning.

## Open the notebooks

| Folder | What’s there |
| --- | --- |
| [Claude](research/claude/) | [Chronology with commits](research/claude/TIMELINE.md), [theorem catalogue](research/claude/RESULTS.md), [all ten families of attempts](research/claude/ATTEMPTS.md), 27 Lean modules plus the library entry point, 95 Python experiments, four C programs and saved output |
| [ChatGPT](research/chatgpt/) | [Two overlapping research streams](research/chatgpt/docs/ATTEMPT-INDEX.md), the cumulative project through Round 22, separate research notes, 23 nested snapshots and reports through Round 33 |
| [Gemini](research/gemini/) | Its packaged snapshot through Round 10. All 13 Lean files also occur in both other trees. [What Neon actually contributed](analysis/two-notebooks.md) |
| [Analysis](analysis/) | Prompt statistics, mathematical audit, [corrections](analysis/two-notebooks.md), verification boundaries, [source record](analysis/provenance.md) and the [earlier variants](analysis/snapshot-variants.md) |
| [Checks](checks/) | Reproducible arithmetic, timing and data generation |

Round numbers are local to each notebook. Both ChatGPT threads even have a different Round 24 with the same attachment name. For Rounds 25–33 the reports survive but the original attachments do not.

## The interactive story

Open **[site/index.html](site/index.html)** in your browser from a downloaded copy. The [partial results](site/results.html) have their own page. The [longer reading of the prompts](analysis/threads.md) traces the decisions behind the experiments. Everything in the site folder works offline, including the searchable reader, figures, fonts and typeset maths. GitHub shows the HTML source when browsing the files directly.

To serve it locally, run `python -m http.server 8000 --directory site --bind 127.0.0.1` and visit [localhost](http://127.0.0.1:8000/). No build or package installation is needed to read it.

## Recheck the work

Run with Python 3.10+ in a full Git checkout. The first group needs only the standard library.

```sh
python checks/notebooks.py
python checks/time_windows.py
python checks/parallel.py
python checks/site.py
```

For the larger integer bound and the regenerated continued-fraction graph, install gmpy2 2.3.2 in a local virtual environment and run the following.

```sh
python checks/frontier.py
python checks/density.py
python checks/site.py
```

[Lean setup and scope](research/claude/lean/README.md) · [Checks and source versions](analysis/provenance.md) · [OpenAI’s pinned solution tree](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel)
