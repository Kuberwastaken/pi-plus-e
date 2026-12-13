[![Is π + e rational? A failed proof search with three AI models. Kuber Mehta, 13 December 2026.](site/cover.png)](https://kuber.studio/blog/AI/pi-plus-e)

# Can you write π + e as a fraction?

**[Read the story on MindDump ↗](https://kuber.studio/blog/AI/pi-plus-e)** · [Partial results](research/claude/RESULTS.md) · [Failed attempts](research/claude/ATTEMPTS.md) · [How OpenAI approached it](analysis/release.md)

For about 26 minutes I thought we were onto something. We’d finally found an approximation that got better as we put more work into it, and it had both π and e in it.

Then Claude took e out. [The score went up at every single order we’d tested.](research/claude/notes/Round06.md)

I spent the better part of a week trying to prove that π + e is irrational with Claude Fable 5.2, GPT Astra 6.2 and Gemini Neon. **We didn’t prove it.** When [OpenAI released its work on Schanuel’s conjecture](https://github.com/openai/math/pull/8), I went back through the notebooks to see what we’d missed.

## The closest we got on paper

[Round 24](research/claude/notes/Round24.md) has a lovely little observation. Suppose the sum is a fraction $r$. Take the branch of the logarithm where $\log(-1)=i\pi$. Then

$$e=r+i\log(-1).$$

We’d need to build e out of a fraction, $i$ and one logarithm. [A result in OpenAI’s Lean tree](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/Numerical/OverLog.lean) rules it out even if you get **every** logarithm of every nonzero algebraic number to play with.

Writing down that equation took us a line. [Ruling it out is where almost all the maths lives.](analysis/release.md#why-the-paths-matter)

## What survived the search

| Result | Where to check it |
| --- | --- |
| If π + e were a fraction, its denominator would need at least **100,019 digits**. Any finite bound still leaves infinitely many possibilities. | [251 digits in Lean](research/claude/lean/PiPlusE/Basic.lean) · [The larger integer calculation](analysis/frontier.md) |
| A recurrence related to e has a sharp threshold of **¼**. | [Proof of sharpness](research/claude/lean/Pade/M5_GapQuarter.lean) |
| At least one of the sum and product of π and e is transcendental. | [Hermite.lean](research/claude/lean/Transcendence/Hermite.lean) |
| No integer relation $Ae+B\pi+C=0$ with $A,B$ not both zero and $\max(\lvert A\rvert,\lvert B\rvert)\leq 10^{163}$. | [Three simultaneous witnesses](research/claude/lean/Bounds/HeightIndep_500.lean) |
| Finding arbitrarily small two-kernel certificates turned out to be equivalent to proving irrationality. | [The reverse implication](research/claude/lean/PositiveKernel/TwoKernelLift.lean) |
| Two late searches tested **1,205,792,048 candidates** without a hit. The searches only covered particular families. | [Continued fractions](research/claude/notes/Round25.md) · [Four-term recurrences](research/claude/notes/Round26.md) |

The [compile log](research/claude/lean/COMPILE_LOG.txt) records the original Lean runs. I rechecked selected calculations for this retrospective. I haven’t independently rebuilt OpenAI’s development. The [short Lean deduction](research/claude/lean/Bridge/FromAlgebraicIndependence.lean) takes algebraic independence as a hypothesis.

## Who was reviewing whom?

Of the [71 prompts I counted](analysis/prompts.md), 36 were basically me passing notes. I’d ask for an independent review and include the last reviewer’s opinion in the prompt. [Following one idea through all three notebooks](analysis/threads.md) taught me more about that habit than counting how many models agreed.

| Notebook | Start here |
| --- | --- |
| [Claude](research/claude/) | [Round-by-round timeline](research/claude/TIMELINE.md), [Lean proofs](research/claude/lean/) and [experiments with saved output](research/claude/experiments/) |
| [ChatGPT](research/chatgpt/) | [Index of attempts through Round 33](research/chatgpt/docs/ATTEMPT-INDEX.md). The last nine rounds have report summaries only. |
| [Gemini](research/gemini/) | [What the benchmark prompt changed](analysis/two-notebooks.md) and [the shared research log](research/gemini/research_log/) |

The notebooks overlap. Round numbers belong to each notebook, and the same proof can show up in all three. The [source record](analysis/provenance.md) tracks the overlap. The [timing audit](analysis/time.md) accounts for 20 h 28 min of the wider estimate in the post, counting parallel workers separately.

## Reproduce the checks

With Python 3.10+ in a full Git checkout, run these from the repo root.

```sh
python checks/notebooks.py
python checks/time_windows.py
python checks/parallel.py
```

For the larger denominator bound and continued-fraction plot, install `gmpy2==2.3.2` in a virtual environment and run `python checks/frontier.py` and `python checks/density.py`. The [Lean setup](research/claude/lean/README.md) is separate.

**Offline reading.** Open [site/index.html](site/index.html) from a downloaded copy for the searchable notebooks and [results page](site/results.html). Run `python checks/site.py` to rebuild the search index.

**One more rabbit hole.** [PiTower](https://kuber.studio/pitower/) is where I took the same question about integers to a tower of four πs. Here’s [how the induction works](analysis/pitower.md) assuming Schanuel.
