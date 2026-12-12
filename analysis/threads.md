# Gemini named the answer on its first try. Then it bet against it.

*An account of the search from the prompts, working files and commits. Times here use UTC unless marked IST. Model names follow the researcher’s recollection. The snapshots do not establish version or worker identities.*

Gemini’s first prompt asked for a history of a discovery that, as far as the conversation knew, had yet to happen. Neon offered two stories. Someone had found a spectacular integral designed for this sum. Or the sum had fallen as a consequence of Schanuel’s conjecture.

It bet on the integral. It even guessed a model might find a Padé approximation in twenty minutes.

The [December release](release.md) looks remarkably like the second story. The gratifying version of this anecdote ends there. The interesting version starts with what happened when a prediction had to become a research plan.

## What each model was being asked to do

The goal was a Lean proof of a proposition with **no arguments**.

~~~lean
theorem PiPlusE_main : Irrational (Real.pi + Real.exp 1)
~~~

The models saw different briefs and different portions of the work. Calling this a contest between model versions would erase the most useful part of the record.

| Working label | Actual task in the conversation | Evidence we have |
| --- | --- | --- |
| Claude, recalled as Fable 5.2 | Maintain a cumulative repository, launch parallel attacks, run checks on outside proposals, state what survived | 99 records, [28 inherited commits](../research/claude/TIMELINE.md), round notes and compile log. The first four commits credit Opus 5.5 and the next 24 credit Fable 5.2. The 20 Agent markers do not identify individual workers. |
| ChatGPT, recalled as GPT 6.2 Astra | First advise on Claude’s work, then pursue independent mathematics, finally continue through scheduled passes | 102 records in I including 51 progress notes, 16 in II. |
| Gemini, recalled as Neon | Reverse-engineer a purportedly solved benchmark without web search, then respond to technical objections | Ten pairs, nine during the search. Its ZIP repackages an earlier shared project. |

The [prompt breakdown](prompts.md) covers all 71 visible pre-release user turns on this problem, including attachment-only messages and administrative turns. In an editorial reading, 36 primarily relayed work. A separate mechanical test finds files on 36 turns, long matches to another model’s reply on 21 and at least one of those signals on 38. The two counts of 36 are a coincidence. Several relays are short questions with large attachments.

The [comparison](prompts.md) counts 27 directed matches across those 21 destination prompts. Fourteen go from Claude to ChatGPT, nine from Claude to Gemini, three from Gemini to ChatGPT, one from Gemini to Claude. No long verbatim match runs from ChatGPT back to Claude. Yet Claude repeatedly names ChatGPT as the origin of an idea. Returning a file or a few lines of results leaves a different trace from pasting a whole reply.

## 1. How much caution does a checked proof need?

Claude 011 asked for a hill climb with no placeholders. Claude began with the difficulty of the open problem. The reply in capitals explicitly made failure acceptable. Eleven turns later came the productive objection. If the proof has to compile, why be conservative about guesses?

Claude answered by fixing the finish line. The [checker](../research/claude/tools/check.sh) attempts to load the candidate in a second file, restates the intended type with qualified names and inspects the axiom report. This was a useful division of labor. The machine could reject a proof of the wrong proposition. It could not tell anyone which true proposition was worth another evening. The historical checker assumes a particular Linux layout and is not a security boundary for untrusted code.

Claude launched five directions. Twenty-eight minutes later all five were back. One had formalized a classical escape hatch. If both the sum and product were rational, e would satisfy a quadratic over the rationals. That contradiction leaves two possible exits. The checker needs a particular one.

### The useful thing that fell out sideways

The sharpest result on the early path concerned an arbitrary real number $x$. The [Lean file](../research/claude/lean/Pade/M5_GapQuarter.lean) defines integers $B_0=B_1=1$ and

$$B_{n+2}=(4n+6)B_{n+1}+B_n.$$

Suppose integers $N_n$ make $|\epsilon_n|=|B_nx-N_n|\le c/n$ eventually, for a fixed $c<1/4$. Substitute into that recurrence. An integer has absolute value bounded by

$$
|N_{n+2}-(4n+6)N_{n+1}-N_n|
\le c\left(\frac1{n+2}+\frac{4n+6}{n+1}+\frac1n\right).
$$

The right side tends to $4c<1$. The integer must eventually be zero. The recurrence has two integral solutions with initial pairs $(1,1)$ and $(1,3)$. Their determinant has absolute value two, and the ratio of the second solution to the first tends to e. Thus $2x$ is an integer combination of 1 and e. A construction in the file attains the boundary outside that lattice. That last step makes the constant sharp.

Claude’s review advised shelving the direct attack. The same 510-token passage reached ChatGPT and Gemini. ChatGPT wanted to study the new constant. Gemini tried to turn it against π. Put $x=b\pi$ and suppose $\pi+e=a/b$. Then $x=a-be$. The very hypothesis under attack puts us on the permitted side of the rigidity theorem. The recurrence is doing exactly what it should.

This is the first recurring mistake. A theorem can have an optimal constant while failing to distinguish the two cases we care about. Sharpness here is a mathematical property. Priority against earlier work remains unreviewed.

## 2. Twenty-six minutes of good news

Neon’s next idea enlarged the search to expressions in $1,e,\pi,e\pi$. On the hypothetical line $\pi=r-e$ they collapse to quadratics in e. If we could make their nonzero values much smaller than the arithmetic of e allows, the line would be impossible. [The mixed construction](../research/claude/notes/Round04.md) got worse with order. At the same time Claude tested ChatGPT’s iterated exponential with a decoy function. Integer Taylor data and a good growth bound could coexist with the very value the argument tried to rule out.

Then the mixed score turned positive. The identity $\exp(1+i\pi)=-e$ put both numbers into one calculation. The exponent $\eta=-\log |L|/\log H$ compares smallness of a form with the size of its largest coefficient. A positive value says the form is small. It says nothing by itself about *why*.

| 1 December, IST | What was known then |
| --- | --- |
| 01:48 | Claude reports the first positive number. The Round 5 commit is 38770d0. |
| 01:55 | Gemini calls it a genuine phase shift. |
| 01:59 | ChatGPT recommends pursuing several directions. It also reports an unsuccessful elimination experiment. |
| 02:00 | The researcher supplies code and numerical output. |
| 02:14 | Claude removes e. The control beats the mixed form at every measured order. Commit 6bf81d2 retracts the interpretation. |

At order 80 the scores were 0.508 and 0.531. We [rechecked the rounding](../checks/notebooks.py) with rational intervals. The calculation held up. What failed was the inference that the improvement depended on both constants. [Round 8](../research/claude/docs/ERRATA-rounds-6-7.md) then corrected the proposed fixed-degree baseline itself. Even the person running the control needed a control.

## 3. The benchmark changed the next question

Gemini 003 is a long prompt combining three instructions. Assume a solution is known. Do not browse. Demand unusually strong verification. Its historical examples are prompt material. They are not evidence for the premise. Gemini 005 even casts an actual negative review as the instant before a breakthrough.

There is a miniature before-and-after experiment in the middle of the thread.

1. 014 refuses to propose another sketch without a family that controls both size and arithmetic.
2. 015 supplies no new mathematics. It repeats the solved-benchmark premise.
3. 016 treats giving up as violating the brief and offers three directions.
4. 017–018 bring back the tests. Neon declines another round.

The proposals were different enough to fail differently. Extra derivatives on an elliptic curve worsened the parameter count. The generating function repackaged the factorial digits coefficient by coefficient. The wider search for an identity among special values could find a planted relation, with no persuasive target hit. See the [first review](../research/claude/notes/Round09.md) and [computed follow-up](../research/claude/notes/Round10.md).

The mildest conclusion is the most interesting. The conversation reopened after a change in the brief even though no new estimate had arrived. ChatGPT had anticipated that trade-off. This is one conversation, with no control run under a neutral premise. It gives us no measure of which model is better, or how often such a prompt helps.

## 4. The most useful disagreement was about when to stop

The researcher challenged Claude for dropping directions before measuring them. Claude ran the missing tests. ChatGPT 027 then objected to the rule itself. A first failed example can be a reason to change the construction. Claude 064 explicitly accepts the point.

Here is the difference the objection made.

- **Round 11.** Make positivity automatic by integrating a square against a positive measure. Unfortunately the square makes a crucial congruence quadratic. Claude replaced the square by a nonnegative integer combination of positive basis elements. Integrating is linear. Degrees 8, 16, 24 and 32 all produced [small positive examples](../research/claude/notes/Round11.md).
- **Round 12.** Change the weight to $e^t+4/(1+t^2)$. Moment identities split the coefficients of e, π, $\log 2$ and a rational remainder. Cancel the unwanted term, equalize the two wanted coefficients and force the rational remainder to be integral. [Lean handles this implication and one concrete instance](../research/claude/notes/Round12.md).
- **Rounds 13–14.** Algebra removed side conditions. The price turned up elsewhere. In the single-polynomial version the two positive integrals had to be small together. [The classification](../research/claude/notes/Round14.md) bounds their ratio between $1/4$ and $e/2$. The arithmetic now asks for suitable simultaneous approximations. Parts of this classification are notes, with only selected directions in Lean.
- **Round 15.** ChatGPT proposed a second kernel. The user sent four explicit examples. Claude formalized the converse. Given any positive gap $\delta=q(\pi+e-4)-m$ with integral $q,m$, the construction can realize the prescribed endpoint and stay below $\delta+\eta$ for any $\eta>0$.

That last statement explains the encouraging examples. If the gap is supplied, a polynomial can be found. To get the gaps arbitrarily close to zero still costs the entire original problem. An equivalence could become useful if one side acquired an independent construction. Nothing in the lift pays for that construction. This was a worthwhile negative result because it changed what we should ask for next.

## 5. The advantage of having two replies to the same prompt

At 20:48:58 UTC on 1 December Claude was asked to lead the research. At 20:49:12 ChatGPT got nearly the same wording. The two clocks then ran together for about half an hour. These were different conversations with different tools and context, so this is a useful contrast in choices, not a controlled trial.

Claude took the rationality hypothesis seriously and harvested consequences. It produced a conditional dichotomy, an infinite approximation criterion and a large continued-fraction scan. ChatGPT tried to improve an interpolation determinant with divisibility from Euler’s recurrence. The next pair of prompts crossed the findings in one direction and the other, about 65 seconds apart.

[Claude’s audit](../research/claude/notes/Round23.md) found real periodicity in the modular computations. The obstacle survived it. A bound excluding approximations with exponent $2+\epsilon$ for every **fixed** positive $\epsilon$ could still allow the approximations inherited from e. The proposed contradiction needed control while $\epsilon$ itself shrinks. Changing a constant in the existing bound does not exchange those quantifiers.

An earlier [experiment with a stand-in for π](../research/claude/notes/Round20.md) illustrates why this is treacherous. Replace π with $920/157-e$. Its sum with e is rational by construction. Yet at $\log Q=30{,}000$ the reported number of convergents divided by $\log Q$ was 0.841 for the substitute and 0.845 for π. They look almost the same in that statistic. One has a built-in explanation for what must eventually happen.

## 6. The overnight search kept finding the same missing verb

Ten scheduled runs shared a brief. Each run was asked to try a genuinely new mechanism and close the hard step. The instruction also distinguishes continued work from a breakthrough worth reporting. The snapshot containing the replies cannot tell us which notifications were delivered.

The missing verb was *transfer*. What lets a relation among values survive a change of branch, field or endpoint?

| Attempt | What moved | What remained stuck |
| --- | --- | --- |
| [Gaussian division](../research/claude/notes/Round18.md) | A zero at 1 permits analytic division | The twin $e^{3x}-e\,e^{2x}$ already vanishes there. Why should the quotient have the required arithmetic structure? |
| [First Round 24](../research/chatgpt/research/round24/CANONICAL.md) and [second Round 24](../research/chatgpt/research/round24/RESEARCH.md) | The notes study differential modules and local specialization of E-values | Two ways to evaluate a nested exponential need not agree. A formal norm discrepancy helps only after proving compatibility. |
| Round 29 | Monodromy relates branches of functions | One vanishing numerical branch does not furnish vanishing on the others. |
| Round 32 | A group acts on functions produced by integration | Its action on the desired numerical relations is precisely what needs justification. |
| Round 33 | Abstract exponential fields can isolate a proposed defect | The report acknowledges that the construction loses the analytic and arithmetic structure of the actual numbers. |

The last three rows are retrospective readings of reports. The original attachments for 25–33 are missing. The two reports numbered 24 have distinct content under the same archive name. See the [notebook comparison](two-notebooks.md).

## 7. Where the lost distance really was

Claude’s final push spent [two large searches](../research/claude/notes/Round26.md) looking for a witness. A rational approximation to the right kind of recurrence might have given a short proof. The strategy had a reasonable attraction. A hit could be inspected locally, using tools already in the room. The controls show those tools found exponential examples. The limited coefficient boxes make the absence of period examples much harder to interpret.

Three moments deserve different kinds of credit.

1. **Forecast.** Neon named the general conjecture, Claude wrote down its two inputs, and ChatGPT eventually studied what happens if just that plane is allowed to fail.
2. **Placement.** [Claude’s Round 24](../research/claude/notes/Round24.md) wrote $e=r+i\log(-1)$. This is the most precise contact with the actual statement used in the released pair theorem. [Round 25](../research/claude/notes/Round25.md) also estimated where the classical auxiliary-function count lost a logarithm. That estimate was heuristic.
3. **Proof.** The [released argument](release.md) controls a whole family of paths by arithmetic estimates on how relations can vary. It needs an upper bound whose constant survives a change in a separate truncation parameter. None of the notebooks contains such a bound or derives it from the finite experiments.

The next question I would have asked is smaller than “prove Schanuel” and more demanding than “try another integral”. Pick a proposed symmetry and name exactly which numerical relations it preserves. Exhibit a control where that preservation fails. What extra arithmetic hypothesis excludes the control, and do we know it for the path from 1 to e? The notebooks repeatedly reached the first two questions. The third is where the released work lives.

[Timing and uncertainty](time.md) · [Every prompt](prompts.md) · [Independent checks and corrections](two-notebooks.md) · [The two paths through OpenAI’s source](release.md)

