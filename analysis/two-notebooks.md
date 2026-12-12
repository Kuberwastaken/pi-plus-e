# The benchmark, the control and the missing step

A postmortem of the Gemini and ChatGPT conversations, read alongside the working files. **13 December 2026**

In its first answer, Gemini Neon proposed two ways the problem might have fallen. The second was a proof of Schanuel’s conjecture. At the end of that very answer it placed its bet on the first route, a direct Padé construction. By the last answer, the second route had become the obvious one in retrospect.

Both statements belong in the record. Naming a sufficient theorem costs a few lines. Predicting which theorem will yield is harder. Finding the mechanism that makes it yield is where the search fell short.

## Whose results are these?

The download names identify the agent that packaged each collection. They are a poor guide to authorship. The simplest way to see what crossed between chats is to ignore filenames and compare file contents.

| What was compared | What the bytes show |
|---|---|
| Gemini's 74 files against [snapshot (6)](../research/chatgpt/archive/originals/pi-plus-e%20%286%29.tar.gz) | All 68 non-cache files in that snapshot appear unchanged. The six additions are five Markdown files and a Git ignore file. |
| Gemini against the final Claude tree and ChatGPT's expanded [cumulative project](../research/chatgpt/lean/pi-plus-e/) | 62 files occur in all three, including every Gemini Lean source (13), Python script (22) and text file (18). |
| The cumulative project against Claude | All 24 Lean files match. They have 23 distinct contents. The [early ChatGPT drafts](../research/chatgpt/research/early/) are outside that comparison. |
| [Nested archives](../research/chatgpt/archive/originals/) against the expanded ChatGPT tree | 23 archives, 22 distinct. The two snapshot 10 downloads match exactly. Of 265 distinct member contents, [18 survive only inside these archives within this collection](snapshot-variants.md). |

The [Gemini export](../research/gemini/) is a remarkably good record of **what Neon saw**. It carries the working team's first ten rounds. The original commentary and test proposals are in the dialogue. Counting the duplicated Lean files as independent replications would erase the most interesting part of the experiment, how a suggestion traveled out of one chat and came back with a measurement.

Round numbers also collide. ChatGPT's [standalone Round 2](../research/chatgpt/research/early/pi_e_round2/RESEARCH.md) studied logarithmic approximation. The [shared Round 2](../research/gemini/research_log/round02_reports.md) contains follow-ups to the first hunt. The author's relays, the ChatGPT reports and the cumulative files overlap. Adding their round counts would have no useful interpretation.

## What the solved-benchmark prompt changed

The second prompt barred search and told Neon that other models had solved the problem. This was an instruction to reason from a premise. The conversation offers no independent test of that premise or of how the same model would have behaved without it.

Two turns show the practical effect. After seeing the eighth-round handoff, Neon declined to supply a family satisfying both smallness and the arithmetic condition. The author reasserted the benchmark. In the next reply Neon immediately reopened the search. No new lemma intervened. It proposed three directions that the working notebook could test.

| Proposal | What the team learned |
|---|---|
| Add a complex multiplication elliptic curve to an interpolation argument | The [parameter count](../research/gemini/experiments/group_counts_and_audits/r10_group_count_output.txt) went from a deficit of 1 to 1.75 or 4, depending on the configuration. The extra derivatives raised the arithmetic cost. A heuristic count with omitted logarithms cannot exclude every construction on those groups. |
| Study the generating function of $\lceil m!\pi\rceil$ | The proposed identity under rationality recovers the same prescribed factorial tail coefficient by coefficient. The [Round 9 notes](../research/gemini/research_log/round09_notes.md) locate the new information one would need about the actual digits. |
| Search more widely for identities among exponential-type values | In the [quadratic test](../research/gemini/experiments/e_function_and_lifts/r10_elift2_output.txt) 34 values gave a lattice of dimension 102. The shortest vector found had height about $10^{16.1}$ against a heuristic $10^{15.9}$. Substituting $\pi'=22/7-e$ recovered a planted relation of height 22. That control validates a detection capability within a finite search. |

ChatGPT noticed the tradeoff while it was happening. Treating success as given kept generating hypotheses and encouraged the assumption that a missing comparison must exist. The most productive use of that pressure was to ask each suggestion for an experiment that could make the team abandon it.

### A promising signal survived removal of one of the constants

The [Round 5 construction](../research/gemini/research_log/round05_notes.md) took the diagonal Padé approximant $N_n(z)/D_n(z)$ to $\exp z$ at $z=1+i\pi$. Euler's identity gives $\exp z=-e$. The polynomial residual $-eD_n(z)-N_n(z)$ involves both constants and gets very small. Neon treated this as a breakthrough. ChatGPT investigated elimination.

Then the team deleted the 1. At $z=i\pi$ the exponential becomes $-1$. The entire calculation now involves only $\pi$. The residual still shrank, and by the notebook's own score it performed better at every tested order.

| Order $n$ | $1+i\pi$ | $i\pi$ only |
|---:|---:|---:|
| 10 | 0.172 | 0.231 |
| 20 | 0.326 | 0.365 |
| 40 | 0.431 | 0.459 |
| 80 | 0.508 | 0.531 |

These are the [archived scores](../research/gemini/experiments/pade_and_determinants/r06_output.txt) $\eta=-\log|L|/\log H$, with the height convention in the [original script](../research/gemini/experiments/pade_and_determinants/r06_pade_bar.py). The replay below checks all eight roundings with rational intervals. The sequence measures effective approximation of the exponential at these arguments. It cannot by itself diagnose arithmetic interaction between $e$ and $\pi$.

The [Round 6 retraction](../research/gemini/research_log/round06_notes.md) needed its own [Round 8 erratum](../research/gemini/research_log/ERRATA.md). Pure exponential forms can beat the proposed baseline of 1 at fixed higher degree. Even a promising finite score must be compared to an estimate at the actual height and degree. In Neon's larger Hermite basis, $D=6$, $n=48$ yielded 1.466 while the total degree had climbed to 54. The degree column in that table is a scale for comparison, not a proven finite-height cutoff.

## Three levels of a partial result

### 1. An integer that really must vanish

ChatGPT's [early certificates](../research/chatgpt/research/early/pi_e/certificates.json) and the shared [Lean ladder](../research/gemini/PiPlusE/Basic.lean) use the same argument. Enclose $\theta=\pi+e$ strictly between $a/b$ and $c/d$ with $bc-ad=1$. If $\theta=p/q$ with $q>0$, the two integers $bp-aq$ and $cq-dp$ are positive. Thus

$$q=d(bp-aq)+b(cq-dp)\ge b+d.$$

The strongest early certificate yields a **359-digit** lower bound. The strongest shared Lean witness yields a **251-digit** lower bound. A larger number says nothing about the checking environment. The [early Lean draft](../research/chatgpt/research/early/pi_e/README.md) was expressly uncompiled.

There is a more interesting use of discreteness in [Round 19](../research/chatgpt/lean/pi-plus-e/Round19/HeightIndep_500.lean). Set $H=10^{163}$. Three rows $(q,p,s)$ have both $|qe-p|$ and $|q\pi-s|$ at most $1/(4H)$. Suppose $Ae+B\pi+C=0$ for integers with $|A|,|B|\le H$. Then $Ap+Bs+Cq$ is an integer of absolute value at most $1/2$, so each row annihilates $(C,A,B)$. The determinant in $(q,p,s)$ order is **−1**. This gives a bounded independence result without any bound on $C$.

### 2. A sharp threshold with no way to place π on either side

For $B_0=B_1=1$ and $B_{n+1}=(4n+2)B_n+B_{n-1}$, write $E_n=B_nx-C_n$ with $C_n$ a nearest integer. The defect

$$C_{n+1}-(4n+2)C_n-C_{n-1}=4nE_n+2E_n+E_{n-1}-E_{n+1}$$

is an integer. If $n|E_n|$ is bounded, the last three terms tend to zero. Thus a finite $\limsup n|E_n|$ lies on the quarter grid. Below $1/4$ the defect eventually vanishes. At the boundary a constant defect of 1 becomes possible.

[ChatGPT's standalone Round 3](../research/chatgpt/research/early/pi_e_round3/RESEARCH.md) develops the quantization argument on paper. The shared [Lean file](../research/gemini/lean/rigidity/M5_GapQuarter.lean) states a related uniform bound and constructs a sharp witness outside the rational span of $1,e$. Distinguish that file's precise theorems from the entire paper argument. The obstacle survives even a perfect classification of the threshold. Under $\theta=p/q$, choosing $x=q\pi$ gives exactly the exceptional case $x=p-qe$. The recurrence explains why that case is possible.

### 3. An equivalence that explained the success of the search

ChatGPT proposed positive moments after questioning a rule that a first experiment had to succeed. [Claude's Round 11](../research/claude/notes/Round11.md) changed the quadratic congruence for a square into a linear one by using nonnegative basis coefficients. [ChatGPT's Round 13](../research/chatgpt/research/round13/RESEARCH.md) found arithmetic cancellations while the deterministic construction still paid too much for low-degree corrections.

The [Round 14 classification](../research/chatgpt/research/round14/RESEARCH.md) explains why the shape of a positive polynomial matters. For the two weights $e^t$ and $4/(1+t^2)$ on $[0,1]$, the ratio of positive moments lies strictly between $1/4$ and $e/2$. A relation $Ae+B\pi\in\mathbb Q$ forces the ratio of sufficiently small integral-certificate moments to be $-B/A$ by discreteness. Many possible relations besides the sum would break the construction.

[ChatGPT's Round 15](../research/chatgpt/research/round15/RESEARCH.md) separated the kernels. For an integer polynomial $H$ with $H(0)=m,H(1)=0$, set

$$W(t)=e^t(q+H+H')+\frac{2qt(1-t)^2}{1+t^2}.$$

The first part integrates to $q(e-1)-m$ by the product rule. The second has antiderivative $q(t^2-4t+4\arctan t)$ and contributes $q(\pi-3)$. The total is $\delta=q(\theta-4)-m$.

| $q$ | $m$ | Degree of $H$ | $\delta$ approximately | Certified upper bound for $W$, rounded up |
|---:|---:|---:|---:|---:|
| 4 | 7 | 46 | 0.439498 | 1.511 |
| 28 | 52 | 66 | 0.076485 | 0.233 |
| 64 | 119 | 86 | 0.031967 | 0.163 |
| 264 | 491 | 106 | 0.006863 | $1/9$ |

Every [saved certificate](../research/chatgpt/research/round15/two-kernel-certificates.json) passes the independent sign and size checks below. [Claude's follow-up](../research/claude/notes/Round15.md) records the transfer into [Lean](../research/claude/lean/PositiveKernel/TwoKernelLift.lean). For any already positive $\delta$, one can shape $W$ to have upper bound arbitrarily near $\delta$. In the version with $4\mid q$, arbitrarily small positive certificates are equivalent to irrationality. An independent construction of such a sequence would have solved the problem. The lift itself takes the difficult positive scalar residue as input.


## When a real zero travels badly

The first 3-adic proposal had a genuinely attractive asymmetry. The 3-adic exponential at 3 is congruent to 4 modulo 9. The first two terms give $1+3$, and every later term is divisible by 9. The only cubes modulo 9 are 0, 1 and 8. So no rational cube can be this value, since a candidate rational root would have to be a 3-adic unit.

The team could manufacture a real zero under rationality and exclude its local counterpart. It still needed a reason the zero had to travel. The [Round 9 control](../research/gemini/experiments/padic_and_artin_hasse/r09_padic_output.txt) found a closely related expression with different values at the two places.

The [later ChatGPT counterexample](../research/chatgpt/research/round24/RESEARCH.md) can be checked without any transcendence theory. Take the Taylor series at zero of

$$g(z)=\sqrt{1-9z/25}-4/5,$$

choosing the square root with constant term 1. At $z=1$ the real square root is $4/5$, so $g(1)=0$. Over the 3-adics, every nonconstant term of the square root vanishes modulo 3. Of the two roots of $X^2=16/25$, only $-4/5$ reduces to 1. Thus **the same rational Taylor series gives $-8/5$** after subtracting $4/5$. A common formula and convergence at both places do not identify the branches.

That distinction clarifies the more ambitious rounds.

- In [Rounds 16](../research/chatgpt/research/round16/RESEARCH.md) and [17](../research/chatgpt/research/round17/RESEARCH.md), the notes use an embedding of exponential-type values into meromorphic functions. A simple zero of $c-\exp z$ obstructs extraction of arbitrary roots in that field. No independent reason put the required root of $\pi$ there.
- [Claude's Gaussian audit](../research/claude/notes/Round18.md) and ChatGPT's reply agree on the failure of the proposed division argument. The expression simplifies to $(\pi-r)\exp(2x)+\exp(3x)$. Its value at zero already contains $\pi$. The same [Round 18 notebook](../research/chatgpt/research/round18/RESEARCH.md) also develops a narrower transfer argument for a particular class of entire arithmetic functions called E-functions. That part survives the objection to the Gaussian expression.
- [Rounds 23](../research/chatgpt/research/round23/RESEARCH.md) and [24](../research/chatgpt/research/round24/RESEARCH.md) ask how far the narrower transfer can go. Assume $\pi+e=r$ rational and take an odd prime $p$ away from the denominator. Then $\exp(ipe)=-\exp(ipr)$. Specializing the right side gives residue $-1$. First choosing a local root $v^p=\exp_p(p)$ and then forming $\exp_p(ipv)$ gives residue $+1$. An algebraic extension tells us how to operate on $v$ with polynomials. Identifying these two exponential evaluations requires additional analytic compatibility. The apparent contradiction measures exactly the missing assertion.
- The [second part of Round 24](../research/chatgpt/research/round24/CANONICAL.md) asks whether changing the representative of a value could avoid that problem. Its proposed minimal differential module would force every E-representation of $\pi=r-e$ to have local radius at most $p^{-1/(p-1)}$. The arctangent series with much better radii belong to the other function class. The claim is a written argument in the archive, without a fresh formal check.

### A useful detour through logarithmic scales

In between, ChatGPT challenged a stopping rule a second time. A power-law irrationality exponent leaves room for logarithmic differences. Under $\pi=a/b-e$, reflecting a reduced approximant $A/B$ to $e$ produces $(aB-bA)/(bB)$. Its cancellation factor divides $b^2$, so for fixed $b$ the denominators stay comparable. The exceptional convergents of $e$ would leave a signature in $\pi$.

The [Round 20 argument](../research/chatgpt/research/round20/RESEARCH.md) predicts under this hypothesis that $\sum_{n\ge3}1/(n^2(\log n)^s\sin^2 n)$ converges exactly for $s\ge3$ among $s>0$. The proposed boundary comes from Euler's large partial quotients of order $j$ at logarithmic denominator size $j\log j$, giving a comparison series with terms $j^{2-s}/(\log j)^s$. [Round 21](../research/chatgpt/research/round21/RESEARCH.md) pursues the leading constant and [Round 22](../research/chatgpt/research/round22/RESEARCH.md) the supply of usable rows for an interpolation determinant. These are predictions under the hypothesis. The team still needed a theorem about the actual sine sequence that violated one of them.

## Where the evidence changes

The following links lead to summaries of reported arguments. The [research collection](../research/chatgpt/docs/REPRODUCIBILITY.md) lacks the original attachments for Rounds 25–33, so the reported checks remain unaudited.

| Report | Proposed move | Outstanding issue |
|---|---|---|
| [25](../research/chatgpt/research/round25/REPORT-SUMMARY.md) | Control local radii for nested exponentials | Functional convergence still needs an arithmetic comparison at the numerical value. |
| [26](../research/chatgpt/research/round26/REPORT-SUMMARY.md) | Interpolate several logarithm branches | Reduced denominators grow faster than the gain in precision. |
| [27](../research/chatgpt/research/round27/REPORT-SUMMARY.md) | Classify algebraic compositions with exponentials and logarithms | A different function might represent the very same value. |
| [28](../research/chatgpt/research/round28/REPORT-SUMMARY.md) | Isolate the cross term in a Gaussian integral | Cancelling the logarithmic terms also loses the desired $\pi$. |
| [29](../research/chatgpt/research/round29/REPORT-SUMMARY.md) | Use continuation around a singularity to obtain enough zeros for division | The hypothesis gives one branch. |
| [30](../research/chatgpt/research/round30/REPORT-SUMMARY.md) | Interpolate Padé order locally | No construction of sufficiently good approximations to $\pi$ violating the predicted valuations. |
| [31](../research/chatgpt/research/round31/REPORT-SUMMARY.md) | Test rational differential operations on the endpoint | Local derivatives remain compatible with the assumed relation. |
| [32](../research/chatgpt/research/round32/REPORT-SUMMARY.md) | Organize iterated integrals by their differential Galois group | A symmetry of functions can fail to preserve a relation after evaluation. |
| [33](../research/chatgpt/research/round33/REPORT-SUMMARY.md) | Construct abstract exponential fields with a defect on a specified plane | The model need not implement the analytic exponential on the complex numbers. |

The instruction after Round 32 sharpened the reporting threshold. ChatGPT promised silence until a complete proof. A further progress report survives immediately afterward. This documents a mismatch between the stated threshold and the visible record. It gives no basis for inferring which automation settings actually changed or whether a notification reached the author.

The last two reports are the most suggestive in hindsight. The rational spans of $1,2\pi i$ and $1,\pi i$ coincide. So the final report singles out precisely the plane relevant to the short Schanuel deduction. The preceding report even asks which symmetries survive evaluation. The [release comparison](release.md) describes the much more demanding statement needed about the actual numbers. Exhibiting an abstract field with an allowed defect moves in the opposite logical direction from excluding that defect in the complex exponential field.

## Four corrections for anyone reusing the results

1. **The Lean digit implication.** [The two declarations](../research/gemini/lean/reductions/Digits.lean) show that rationality forces the eventual pattern and, by contraposition, infinitely many exceptions imply irrationality. These are the same direction. The converse is easy on paper. In factorial base $e$ contributes digit 1 at each $n\ge2$. If $\pi$ eventually contributes $n-2$, the combined tail beyond $N$ is $\sum_{n>N}(n-1)/n!=1/N!$ by telescoping. A rational finite prefix then gives a rational sum. The converse is absent from this file despite the [summary](../research/gemini/RESULTS_SUMMARY.md).
2. **A reduced lattice vector need not be optimal.** The [Gemini copy](../research/gemini/research_log/round10_notes.md) still says “best-possible”. The [revised note](../research/chatgpt/lean/pi-plus-e/Round10/NOTES.md) describes the vector as LLL-reduced and withdraws the optimality claim. Also, $b>10^{250}$ gives a necessary scale for a test requiring $|W|<b^{-m}$. Meeting $10^{-250m}$ alone is insufficient.
3. **A printed minus infinity hid a finite error.** The [Artin–Hasse experiment](../research/gemini/experiments/padic_and_artin_hasse/r10_artin_hasse.py) used 60 decimal digits. The [log](../research/gemini/experiments/padic_and_artin_hasse/r10_artin_hasse_output.txt) shows a zero numerical difference for the plain exponential at order 243. The [working notes](../research/claude/notes/Round10.md) inferred error below $10^{-400}$. In fact the first omitted term is $3^{244}/244!$ and the later term ratios are at most $3/245$. The error lies between **$1.85\times10^{-362}$ and $1.89\times10^{-362}$**. Both partial sums have the same 418-digit reduced denominator. The least common multiple of the Artin–Hasse coefficient denominators has 419 digits. The Artin–Hasse error against its own limit $\exp(3/2)$ exceeds 0.023465. The verdict survives the correction.
4. **Bit length is an upper estimate.** The [Round 20 audit](../research/chatgpt/research/round20/RESEARCH.md) caught a possible off-by-one in the claimed decimal exponent of a denominator. Even 9 has four bits, and $\lfloor4\log_{10}2\rfloor=1$ would wrongly suggest $9\ge10$. Snapshot 11 retains the old code. The [later file](../research/chatgpt/lean/pi-plus-e/Round19/frontier.py) explicitly enforces $10^k\le q<10^{k+1}$. This source correction does not imply the reported run actually missed by one.

## Replay the finite checks

Run `python checks/notebooks.py` from the repository root with Python 3.10 or later. The [checker](../checks/notebooks.py) reads the original files as data and uses only the standard library. It checks the 319 entries of the historical manifest and the snapshot comparisons, brackets $\pi$ and $e$ with exact rational series, validates twelve Farey intervals and three simultaneous approximations, and recomputes all eight Padé scores with outward rounding and integer powers.

For each of the four positive certificates it independently expands $H$ in ordinary powers, bounds $\exp(-t)$ by its degree 25 and 26 Taylor polynomials on $[0,1]$, and converts the resulting bounds on $(1+t^2)e^{-t}W$ to normalized Bernstein coefficients. Positive interior lower coefficients give strict positivity. The upper estimate uses $\exp(t)/(1+t^2)<3$. The script also checks 100 truncations each of two local controls and reconstructs the order-243 Artin–Hasse coefficients by multiplying truncated series.

The replay does not compile Lean, rerun the large Arb computations or certify the general results in the mathematical notes. It separates the finite claims that can be checked today from the infinite steps the team needed.

