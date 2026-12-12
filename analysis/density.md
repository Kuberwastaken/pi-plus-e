# Could a fake π pass our test?

Round 20 asked what could be learned from the *frequency* of good approximations. If the sum were a fraction $r$, then $\pi=r-e$. A particularly revealing control is to choose $r$ close to the sum, set $x=r-e$ and see how long a measurement on $x$ resembles the one on π.

The continued fraction of $x$ gives a series of fractions called convergents. Let $N_x(T)$ count the convergents with denominator $q$ satisfying $\log q\le T$, where log means natural logarithm. The graph plots $N_x(T)/T$ for 300 thresholds, beginning at 100. The horizontal axis is logarithmic in T. The vertical range changes for the wider comparisons.

| Input | Count at T = 30,000 | Count / T |
| --- | ---: | ---: |
| π | 25,357 | 0.8452 |
| e | 10,526 | 0.3509 |
| 41/7 − e | 18,335 | 0.6112 |
| 293/50 − e | 27,550 | 0.9183 |
| 920/157 − e | 25,226 | 0.8409 |

The last row is a deliberate choice from the [Round 20 controls](../research/claude/notes/Round20.md). It is close **in this statistic**. You can distinguish the numbers themselves with a few ordinary decimal places. The point is how a finite experiment can hide very different long-term behavior.

[ChatGPT’s working notes](../research/chatgpt/research/round20/RESEARCH.md) and the Claude notebook discuss how rational translation would constrain the *eventual* growth of this count. Evidence at a large finite threshold cannot prove a statement about an infinite tail. The early notebook’s comments about an onset near $3b^2$ should be treated as a heuristic.

## How the site got its numbers

The [original script](../research/claude/experiments/08-dynamics-and-continued-fraction-of-pi/Round20-hurwitz-structure/dyn.py) skips the integer part and estimates log q using bit length times log 2. This can count a threshold crossing a little late. The [new script](../checks/density.py) includes the leading convergent, uses a rational enclosure for each input and requires the two endpoints to agree on each continued-fraction quotient. It compares 160-bit MPFR logarithms with the plot thresholds and checks that none used is close to a boundary. Small differences from the old table are expected. These are plot data, not a kernel proof.

Run `python checks/density.py` with Python 3.10+ and gmpy2 2.3.2 to regenerate [all five series](../checks/density.json).
