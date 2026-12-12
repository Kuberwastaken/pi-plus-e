# Another ten decimal places

**13 December 2026 · New calculation for the retrospective.** Suppose $\pi+e=p/q$ with integers $p,q$ and $q>0$. The [new integer check](../checks/frontier.py) gives

$$q>10^{100018}.$$

That is a minimum of **100,019 digits**. There is no claim of a record. The proof is finite and conditional on a fraction existing. A larger finite exclusion still leaves infinitely many candidates.

## What changed

| Check | Result | Evidence |
| --- | --- | --- |
| [Shared Lean witness](../research/claude/lean/PiPlusE/Basic.lean) | 251 digits | Archived compilation plus a fresh arithmetic test of the witnesses |
| [Early ChatGPT certificate](../research/chatgpt/research/early/pi_e/certificates.json) | 359 digits | Fresh arithmetic test. The accompanying Lean draft was uncompiled. |
| [Claude’s Arb calculation](../research/claude/notes/Round21.md) | At least 100,015 digits | Historical report after correcting the decimal exponent code |
| New integer interval at 200,030 decimal places | At least 100,015 digits | 194,395 common continued-fraction quotients. Bound begins 13848654. |
| New integer interval at 200,040 decimal places | At least 100,019 digits | 194,407 common quotients. Bound begins 43392276. |

The second check at high precision independently reaches the scale reported in the notebook and goes four digits beyond it. Claude’s code passes 30 guard digits to Arb. The new method sets an integer scale directly. Equal decimal precision settings need not produce identical intervals.

## Check from first principles

Use $\pi=16\arctan(1/5)-4\arctan(1/239)$. Applying the tangent double-angle formula twice to $\arctan(1/5)$ gives $120/119$. Subtracting $\arctan(1/239)$ gives tangent 1 in the first quadrant. The alternating series for each arctangent has a remainder bounded by the next term. Sum 145,000 and 43,000 terms respectively. For e sum 51,000 terms starting at $1/0!$. The tail from $1/n!$ onward is less than $2/n!$ for this n.

All three sums can be evaluated by the same recursion. Start with a term of 1, setting aside the arctangent prefactor. The ratio to the next term is $1/(j+1)$ for e and $-(2j+1)/(m^2(2j+3))$ for $\arctan(1/m)$. Each step maps a remaining tail $x$ to $1+r_jx$. Composing the maps in a balanced tree only uses integers for numerators and denominators. Round outward at scale $D=10^{200040}$. The program checks the resulting interval has width at most $42/D$.

Run the continued-fraction algorithm on both ends while their quotients agree. The final argument needs no trust in the search. The script checks by cross multiplication that the entire interval is strictly between $a/b$ and $c/d$, that $bc-ad=1$, and that $b+d>10^{100018}$. Any interior $p/q$ makes $bp-aq$ and $cq-dp$ positive integers, so

$$q=d(bp-aq)+b(cq-dp)\ge b+d.$$

## Replay

Run from the repository root with Python 3.10 or newer and gmpy2 2.3.2, including assertions. The library supplies fast integers. No Arb, floating-point rounding decision or Lean environment is involved.

~~~sh
python -m pip install gmpy2==2.3.2
python checks/frontier.py
cd checks
python -c "from frontier import verify; verify(200030)"
~~~

The [smaller tests](../checks/notebooks.py) need only the standard library.

