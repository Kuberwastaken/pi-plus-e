# Round 20: logarithmic approximation signatures

Status: no proof of Irrational (Real.pi + Real.exp 1). No Lean kernel verification this round. The following are mathematical arguments using standard continued-fraction facts. No novelty claim.

## 1. Critical logarithmic Flint Hills series

For irrational x define

S_x(X) = sum_{3 <= n <= X} 1/(n^2 ||nx||^2),
L_s(x) = sum_{n >= 3} 1/(n^2 (log n)^s ||nx||^2), s > 0.

Here ||y|| is distance from y to Z. Let p_k/q_k be the regular continued-fraction convergents of x. Ignore the first few indices with q_k < 3 or duplicate denominators.

Lemma: for q_k <= n < q_{k+1}, the points nx modulo 1 are separated on the circle by at least delta_k = ||q_k x||, and each has distance at least delta_k from 0. This follows from the best-approximation property of convergents of the second kind, since both n and any nonzero difference of two indices are less than q_{k+1}. On each side of 0, the j-th nearest point is at distance >= j delta_k. Consequently the sum of inverse squared distances over the block is at most 2 zeta(2)/delta_k^2. Since 1/(q_{k+1}+q_k) < delta_k < 1/q_{k+1}, the entire block's contribution to L_s is at most 8 zeta(2) (q_{k+1}/q_k)^2/(log q_k)^s. Its contribution is at least the single term n=q_k, which exceeds (q_{k+1}/q_k)^2/(log q_k)^s.

Therefore L_s(x) converges iff sum_k (q_{k+1}/q_k)^2/(log q_k)^s converges. The same bounds with s=0 bound partial sums S_x between complete blocks (with a one-block shift).

For Euler's continued fraction e=[2;1,2,1,1,4,1,1,6,...], the ratios q_{k+1}/q_k are between a_{k+1} and a_{k+1}+1. Among each block of three partial quotients two equal 1 and one equals 2j. At every index in block j, log q_k = j log j + O(j) (the recurrence gives ratios at least a_{k+1} and at most a_{k+1}+1; multiply over blocks and use Stirling). Thus L_s(e) converges iff sum_{j>=2} j^{2-s}/(log j)^s converges, i.e. iff s>=3. Also S_e(X) is comparable to (log X/log log X)^3 for sufficiently large X: sum the squared large ratios through block j, obtaining order j^3, and use the estimate for log q_k. The incomplete final block is bounded above by the next full block. All comparison constants are positive.

### Rational translations and reciprocals

If x+y=a/b, b positive integral, then ||bnx||=||bny|| and ||bnx||<=b||nx||. Hence for n>=3,
1/(n^2||nx||^2) <= b^4/((bn)^2 ||bny||^2).
It follows that S_x(X)<= b^4 S_y(bX), and conversely. With logarithmic weights the same proof gives a further constant depending on b,s, since log(bn)/log n is bounded. This proves equivalence of L_s convergence for x and y; also transfers the two-sided growth estimate, with changed constants. Integer shifts and reflection trivially preserve both statistics. For a positive irrational x, reciprocal exchanges the numerators and denominators of all sufficiently late convergents (up to an index shift). Numerators are comparable to denominators by x, so the block comparison proves the same convergence equivalence and two-sided order of partial sums for 1/x. Alternatively, map n to the nearest integer to nx, which has bounded multiplicity and size comparable to n for large n; then ||m/x|| <= ||nx||/x, giving the analogous partial-sum comparison.

Because 2||n/pi|| <= |sin n| <= pi||n/pi||, we have, under e+pi rational,

sum_{3<=n<=X} 1/(n^2 sin^2 n) asymptotic in order to (log X/log log X)^3,

and sum_{n>=3} 1/(n^2 (log n)^s sin^2 n) converges iff s>=3.

Consequently convergence at s=5/2, or just liminf of the partial sum divided by (log X/log log X)^3 equal to zero, would prove the target. Neither is proved here.

### Metric comparison (not a statement about pi)

For any s>2 choose 1<a<s-1. For x uniform in [0,1], the set ||nx||<1/(n(log n)^a) has measure 2/(n(log n)^a) for sufficiently large n. By Borel-Cantelli, almost every x encounters only finitely many such events. The integral of the n-th summand of L_s restricted to the complement of that set is at most 2/(n(log n)^(s-a)), by integrating t^{-2} on the two halves of the circle. These integrals are summable. Tonelli proves that the truncated series is finite almost everywhere, and the finitely many removed terms are finite for irrational x. Thus L_s converges for almost every x for s>2. This cannot be specialized to pi. Exponent mu(x)=2 also does not suffice: e itself is a counterexample to convergence at s=5/2.

## 2. A finite normalized continued-fraction spectrum under the hypothesis

Let r=a/b be reduced, b>=1, and x=r-e. Write P_j/Q_j for the convergent of e immediately preceding the partial quotient 2j. Put

g_j=gcd(aQ_j-bP_j,bQ_j), positive.

Then g_j divides b^2, because it divides both b^2Q_j and b^2P_j and gcd(P_j,Q_j)=1. The reduced rational approximant to x is (aQ_j-bP_j)/g_j divided by bQ_j/g_j. Denote its denominator by Q'_j. Since Q_j^2 |e-P_j/Q_j|=(2j+O(1))^{-1}, its approximation coefficient for x is (b/g_j)^2 times that for e. For all large j it is a convergent of x by Legendre's theorem. Its next partial quotient a'_j is 2j*g_j^2/b^2+O_b(1), by the usual bounds a_next < 1/(q^2|x-p/q|) < a_next+2. Since log Q'_j=j log j+O_b(j),

a'_j * log log Q'_j / log Q'_j = 2g_j^2/b^2+o(1).

The sequence g_j is periodic: the convergent matrices for e modulo b^2 evolve by blocks of three invertible matrices, with entries depending only on j modulo b^2. Augment the matrix state by j mod b^2; its update is an invertible permutation of a finite state space. The gcd with b^2 is determined by this state, hence every value of g_j recurs infinitely often.

Conversely consider any sequence of convergents of x whose normalized next partial quotients tend to a positive value or infinity. Their unnormalized next partial quotients tend to infinity, so q^2|x-p/q| tends to zero. Mapping back via r-x gives approximants to e whose approximation coefficients are at most b^2 times as large; these are convergents of e for all large indices, and their next partial quotients tend to infinity. The only such convergents of e immediately precede 2j. Thus they are among the transformed P_j/Q_j already considered. This proves that the positive accumulation values of the normalized digits for x are exactly the finite rational set {2g^2/b^2 : g occurs in one period of g_j}. There is no subsequence tending to infinity. No need to assert whether zero occurs. This is a necessary condition for pi+e rational, not an equivalent criterion. No unconditional theorem on pi's normalized digits that violates this condition was found.

## 3. Literature and limits

OpenAI, The irrationality exponent of pi is 2 (24 Sep 2026), https://github.com/openai/math/tree/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026 . The source explicitly chooses a fixed exponent nu>2 and then fixes dimension before approximation scales. The stated Flint Hills consequence is for power weights, not the logarithmic boundary. The public formalization scope and comparator reports are available; no local verification was done here.

Yuya Dan, Critical convergence and Hausdorff measures for generalized Flint Hills series, https://arxiv.org/abs/2609.12338 . Relevant continued-fraction/metric comparison methods, but no pointwise logarithmic convergence for pi established by the source.

Gregory V. Chudnovsky, Irrationality exponents of logarithmic numbers: Values, quotients, and graded approximation, https://arxiv.org/abs/2610.28079 . More recent generalizations of interpolation determinants; not a logarithmic-scale nonescape estimate for pi.

## 4. Audit of Round19 frontier.py

The script reports k=int(q.bit_length()*0.30102999566) as a lower decimal exponent. Bit length gives an upper bound on log2 q, not a lower bound. The formula can overstate the bound by one decimal exponent. Compute k with an integer comparison instead: start with k=int((q.bit_length()-1)*0.30102999566), then while 10**(k+1)<=q increment k, while 10**k>q decrement k. This proves 10**k<=q<10**(k+1). The script's particular 200000-digit output has not been rerun; python-flint is unavailable. The denominator frontier remains a finite result regardless.

No new Lean theorem was compiled. Lean is not on PATH. The exact remaining target is Irrational (Real.pi + Real.exp 1). The results above are conditional consequences and do not close it.
