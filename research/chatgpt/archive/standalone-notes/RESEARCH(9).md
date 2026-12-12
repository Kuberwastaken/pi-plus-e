# Round 21 — exact critical Flint Hills asymptotics and quantitative determinant barrier

**Status:** Irrational (Real.pi + Real.exp 1) is not proved. No new Lean kernel check. Results below are mathematical derivations from classical continued-fraction facts and the displayed parameter conditions of the September 2026 preprint. The exact constant and Mellin consequence are conditional, and novelty has not been established.

## 1. Uniform additive-error block lemma

For irrational x and consecutive sufficiently late convergents p/q and p'/Q (q>=3), write delta=||qx|| and a=floor(Q/q). Standard bounds give 1/(Q+q)<delta<1/Q. Define B=sum_{q<=n<Q}1/(n^2||nx||^2).

**Lemma:** B=zeta(4)/(q delta)^2+O(1)=zeta(4)a^2+O(a+1), with absolute implied constants.

Proof. The multiples n=mq in the block have 1<=m<=a (since Q=a q+qprev with 0<qprev<q). Their distances equal m delta, because m delta<1/q<=1/3. They contribute (q delta)^(-2) sum_{m=1}^a m^(-4). The omitted infinite tail is O(a^-3), while (q delta)^(-2)<(a+2)^2, so replacing the finite sum by zeta(4) costs O(1).

For nonmultiples n<=Q/2, |n(x-p/q)|<1/(2q). If j is the residue np modulo q, j!=0, then ||nx|| >= (min(j,q-j)-1/2)/q. In each block rq<=n<(r+1)q, r>=1, these residues are distinct. The sum of inverse squared distances over these nonmultiples is at most 2 q^2 sum_{h>=1}(h-1/2)^(-2). Weighting by n^-2 <= (rq)^-2 and summing r bounds the contribution absolutely by a constant. For the remaining nonmultiples n>Q/2, the best-approximation property of q gives spacing at least delta and distance from 0 at least delta over q<=n<Q. Their unweighted sum of inverse squared distances is at most 2 zeta(2)/delta^2. Their weight is <=4/Q^2; using delta>1/(Q+q) gives another absolute constant. This proves the first claim. Since a < 1/(q delta) < a+2, the second follows. QED.

This improves the two-sided block comparison in Round 20 to an asymptotically exact constant with a uniform error. No assumptions about the distribution of x's continued fraction are needed for the lemma.

## 2. Exact growth for rational transforms of e

Let r=a/b>e, in lowest terms, b>=1, and x=1/(r-e). Use a for the rational numerator in this section, not a partial quotient. Let P_j/Q_j be the convergent of e just preceding the partial quotient 2j. Thus P_1=3,Q_1=1, with previous numerator and denominator 2,1. Euler's continued fraction implies:

* log Q_j = j log j+O(j),
* (Q_j^2 |e-P_j/Q_j|)^(-1)=2j+O(1),
* every other next partial quotient of e is 1.

Define g_j=gcd(b Q_j,a Q_j-b P_j). This divides b^2 by coprimality of P_j and Q_j and the determinant of the integral Mobius transformation matrix [[0,b],[-b,a]]. Let p'_j/q'_j be the reduced transformed fraction bQ_j/(aQ_j-bP_j), for j sufficiently large that the denominator is positive. Its denominator is (aQ_j-bP_j)/g_j. Direct subtraction gives

q'_j^2 |x-p'_j/q'_j| = (b^2/g_j^2) [(a-bP_j/Q_j)/(a-be)] Q_j^2 |e-P_j/Q_j|.

The expression tends to zero, so these are convergents of x by Legendre's theorem for all large j. If A_j is the next partial quotient at that convergent, then

A_j=2j g_j^2/b^2+O_r(1).

Indeed the reciprocal of the approximation coefficient differs from the next partial quotient by <2, and the extra factor (a-be)/(a-bP_j/Q_j) differs from 1 by O_r(|e-P_j/Q_j|). Also log q'_j=j log j+O_r(j).

All other sufficiently late convergents of x have bounded next partial quotients, with a bound depending on r. To see this, apply the inverse Mobius transformation to any such convergent. Its approximation coefficient changes by a factor between positive constants depending only on r, since the gcd of the unreduced transformed numerator and denominator divides b^2, and the rational approximants lie in a fixed neighborhood away from the pole. If the next digit at x is sufficiently large, Legendre's theorem makes its image a convergent of e, with next digit >1. Such a convergent is exactly one of P_j/Q_j. This contradicts being outside the displayed family. Finite initial convergents do not affect asymptotics.

The sequence g_j is periodic. Store (P_j,Q_j,P_prev,Q_prev,j) modulo b^2. The update on the first four components consists of the three invertible continued-fraction matrices for digits 2j,1,1. The final component increments by 1. This is a permutation of a finite set (invert by decrementing j and reversing the three matrices). Thus the orbit repeats from its initial state. The gcd g_j equals gcd(bQ_j,aQ_j-bP_j,b^2) and is determined by this state. Denote by M the period average of g_j^4; it is a strictly positive rational number. By grouping one period, or partial summation of the bounded partial sums of g_j^4-M,

sum_{j<=J} j^2 g_j^4 = M J^3/3+O_r(J^2).

Let J(X) be the number of transformed large-digit convergents with q'_j<=X, ignoring finitely many initial j. From the growth of q'_j (and eventual strict growth), J(X)~log X/log log X. The number of all convergents of x with denominators <=X is O(log X), by Fibonacci growth. Therefore

sum_{q_k<=X} a_{k+1}^2 = (4M/(3b^4)) J(X)^3+O_r(J(X)^2+log X).

The block lemma shows that S_x(X)=sum_{1<=n<=X}1/(n^2||nx||^2) differs from zeta(4) times this digit-square sum by O_r(J(X)^2+log X). Here the additive errors over complete blocks are bounded by O(sum(a_{k+1}+1)); the final partial block costs O_r(J(X)^2+1), by the upper bound from the lemma. Hence

S_x(X) ~ (4 zeta(4) M/(3 b^4)) (log X/log log X)^3.

This is a full asymptotic, not merely a two-sided order estimate.

## 3. Consequence for pi+e

Under pi+e=a/b, x=1/pi. The continuous function csc^2(pi t)-1/(pi^2 t^2) has a bounded extension at zero on [-1/2,1/2]. Thus the difference between sum_{n<=X}1/(n^2 sin^2 n) and pi^-2 S_x(X) is O(1). Using zeta(4)=pi^4/90 gives the exact conditional limit:

lim_{X->infinity} (log log X/log X)^3 sum_{n<=X}1/(n^2 sin^2 n)
= (2 pi^2/(135 b^4)) M.

In particular the normalized limit exists, is finite and positive, and after division by pi^2 it is rational. This provides multiple sufficient ways to refute the rationality hypothesis, but no such unconditional pointwise result about pi has been established here.

## 4. A complex-analytic consequence (and why it does not close the proof)

Write D(s)=sum_{n>=1} n^(-2-s)csc^2(n). The September 2026 irrationality-exponent theorem gives absolute convergence for Re(s)>0, by the same spacing argument for the generalized Flint Hills series. Uniform convergence on compact sub-half-planes gives holomorphy there.

If H holds, Section 3 gives S(e^t)~C t^3/(log t)^3, with C=2 pi^2 M/(135 b^4)>0. For real s>0, integration by parts for the discrete measure gives D(s)=s integral_0^infty S(e^t)e^(-st)dt, or integral_0^infty S(e^(u/s))e^(-u)du. The latter notation means the summatory function S evaluated at exp(u/s).

Divide by s^-3/(log(1/s))^3. On u>=sqrt(s), the upper bound from Section 3 and log(u/s)>=0.5 log(1/s) give domination by a constant times u^3 e^-u for small s. For each fixed u>0 the normalized integrand tends to C u^3 e^-u. The interval u<sqrt(s) contributes at most sqrt(s) S(exp(1/sqrt(s)))=O(s^-1), negligible after normalization. Dominated convergence yields

D(s) ~ 6 C/[s^3(log(1/s))^3] as s->0+.

This is incompatible with a meromorphic continuation across s=0: a pole of order <=2 is too small and one of order >=3 is too large. So meromorphic continuation at this single point would imply the desired irrationality. However such a continuation is not known here, and may not be true for pi.

I tried a Fourier/Lerch regularization. For 0<rho<1, use the geometric sum z/(1-z)^2=sum_{k>=1}k z^k with z=rho exp(2in), obtaining

D_rho(s)=-4 sum_{k>=1} k rho^k Li_{2+s}(exp(2ik)).

For Re(s)>0, the identity follows by absolute interchange, and D_rho(s)->D(s) as rho->1 by domination: |1-rho exp(2in)|^2=(1-rho)^2+4rho sin^2(n). For fixed rho the series is locally holomorphic at least for Re(s)>-1, using absolute polylog series. But the k-sum is not uniformly controlled as rho approaches 1; the bound by the sum of k rho^k grows like (1-rho)^-2. Meromorphic continuation cannot be inferred by taking the limit. Literature on Diophantine Dirichlet series and modular transformation laws does not provide the required pointwise continuation for this argument at 1/pi. This is a distinct analytic attempt, not a proof.

## 5. Sharp quantitative obstruction within the existing interpolation determinant estimates

Use the parameter notation of the conclusion section in OpenAI's 24 September 2026 pi exponent preprint. Suppose nu=2+epsilon, epsilon>0. Its sufficient parameter inequalities include 0<theta<A<B<1, B<1/C0, B<C0 theta, eta>0, and g=nu(A(1-eta)-theta)-(1-theta)>0. The two constraints on B imply B^2<theta. Put t=sqrt(theta) and u=1-t. Then A<t and

g < nu(t-t^2)-(1-t^2) = epsilon u-(1+epsilon)u^2 <= epsilon^2/[4(1+epsilon)].

The published total error bound includes the positive summand Lambda sum_i 1/w_i with Lambda=4 log 2 and w_i=ceil(log q_i). It therefore requires at least

w_min > 4 Lambda(1+epsilon)/epsilon^2.

Under H, Euler's continued fraction forces a uniform lower bound for every rational p/q (not just reduced ones): |pi-p/q| >= c_r log log q/(q^2 log q) for all sufficiently large q. Indeed e's convergent coefficients have reciprocal approximation coefficient <=2j+2=O(log Q/log log Q) at all large convergents; Legendre controls the nonconvergents. Rational reflection maps p/q to r-p/q with reduced denominator at most bq, and the displayed lower bound decreases eventually as a function of the denominator. Finite small denominators also obey the bound at sufficiently large q, after decreasing the constant. Hence any approximation at q_min satisfying the published small-error hypothesis with exponent 2+epsilon must have epsilon=O_r(log log q_min/log q_min). The maximum possible gap is then O_r((log w_min)^2/w_min^2), whereas the displayed error term alone is >=Lambda/w_min. These are incompatible for large w_min.

This proves that choosing a vanishing epsilon and reoptimizing the paper's existing parameter/error inequalities will not establish the needed logarithmic refinement from the H approximants. It is not a no-go theorem for modified determinants or new arithmetic denominator savings.

A further explicit dimension obstruction: g>0 implies A>(1+(nu-1)t^2)/nu, and B<t. Thus B/A <= nu/(2 sqrt(nu-1)), by maximizing nu t/(1+(nu-1)t^2) over t>0. So log(B/A) <= epsilon^2/(8(1+epsilon)). Moreover nu A>1 and eta < epsilon^2/[4(1+epsilon)]. In the construction's collision estimate L=eta^2(B/A)^m/(2(m+1)), the condition c L>2 (c=log(2)/4) forces m=Omega(epsilon^-2 log(1/epsilon)) as epsilon->0. Simply increasing dimension cannot remove the independent weight obstruction above.

## 6. Separate holonomy control

The Dimitrov proof described by Nir Elber (October 7, 2026) uses f(X)=cos(2 pi sqrt(1+4X)), whose n-th derivative at 0 is an integer polynomial b_n(pi) of degree <=n. The recurrence is b_{n+2}=-(4n+2)b_{n+1}-16 pi^2 b_n, b_0=1,b_1=0. Values decay at factorial scale since f is entire of order 1/2. Under H these become small integer polynomials in e after multiplying by b^n. Their degrees grow with n, and their smallness does not force them to be zero by transcendence of e. In fact the even-degree terms have leading coefficient (-16)^(n/2) as polynomials in pi. The method's rational-integrality conclusion does not transfer to Q(e). Use the shifted cosine cos(2 pi (sqrt(1+4X)-1)), equal to f at pi and satisfying the same recurrence with initial values 1,0 for any parameter in place of pi. Replacing that parameter by r-exp(z) produces compositions of exponentials that are not ordinary E-functions; the shifted cosine generically has a branch point at X=-1/4, which disappears at z=1 under H because sin(2pi)=0. One cannot transfer that analytic property coefficientwise via the E-value embedding. (The unshifted cosine is entire in X for every parameter and has no such branch point.) This approach lacks a new arithmetic growth theorem over Q(e).

## 7. Checks and reproducibility

controls.py uses exact integer recurrence and Euclidean continued fractions of rational brackets around 1/(a/b-e), with a stable common prefix, for rational control parameters. It computes the complete modular period for each chosen b, then compares exact digit-square sums at pre-large transformed convergent cutoffs with the predicted cubic coefficient. Ratios displayed as floats; the underlying calculations are exact. No computation about pi itself proves any infinite statement here. Output is in controls-output.txt.

Lean and Lake not on PATH; attempted native release and public mirror URLs, all failed DNS or timed out, see runtime.txt. Project archive pins Lean v4.33.1 and mathlib git rev 0df444a360eaa60ab8c11dca51a86af692955474 via lakefile.toml. No fresh kernel verification or axiom audit performed. No proof of the target is claimed.

## References consulted

* OpenAI, The irrationality exponent of pi is 2, 24 Sep 2026; especially build/sections/conclusion.tex and series.tex: https://github.com/openai/math/tree/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026
* T. Rivoal, On the convergence of Diophantine Dirichlet series (2012), DOI 10.1017/S0013091510001069. Abstract on Cambridge Core; continued-fraction series convergence. Not a claimed solution of our continuation target.
* Yuya Dan, Critical convergence and Hausdorff measures for generalized Flint Hills series, arXiv:2609.12338 (abstract).
* G. V. Chudnovsky, Irrationality exponents of logarithmic numbers: Values, quotients, and graded approximation, arXiv:2610.28079 (abstract).
* Nir Elber, The Irrationality of pi, https://dfoiler.github.io/posts/2026/10/pi-irrational/ (proof described there credited to Vesselin Dimitrov).
* Calegari, Dimitrov, Tang, Arithmetic holonomy bounds and effective Diophantine approximation, arXiv:2510.04156 (abstract).
