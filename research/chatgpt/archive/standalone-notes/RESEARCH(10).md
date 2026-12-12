# Round 22: arithmetic interpolation improvements and a finite-supply obstruction

**Status:** No proof of `Irrational (Real.pi + Real.exp 1)`. This note develops exact arithmetic divisibility and sharper analytic estimates for the interpolation determinant used in the September 24, 2026 preprint *The irrationality exponent of pi is 2*. It also bounds the number of admissible approximants under the rational-sum hypothesis. The new arguments are mathematical derivations, not Lean-verified theorems. `check.py` verifies finite arithmetic controls independently, including a Gaussian-rational jet matrix. Novelty has not been established.

## 1. Arithmetic input from Euler's recurrences

Write B_0=B_1=1, A_0=1,A_1=3 and

    U_(n+2)=(4n+6) U_(n+1)+U_n.

The approximants A_n/B_n converge to e. With C_k=(2k)!/k!, their explicit formulas are

    A_n = sum_(k=0)^n C_k binom(n+k,2k),
    B_n = (-1)^n sum_(k=0)^n (-1)^k C_k binom(n+k,2k).

These are the formulas already in the Euler-Padé part of the project. Equivalently the unsigned term is (n+k)!/(k!(n-k)!).

### Uniform congruence

For every integer M>=1 and n>=0,

    A_(n+2M) == A_n (mod M), B_(n+2M) == B_n (mod M).

Proof: it suffices to work modulo p^r | M. For k>=1, v_p(C_k)>=floor(log_p(2k)), since (k,2k] contains a multiple of p^j for every p^j<=2k. For a shift h divisible by p^r, Vandermonde's binomial identity expresses the difference of binom(n+h+k,2k) and binom(n+k,2k) as a sum over 1<=j<=2k with factor binom(h,j). The identity j binom(h,j)=h binom(h-1,j-1) gives v_p(binom(h,j))>=r-v_p(j) whenever the term is nonzero. Multiplication by C_k makes every difference divisible by p^r. Finite sums suffice at integer n and n+h. A shift 2M also preserves (-1)^n. Chinese remaindering proves the claim.

Consequently, if pi+e=a/b, use the raw approximants p_n/q_n=(a B_n-b A_n)/(b B_n). For any n0 with p_n0 nonzero, put D=|p_n0|. On the entire progression n=n0+2D^2 k we have p_n==p_n0 mod D^2. In particular D divides every p_n and p_n/D is a unit at every prime dividing D. No search or assertion about the actual rationality of pi+e is needed for this conditional arithmetic construction. The approximation quality along this sparse progression is not sufficient for the intended contradiction.

### Explicit 7-adic zero structure

Define F(x)=sum_(k>=0)(-1)^k C_k binom(x+k,2k) on Z_7. Each binomial polynomial is 7-integral on Z_7, by density of nonnegative integers; the series converges uniformly by v_7(C_k)>=floor(k/7). It is 1-Lipschitz by the preceding proof and F(n)=(-1)^n B_n.

Let F10 be the sum through k=10. Modulo 7 the only roots are 2 and 4 (only k<=3 need be checked); modulo 49 the only roots are 18 and 30 (k<=10 suffice). The exact derivative residues of F10 at 18 and 30 are 2 and 5 modulo 7.

For k>=11, v_7(C_k)>=floor(log_7(2k))+1: check k=11,12,13 directly; for k>=14, floor(k/7)>=floor(log_7(2k))+1 (check 14..48; for k>=49 this follows on intervals [7^j,7^(j+1)) or directly by growth). The binomial difference proof therefore makes the tail difference under a shift 7^r t divisible by 7^(r+1). The coefficients of F10 have denominator with 7-adic valuation at most 1, since its kth term is (-1)^k prod_(j=1-k)^k(x+j)/k!. At integer x, its derivative is 7-integral: for k>=7 each product derivative still contains a multiple of 7, as the original 2k consecutive factors contain at least two. For r>=2, Taylor expansion gives

    F(n+7^r t) == F(n)+7^r t F10'(n) (mod 7^(r+1)).

F10' modulo 7 is constant on each residue class modulo 49. Thus each of the two mod-49 roots has exactly one lift at every level, and there are exactly two roots alpha,beta in Z_7. For all n in either mod-7 root class,

    v_7(B_n)=v_7(n-alpha) or v_7(n-beta), respectively.

Outside these classes the valuation is zero. The polynomial product in each summand is invariant under x->-1-x; hence beta=-1-alpha. For every r>=1, the natural density of indices with v_7(B_n)>=r is exactly 2/7^r.

See `check-output.txt` for explicit residues through 7^40 and recurrence checks. Earlier literature already studies p-adic interpolation of these convergents; the exact novelty of this special computation is not established.

## 2. A confluent Vandermonde divisor in the arithmetic determinant

Use notation from the cited preprint. Columns are P=Y^h X^alpha with w0 h+w alpha<=H. Rows are (j,s,beta) with 0<=j<K and v0 s+w beta/theta<H. The truncated logs G_i(t) have fixed rational coefficients. Scale columns by prod q_i^alpha_i, rows by prod q_i^-beta_i, and clear denominators by the uniform integer D_H as in the published lower bound. Call the resulting integral Gaussian matrix A. Its entries are coefficients of

    D_H P(1+t, 2 i j p_1+q_1 G_1(t)+u_1, ..., 2 i j p_m+q_m G_m(t)+u_m).

Here P in the displayed expression is the same monomial with formal variables interpreted as scaled coordinates. Relabel so w_m=max w_i. Choose a positive common divisor D of the p_i and set c_i=2 i p_i/D. Let

    V=prod_(0<=i<j<K) D(j-i).

Let V_good be V with all rational prime powers at primes dividing the nonzero integer 2p_m/D removed. For each fixed (s,beta_1,...,beta_(m-1)), let L denote the number of allowed beta_m (0 through L-1); define E_H=sum_groups L^2. Every full-row square minor of A has determinant divisible in Z[i] by

    V_good^E_H.

Proof: define f_P(z) by extracting [t^s u_other^beta_other] from the displayed polynomial, with center coordinates z c_i and u_m=0. The denominator-clearing factor D_H makes f_P a polynomial over Z[i]. Replace the row for beta_m=r by the r-th Hasse derivative f_P^[r](jD). Its expansion in the original rows is a sum over kappa with |kappa|=r, weighted by c^kappa and binomial coefficients, with the row beta=(beta_other+kappa_other,kappa_m). Since w_m=max w_i, these rows obey the same cutoff. The coefficient of the original row is c_m^r; all other rows have smaller beta_m. The full row operation is triangular with diagonal product prod_rows c_m^beta_m.

For each group the new rows are the jets of f_P at z=jD of orders 0,...,L-1. Reduce f_P modulo the monic polynomial prod_j(z-jD)^L. Remainder coefficients remain integral and these jets are unchanged. The jet matrix on monomials of degrees 0,...,KL-1 is confluent Vandermonde, of determinant (up to sign) V^(L^2). One direct proof uses the monic Newton-Hermite basis prod_(i<j)(z-iD)^L (z-jD)^r, indexed in increasing (j,r); the jet evaluation matrix is triangular, and its diagonal product is exactly V^(L^2). Factoring these blocks from the transformed full-row matrix proves divisibility. At every good prime c_m is a unit, so the factor persists in the original determinant. At a bad rational prime p the same argument gives the possibly nontrivial lower valuation max(E_H v_p(V) - sum_rows beta_m v_p(2p_m/D),0).

The group sizes satisfy E_H=(2 sum_rows beta_m+M_H)/K, by summing 2r+1. The simplex centroid gives sum_rows beta_m/(M_H H) -> theta/((m+2)w_m). Thus the good-prime divisor improves the normalized arithmetic lower bound by

    G = 2 theta log(V_good) / (K (m+2) w_m).

Using Euler's congruence progression from section 1, all odd prime factors of D survive the good-prime filter. In particular this gives a genuine conditional gain of at least theta (K-1) log(D_odd)/((m+2)w_m), before other possible divisors. This does not assert that arbitrary scales can be met efficiently along the progression. The exact finite Gaussian-rational test in check.py uses a truncated log and a 27x27 full-row minor; divisibility by 343^13 passes. It is a synthetic control, not a pi approximation certificate.

### A necessary geometric bound, not an assumption

If full-row rank holds for arbitrarily large H, then w_m>=K theta w_min. Indeed take just the transformed rows for s=0 and beta_other=0. They are K times the number of allowed beta_m independent jets of a univariate polynomial of degree <=H/w_min. Comparing counts as H->infinity proves the bound. Therefore, using V<=(D K)^(K(K-1)/2),

    G <= log(D K)/((m+2)w_min).

For w_i=ceil(log q_i) and good pi approximants, log D<=w_min+log 5. The saving is therefore at most 1/(m+2)+(log(5K))/((m+2)w_min) for this divisor, even if no primes are discarded. This bound is about the particular divisor we constructed, not the full unknown arithmetic content of the minor.

## 3. A second arithmetic improvement: degree-greedy column selection

Assume the full-row-rank theorem holds at every sufficiently large sufficiently divisible degree for the fixed parameters. Sort columns by weight w0 h+w alpha, and choose a greedy column basis of the full row space at degree H. For each smaller divisible H'<=H, columns of weight <=H' have rank at least M_(H'): this is witnessed by restricting to the smaller jet matrix. Greedy basis therefore contains at least M_(H') columns of those weights. The asymptotic M_(H')/M_H~(H'/H)^(m+1) gives, by integrating the tail distribution (or discrete summation),

    limsup sum_selected (w0 h+w alpha)/(M_H H) <= (m+1)/(m+2).

The usual arithmetic denominator cost 1-bar b can consequently be replaced in the same bound by (m+1)/(m+2)-bar b, where bar b->theta m/(m+2). This argument gives a valid choice of minor. It does not claim minimal arithmetic cost among all minors.

## 4. Improve the analytic collision constant and optimize the combined estimates

Use the published entire test functions indexed by transverse multi-index a and column P, with rows at exact logarithmic periods j*2pi*i. Choose disk radius R>r0=2pi(K-1)+log2, R>=1. On |t|=1/2 the ratio |j*2pi*i+log(1+t)|/R is at most rho=r0/R<1. For a group of n rows with the same a, nonzero Taylor-coefficient determinant terms have distinct degrees. Instead of spending half the geometric decay to enforce distinctness, sum it exactly:

    sum_(ordered distinct d_1,...,d_n>=0) rho^(sum d_i)
      = n! rho^(n(n-1)/2) / prod_(j=1)^n (1-rho^j).

Proof: sort the degrees and use their nonnegative successive gaps after subtracting 0,1,...,n-1. The denominator product is bounded away from zero for fixed rho<1. The logarithm of the product of group factorials is O(M_H log M_H)=o(M_H H). Thus the collision coefficient can be taken as

    c=(1/2) log(R/r0),

with the same Cauchy disk cost R/w0+log(2R)/w_min. The actual total derivative order is at most sum_rows s, whose centroid limit divided by M_H H is 1/((m+2)v0). So the other holomorphic cost can be taken to be log2/((m+2)v0). These refinements are for the absolute-value Cauchy argument, not an assertion about all possible analytic bounds.

For each determinant expansion term let n_a count chosen transverse index a. Its saving combines approximation errors and collision:

    S_H=(nu sum_a n_a w a + c sum_a n_a^2)/(M_H H), sum_a n_a=M_H.

For every lambda in [0,1], with u=w a/H, completing the square gives

    nu u n + (c/H)n^2 >= nu lambda n - H nu^2/(4c) (lambda-u)_+^2.

Use the simplex Riemann sum and the published asymptotic for M_H. Since integral over the positive m-simplex of (lambda-sum x)_+^2 is 2 lambda^(m+2)/(m+2)!, this proves

    liminf S_H >= S(lambda)=nu lambda - nu^2 v0 lambda^(m+2)/(2c(m+2)K theta^m).

The unconstrained maximizer is lambda_*=(2cK theta^m/(nu v0))^(1/(m+1)); the constrained maximum is attained at min(1,lambda_*). Its value is at most nu lambda_*(m+1)/(m+2), with equality if lambda_*<=1. This is a valid combined estimate without the previous cutoff separating collision and approximation cases. It is not claimed optimal for the actual determinant.

For the original parameter choice v0=2K theta^m B^-m and B<sqrt(theta), and c=log2/4 as in the paper, the ideal margin before errors and before the two arithmetic improvements is bounded above by

    [(nu^2/(4(nu-1)))^m c^2/4]^(1/(m+2))-1.

Indeed lambda_*=(c B^m/nu)^(1/(m+1))<1. Put t=sqrt(theta) and optimize the bound nu(m+1)(c/nu)^(1/(m+1))t^(m/(m+1))/(m+2)-1-(nu-1)m t^2/(m+2) over t>0 by differentiation. The formula follows. Positive ideal margin requires m log(1+(nu-2)^2/(4(nu-1)))>log(4/c^2). Thus the quadratic gap is not just an artifact of the old cutoff.

## 5. A stronger optimization obstruction, including repeated approximations

This subsection bounds the **certifiable comparison margin using the specific estimates above**, not the actual determinant or every future improvement. We optimistically set the remaining arithmetic and translation errors to zero. We retain the degree-greedy cost, the new Vandermonde divisor (bounded by section 2), the Cauchy growth costs, and the combined saving S. The upper bound on that margin holds for arbitrary positive admissible w0,v0,theta in (0,1) and R as above, not merely the original B,C parameter family.

Let d be the number of distinct pairs (p_i,q_i) among m coordinates, with the published weights w_i=ceil(log q_i). Exact repetitions have equal weights and equal truncated logs. Change variables among each repeated group to one representative and the differences. Both polynomial and jet filtrations are preserved since weights agree. Restricting to rows with all difference derivatives zero, and columns with all difference exponents zero, leaves a d-dimensional full-row interpolation problem. Comparing row and column counts forces

    v0 >= K w0 theta^d.

This is a necessary condition from rank alone. It prevents repetition from being counted as free additional independent data.

Write k_m=(e log2 sqrt(m+2))^(-1/m)<1 and z=(nu-2)^2/(4(nu-1)). The margin of the optimistic comparison is bounded above by

    m/(m+2) [nu k_m theta^(1-d/(2m)) - (nu-1)theta - 1].      (A)

Proof: the surplus available from the degree-greedy bound and the Vandermonde factor together is at most 2/(m+2)+log(5K)/((m+2)w_min). The logarithmic term is paid for by log(2R)/w_min (for K>=2 use R>r0>=pi K, for K=1 use R>=1 and m>=1). Put l=lambda_* and u=l/theta^((m-d/2)/(m+1)). Since v0=2cK theta^m/(nu l^(m+1)), the necessary rank inequality gives

    R/w0 + log2/((m+2)v0)
      >= nu l^(m+1)/(2c) [R/theta^(m-d)+log2/((m+2)K theta^m)]
      >= nu e log2 u^(m+1)/sqrt(m+2).

The second line uses AM-GM, R/K >= e^(2c) log2 (because r0>=K log2), and e^c/c>=e. The analytic saving is at most nu(m+1)l/(m+2). Substituting into the comparison and maximizing Au-Bu^(m+1) over u>=0 gives (A) by elementary differentiation. This optimization allows even more parameters than the actual rank theorem, so an upper bound remains valid.

Because d<=m, theta^(1-d/(2m))<=sqrt(theta), completing the square bounds (A) above by

    m/(m+2) [(1+z) k_m^2-1].                                  (B)

For a positive margin one needs

    m log(1+z) > 2 log(e log2 sqrt(m+2)).                       (C)

In particular m=Omega((nu-2)^(-2)). The estimate with the actual average derivative cost retains this quadratic requirement. Concavity gives theta^p<=1-p+p theta for p=1-d/(2m). Applied to (A), the upper bound is linear in theta and its value at theta=1 is negative; positivity requires its value at theta=0 to be positive, hence

    d > 2m/(nu k_m) >= 2m/nu.                                 (D)

This establishes a specific dimensional obstruction even if we allow arbitrary repetitions and optimistically remove the other error terms. It does not prove that the true arithmetic divisor cannot be larger, that a different column selection cannot be better, or that a different analytic inequality cannot overcome it.

## 6. A finite-supply theorem under the rational-sum hypothesis

Assume pi+e=a/b. For every reduced P/Q, Q>=1, the continued fraction of e implies

    |pi-P/Q| >= C_b / [Q^2(1+log Q)]                           (E)

with C_b>0. Indeed the partial quotients of e are O(j+1), and log of the j-th convergent denominator is bounded below by a constant times j for large j. For q_j<=Q<q_(j+1), the best-approximation property and the usual convergent error estimate give ||Qe||>=||q_je||>1/(q_(j+1)+q_j). Since q_(j+1)<=O(j+1) q_j, division by Q gives the corresponding lower bound for |e-P/Q|. Adjust constants for small Q. Apply it to (aQ-bP)/(bQ), whose denominator before reduction is bQ; monotonicity of Q^2(1+log Q) handles unreduced fractions. This yields (E).

Let N_b(eps) count all integer pairs (p,q), q>=2, including unreduced pairs, satisfying |pi-p/q|<=q^(-2-eps), for 0<eps<1. Reduce p/q=P/Q and write q=kQ. From (E),

    k^(2+eps) exp(eps w) <= C_b^-1 (1+w), w=log Q.

Thus k=O_b(eps^-1/2), by maximizing (1+w) exp(-eps w), and w=O_b(eps^-1 log(1/eps)), by elementary exponential growth. On every dyadic block 2^j<=Q<2^(j+1), reduced fractions with |pi-P/Q|<=Q^-2 lie in an interval of length 2*2^(-2j), and are separated by more than 2^(-2j-2). There are at most 9. This proves

    N_b(eps) = O_b(eps^(-3/2) log(1/eps)) = o_b(eps^-2).       (F)

This is an unconditional implication of the rational-sum hypothesis, independent of the new determinant estimates. It applies also to unreduced approximants. By (C) and (D), the refined comparison would require Omega(eps^-2) distinct approximants, which is incompatible with (F) for all sufficiently small eps, conditional on the hypothesis. **This is a failure of that proof strategy, not a contradiction to the hypothesis.** A new method requiring substantially fewer distinct approximations could avoid this obstruction; our work does not establish that such a method exists.

### 6a. Exact asymptotic for the supply (sharpening (F))

One can determine the leading constant as well. This theorem is valid unconditionally for every number x=a/b-e (a,b coprime, b>0). In the application x=pi is conditional on the target hypothesis. Count all (p,q) with q>=2 and |x-p/q|<=q^(-2-eps), including nonreduced fractions. Let P_j/Q_j be Euler's convergent immediately before the digit 2j and g_j=gcd(a Q_j-b P_j,b Q_j), and let gbar be the mean of g_j over its period. Then, as eps decreases to zero,

    N_x(eps) ~ (2 sqrt(pi) gbar / b) [eps log(1/eps)]^(-3/2).   (G)

Here sqrt(pi) is the ordinary Gaussian integral constant, also for x different from pi. This asymptotic is not based on fitting. Proof:

1. Each transformed fraction p'_j/q'_j=(a Q_j-b P_j)/(b Q_j), reduced by g_j, has inverse approximation coefficient

       (q'_j^2 |x-p'_j/q'_j|)^(-1) = (g_j^2/b^2)(2j+O(1)).

   This follows from the exact continued-fraction error formula for e (the complete quotient is 2j+O(1) and the previous denominator ratio lies in [0,1]). Its denominator satisfies log q'_j=j log j+O_b(j), from the product of Euler's three-digit blocks. The bounded g_j is periodic: adjacent numerator and denominator convergents are primitive, so g_j divides b^2; its value is determined by the Euler recurrence state modulo b^2, whose update is invertible and periodic. This is also the mechanism of the previous round's Flint Hills asymptotic.

2. Every other reduced approximation has inverse approximation coefficient bounded by a constant depending on b. Otherwise the inverse transformation e=a/b-x would give a rational approximation to e with coefficient less than 1/3, hence a convergent by Legendre, and with next partial quotient not equal to 1 (convergents before a 1 have coefficient greater than 1/3). More explicitly, if the coefficient for x is less than 1/(4b^2), the transformed reduced coefficient for e is less than 1/4. Apart from finitely many initial convergents this must be one of the P_j/Q_j. Consequently the other pairs counted by N_x(eps) have bounded multiplier k=q/Q and log Q=O_b(1/eps); the same dyadic spacing estimate as above bounds their number by O_b(1/eps), negligible on the scale of (G).

3. At the selected reduced fraction let C_j=q'_j^2 |x-p'_j/q'_j|. The exact maximum allowed multiplier is

       L_j(eps)=[C_j^(-1) exp(-eps log q'_j)]^(1/(2+eps)).

   Thus, ignoring finitely many pairs with q=1, the count is sum_j floor L_j plus O_b(1/eps). Put s=eps log(1/eps). For t=sj in a compact subinterval of (0,infinity),

       sqrt(s) L_j(eps) = (sqrt(2) g_j/b) sqrt(t) exp(-t/2) + o(1),

   uniformly there. This follows by taking logarithms, using eps log q'_j -> t and eps log j -> 0. The floors change this scaled expression by at most sqrt(s).

4. Periodic Riemann sums therefore give the integral with g_j replaced by gbar. To control small t, L_j<=C_b sqrt(j) gives a bound O_b(delta^(3/2)) for the scaled sum over sj<=delta. For sj>=M>=1 and sufficiently small eps, log q'_j>=j log j/2 and log j>=log(1/eps)/2, so L_j<=C_b sqrt(j) exp(-sj/12). Hence the scaled tail tends uniformly to zero as M->infinity. Integrating yields

       sqrt(2) gbar/b * integral_0^infty sqrt(t) exp(-t/2) dt
         = 2 sqrt(pi) gbar/b.

This proves (G). In particular, the actual number of distinct input pairs under the hypothesis is even smaller than the coarse upper bound (F). No computational check of the value of pi is needed for this result.

## 7. What was not solved

The new arithmetic divisor supplies actual additional integrality, not another representation of the target. It is not sufficient. The combined optimization and supply bound show why simply improving constants, increasing dimension, or duplicating data does not finish with the retained proof estimates. A successful determinant approach must change the leading arithmetic cost or the analytic mechanism (for example by exploiting the periodicity of the integer exponential powers in a fundamentally different determinant estimate). I explored using narrow strips, expansions in Y-1 at exact periods, and independent period grids: the elementary expansions either lose the quadratic one-dimensional collision or do not control the full rank and cost together. No theorem is claimed for those proposals.

I also considered a modular-period and arithmetic-circuit route, but found no way to transfer a special recurrence for approximants into a contradiction with the logarithm of an algebraic number without invoking an unproved mixed transcendence theorem. No evidence of completion.

## 8. Verification and sources

Run `python check.py` with SymPy. Actual output is in `check-output.txt`. One intentionally tested synthetic case (K=4,H=10) is rank deficient; it is correctly excluded from the full-row-divisibility checks. Exact symbolic tests are not kernel verification. `runtime.txt` records the unavailable Lean runtime and DNS failure on the native release URL. The user's archive pins Lean v4.33.1 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474. No new Lean compilation or axiom audit was possible.

Sources consulted:
- OpenAI, *The irrationality exponent of pi is 2*, September 24, 2026, TeX source: https://github.com/openai/math/tree/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/build/sections — determinant.tex, conclusion.tex. Our derivations in sections 2–6 alter specified estimates in that framework; they are not claims made by that paper.
- Berndt, Kim, Zaharescu, p-adic analysis of convergents to e (2013); Pasol and Zaharescu, *Sondow's conjecture, convergents to e, and p-adic analytic functions* (2019). Relevant prior literature; no novelty claim for section 1.
- User's prior Round 2 Euler recurrence and exact error formula, Round 20–21 continued-fraction analysis and HANDOFF/SYNTHESIS. The exact irrationality theorem remains open.
