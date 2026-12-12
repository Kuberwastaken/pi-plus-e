# Round 24 — local Kummer fibers, arithmetic growth, and a stress test of the comparison route

Status: the exact theorem `Irrational (Real.pi + Real.exp 1)` remains open in the project. No Lean kernel check has been performed. This pass extends the local specialization mechanism of Round 23 in a mathematically explicit direction, and proves sharp obstructions to several attempted ways of extending it to nested exponentials. Neither an obstruction nor a sharper conditional restriction is a solution. No novelty claim is made for the local field or approximation lemmas.

## 1. A multivariable, arbitrary prime-power local degree theorem

This uses the same André–Beukers zero-transfer input as Round 23, not an assumed p-adic Lindemann–Weierstrass theorem. Let L be a number field with a chosen complex embedding and a place over an odd prime p, such that K=L_v is unramified over Q_p. Write A for the subring of complex E-values at 1 represented by E-functions over L whose Taylor series at 0 have p-adic radius strictly greater than 1. Round 23 constructs the ring map epsilon:A -> K by evaluating those series at 1 in K. In brief, complex zero implies p-adic zero for this class: dividing an E-function vanishing at 1 by z-1 gives an E-function; the André–Beukers differential-system regularity at nonzero algebraic points prevents a pole at 1 in the p-adic meromorphic continuation. We only use this direction of the zero-transfer theorem. Injectivity of epsilon is not assumed.

Choose beta_1,...,beta_s in L integral at v, whose residues in the residue field of K are linearly independent over F_p. Choose positive integers k_1,...,k_s and put

    alpha_i = p^(1-k_i) beta_i,
    x_i = exp(alpha_i),
    a_i = exp(p beta_i) = x_i^(p^k_i).

Here exp without subscript means the complex exponential. Since the p-adic exponential series of p beta_i z converges on a disk of radius greater than 1, a_i belongs to A. Define B=A[x_1,...,x_s], an integral finite A-algebra. Let d_i=p^k_i and u_i=epsilon(a_i)=exp_p(p beta_i).

**Theorem.** The fiber B tensor_A K, using epsilon as the A-algebra structure on K, is a field of degree D=prod_i d_i over K. For any nonzero c_i in L, the least degree of a monic polynomial over A that vanishes at sum_i c_i x_i is exactly D.

Proof:

1. For a tuple m_i in {0,...,p-1}, not all zero, u=prod_i u_i^m_i satisfies u=exp_p(p sum_i m_i beta_i) and v_p(u-1)=1. This follows from the independent residues and the p-adic exponential expansion, using p odd. Hence (T+1)^p-u is Eisenstein over K. In particular K(u^(1/p))/K has degree p, and is not Galois: if it contained every conjugate of a root, it would contain zeta_p, whose degree over the unramified K is p-1, not dividing p. This uses p odd, including p=3.

2. Set k=max k_i and F=K(zeta_(p^k)). The cyclotomic extension F/K is abelian, hence every intermediate field is Galois over K. Step 1 shows that none of the nontrivial products u can be a p-th power in F. Thus the classes of u_i are independent in F^*/F^*p. They are also freely independent with order p^k in F^*/F^*p^k: if prod_i u_i^m_i is a p^k-th power, then p divides each m_i. After dividing exponents by p, the resulting equality holds up to a p-th root of unity. That root of unity itself is a p^(k-1)-th power in F. Induction gives p^k divides each m_i. The induction uses that F contains all roots of unity of order dividing p^k.

3. Ordinary Kummer theory therefore gives

    [F(v_1,...,v_s):F] = prod_i p^k_i = D,
    v_i^(p^k_i) = u_i,

for any chosen roots v_i. Indeed, view v_i as p^k-th roots of u_i^(p^(k-k_i)); these classes generate a subgroup of order D in F^*/F^*p^k. Each conjugation v_i -> zeta_(d_i)^j_i v_i can occur independently. Since adjoining all v_i to K has degree at most D, extension of scalars to F implies it also has degree exactly D over K. Consequently K[T_1,...,T_s]/(T_i^d_i-u_i) is a field: its spanning monomials 0<=j_i<d_i have count D, and evaluation at the v_i surjects onto a field of degree D.

4. There is a surjection from this last K-algebra onto B tensor_A K. The target is nonzero: by lying-over, the finite integral extension A subset B has a prime above ker(epsilon). Its residue field embeds into an algebraic closure of K extending epsilon, giving a nonzero map B tensor_A K -> Kbar. Thus the surjection from a field is an isomorphism. This proves the exact fiber theorem. In particular, it does NOT assume a generic freeness or injectivity statement about A or epsilon.

5. The monomials in the v_i with exponents in the specified ranges form a basis over F as well. All D conjugates of sum_i c_i v_i under Gal(F(v_1,...,v_s)/F) are distinct, since equality of two such sums would give a linear relation among the v_i over F with at least one nonzero coefficient. The sum thus has degree D over F and over K. Any monic polynomial over A vanishing at sum_i c_i x_i specializes to a monic polynomial over K vanishing at this sum, and hence has degree at least D.

6. For the matching upper bound, take the product of T-sum_i c_i zeta_(d_i)^j_i x_i over all tuples j_i. As a formal polynomial in T and the x_i it is invariant under independent rotations x_i -> zeta_(d_i) x_i, so its coefficients involve only the powers x_i^d_i=a_i. The coefficients are in L[a_1,...,a_s] because the product is invariant under cyclotomic Galois conjugation (extend the base to L(zeta_(p^k)) first). It is monic of degree D and vanishes at the specified sum. QED.

Example: L=Q(i), p=3 mod 4, beta_1=1,beta_2=i. K is unramified of degree 2, with independent residues of 1,i. The least monic degree over A of e+exp(i) is p^2. If p=3, its degree-nine polynomial is

    (T^3-e^3-exp(3i))^3 - 27 e^3 exp(3i) T^3.

This is an explicit unconditional local arithmetic constraint on pure exponential E-values. Under H: pi+e=r rational, it implies the same local degree for r-pi+exp(i), but that is not a contradiction.

**A useful caution:** the theorem is about monic degree and the fiber, not degree over Frac(A). A relation with nonunit coefficients may have every coefficient vanish under epsilon. Claiming that epsilon is injective would, for general algebraic coefficients, have much stronger implications; a full p-adic Lindemann–Weierstrass theorem is not available (see Nesterenko and the cited background). The fiber proof deliberately avoids assuming it.

## 2. A simplified residue obstruction and its stronger norm version

Round 23 used a cube root of unity. The same proposed comparison can use only the sign -1, and does not require a cyclotomic field beyond Q(i).

Assume H with r=a/b. Take an odd prime p not dividing b, L=Q(i), and let K=L_v. Put v^p=exp_p(p), with any choice of the root. The first part of the theorem applies with beta=1, so [K(v):K]=p. All v are units. Complex Euler periodicity gives

    exp(i p e)= - exp(i p r).

The right hand side is in A and specializes to -exp_p(i p r), congruent to -1 modulo the maximal ideal. But exp_p(i p v) is well-defined and congruent to 1, independently of the branch v. Thus not even the residue can agree.

A norm-level comparison also fails: the norm of exp_p(i p v) from K(v) to K is 1, because the conjugates are exp_p(i p zeta_p^j v), and the sum of the arguments is zero. The norm of the specialization of the A-element exp(i p e) is instead (-exp_p(i p r))^p, congruent to -1. A theorem identifying these norms, rather than the pointwise values, would finish the proof. But no such theorem was established: the Kummer fiber controls algebraic operations on E-values, and the outer exponential is an infinite series at an element of the fiber. The complex identity alone provides no equality between the analytic outer exponential and the algebraic specialization.

A possible attempted fix by taking compatible rational roots encounters the same problem: under H, exp(i p e/m) carries a root of unity of increasing order as m varies. Such values may require increasing coefficient fields, and need not lie in the finite local field containing v. One cannot use divisibility of the additive group of Z_p to force away prime-to-p torsion without a legitimate comparison map into a fixed finite local field. This is not supplied by the E-value ring map.

## 3. A sharp adelic interpolation theorem: why arithmetic growth alone cannot close the comparison gap

The following elementary construction gives genuine counterexamples to zero-transfer if holonomicity is removed, even when all the other strict E-function arithmetic growth conditions are retained.

Let S be a finite set of primes, let kappa_p>0 for p in S, let x be any real number, and choose arbitrary y_p in Z_p. There exists an entire function

    f(z) = sum_(n>=0) a_n z^n/n!,   a_n in Z,

with f(1)=x over R, f(1)=y_p over Q_p, and p-adic radius at least p^kappa_p for each p in S. Its normalized coefficients satisfy

    limsup |a_n|^(1/n) <= C_S = prod_(p in S) p^(kappa_p + 1/(p-1)).

If the prescribed values are incompatible with a single rational number (so f cannot be a polynomial), equality holds, and the selected radii equal p^kappa_p exactly. In fact every unselected prime q then has radius exactly q^(-1/(q-1)).

Proof of existence. For each n define

    M_n = prod_(p in S) p^(ceil(kappa_p n)+v_p(n!)).

By CRT choose an integer m_n satisfying

    m_n == n! y_p mod p^(ceil(kappa_p n)+v_p(n!)) for all p in S,
    |m_n - n! x| <= M_n/2.

The residue on the right is meaningful because n! y_p is a p-adic integer; the nearest representative of the CRT progression provides the second condition. Set r_n=m_n/n!, a_0=m_0, a_n=m_n-n m_(n-1) for n>=1. Then the partial sum through n at z=1 is exactly r_n. Since log M_n=O(n) and log n! grows as n log n, r_n->x over R. At p in S, v_p(r_n-y_p)>=ceil(kappa_p n), so r_n->y_p there. The coefficient bound follows from

    |a_n| <= (M_n+n M_(n-1))/2,
    log M_n/n -> sum_(p in S) (kappa_p+1/(p-1)) log p,

using Legendre's factorial valuation formula. In particular f has finite exponential type and the strict E-function arithmetic growth bounds (integer normalized coefficients, exponentially bounded). Also v_p(a_n/n!)>=ceil(kappa_p(n-1)), proving the stated p-adic radii.

Proof of sharpness. For any nonpolynomial entire series of this form with a_n integral, let R_p be its p-adic Taylor radius. For each finite set of primes T, Cauchy–Hadamard and the factorial valuation formula imply

    log(limsup |a_n|^(1/n)) >= sum_(p in T) [log R_p + log p/(p-1)].

Indeed on the infinite subsequence a_n != 0, the positive integer |a_n| is at least prod_(p in T) p^v_p(a_n); take logarithms, divide by n, and use the liminf formula for each valuation. Each bracket is nonnegative, because a_n is integral. Apply this inequality to the constructed f with T=S. The lower and upper bounds coincide; increasing any selected radius or having a positive bracket at any unselected prime would contradict equality. This proves all claims.

Consequences:
* For S={p}, choose x=0, y_p=1. The function has strict E-growth and radius greater than 1 p-adically, but its complex zero at 1 does not transfer. By the actual E-function division theorem it cannot be D-finite over Q(z). Thus neither the growth hypotheses nor simultaneous analytic convergence alone give zero-transfer.
* For a nonpolynomial series with exponential integer-normalized growth, the set of primes with R_p>=1 necessarily has finite sum of log(p)/(p-1), by the inequality above. A single representation with p-adic radius >=1 at every prime is impossible unless polynomial. This does not rule out different representations at different primes.
* The construction makes the independence of local values exact; no probabilistic argument about irrationality is involved. In particular it explains why truncation + product formula arguments must use a genuinely special differential or geometric property, not just bounds on coefficients.

`check.py` constructs an explicit x=0, y_3=1, y_5=2 example with kappa_3=kappa_5=1, and verifies the CRT and valuation inequalities through n=2000. The proof above, not the finite check, proves the infinite theorem.

## 4. D-finite mixed-class comparison also fails without the E hypothesis

There is a very small counterexample when entire E-functions are replaced by G-functions analytic on a disk larger than the unit disk:

    g(z)=sqrt(1-9z/25)-4/5,

with the square root branch fixed by its value 1 at z=0. The rational binomial series is an algebraic G-function. Its complex Taylor radius is 25/9>1, and its 3-adic radius is at least 9>1 (binomial coefficients of 1/2 are 3-integral, so the nth Taylor term has valuation at least 2n). At z=1 its complex value is 0. Its 3-adic value is -8/5: the square root is the unique root of X^2=16/25 that reduces to 1 modulo 3, namely -4/5. The complex branch is +4/5. Thus ordinary mixed E/G comparison at an algebraic point fails even for a simple algebraic function. This does not show that a theorem restricted to entire D-finite functions or to special logarithms is impossible; it shows why local analytic branches and the E hypotheses matter. Thirty finite exact residue checks are included.

## 5. The specific nested-exponential route: the inner convergence obstruction is unavoidable

Consider the normalized entire function

    F_lambda(z)=exp(lambda(exp(z)-1))
               =sum_(n>=0) T_n(lambda) z^n/n!,

where T_n(X)=sum_(j=0)^n S(n,j) X^j are Touchard polynomials. For lambda in a p-adic coefficient field with v_p(lambda)>0, n>=1, S(n,1)=1 and all the other terms have strictly larger valuation. Hence

    v_p(T_n(lambda))=v_p(lambda) for every n>=1,
    R_p(F_lambda)=p^(-1/(p-1)).

No fixed choice of lambda arbitrarily divisible by p improves the radius past the inner exponential radius. This remains true over ramified coefficient fields with the normalized valuation. Rescaling z by an algebraic c changes radius by |c|_p^-1, but the point z=1/c needed to recover e is still outside the radius. Exact finite Touchard valuation checks for five primes and three valuations are included.

This closes a potential elementary escape from Round 23: taking the outer coefficient p-adically tiny does not make the original Taylor series evaluable at 1. The fiber w^p=exp_p(pz) supplies local branches near 1, not a Taylor branch of exp(z) on a disk containing 1. The Kummer theorem of Section 1 makes this distinction algebraically precise, but does not prove a comparison for exp(lambda w) on the cover.

## 6. Other routes investigated and next work

* Reviewed the November 2026 claims about units of E-value rings (aiXiv:2611.03188, hexagonmath:2611.01208v1) only at the level of available abstract/metadata. No independent proof audit, and no use of the claim as a theorem. Even the full unit characterization does not imply 1/pi is an E-value when pi is an E-value. Round 16/17 already establish a stronger relative algebraic closure constraint relevant to H, so do not treat this as a new solution.
* Huber–Wüstholz's 1-period theorem covers algebraic integrands on algebraic curves. If H then e is a 1-period, but exp(1) has an exponential integrand, and that theorem supplies no separation of 1-periods from such E-values. The 2025 effective 1-period algorithm has the same scope.
* Attempted to adapt the September determinant proof to nearly equal denominator weights by replacing X_i with X_i-X_1, so the approximate log curve is near the diagonal. The change can make the approximation smallness visible columnwise, but full-rank minors need not preserve the arithmetic denominator advantage; and high-order perturbations in the log jets are necessary to recover transverse rank. If one uses all columns of an equal-degree square system, linear combinations of X_i annihilating both the center vector and the common low-order log jets yield powers with high jet vanishing, so an unconstrained rank assumption is unjustified. No new determinant comparison was established. Do not claim a universal obstruction to all such methods.
* The stronger norm comparison of Section 2 is a concrete but still unproved bridge. A genuinely new theorem would have to involve analytic exponentiation of elements in the local Kummer fiber, beyond finite algebraic operations and beyond coefficient/radius bounds. One possibility to investigate is a specific geometric or differential comparison for the exponential connection on the algebraic cover w^p=exp_p(pz); it would need to avoid the counterexamples of Sections 3–4 and the Taylor obstruction of Section 5. No proof of that bridge is claimed.

I did not rerun finite rationality-exclusion computations for pi+e, and did not treat the above as a resolution. Independent subagent execution and Lean/Lake were unavailable in the current runtime. The supplied project pins Lean v4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. No new kernel proof or axiom audit.

Sources consulted (the local and CRT proofs in this note are supplied explicitly):
- F. Beukers, A refined version of the Siegel–Shidlovskii theorem (2006), https://annals.math.princeton.edu/2006/163-1/p08
- Fischler–Rivoal, Values of E-functions are not Liouville numbers (2024), https://doi.org/10.5802/jep.249
- Fischler–Rivoal, Relations between values of arithmetic Gevrey series, https://arxiv.org/abs/2301.13518
- Fischler–Rivoal, The ring of values of E-functions is not a field, https://arxiv.org/abs/2610.16603
- Nesterenko, Algebraic independence of p-adic numbers (2008), https://doi.org/10.1070/IM2008v072n03ABEH002411 ; see also the discussion of the unavailable full p-adic Lindemann–Weierstrass theorem, https://math.tsukuba.ac.jp/~akiyama/ant/Sympo/dioph06_abst/Nesterenko.pdf
- Huber–Wüstholz, Transcendence and linear relations of 1-periods, https://arxiv.org/abs/1805.10104 ; Sertöz–Ouaknine–Worrell, Computing transcendence and linear relations of 1-periods, https://arxiv.org/abs/2505.20397
- Previous Round 16, 17, 21–23 notes and Claude's HANDOFF v12 / SYNTHESIS, which already document the relative algebraic closure and mixed lifting gaps.
