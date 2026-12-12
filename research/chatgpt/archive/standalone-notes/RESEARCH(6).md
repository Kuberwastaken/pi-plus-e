# Round 17 — relative algebraic closure and Stokes derivations

Status: no proof of `Irrational (Real.pi + Real.exp 1)`. No Lean kernel verification. These are mathematical deductions from the phase morphism, not a claim of novelty. The exact missing comparison property is identified below. Previous Round 16 notes were re-read in the mounted archive.

## 1. Input and notation

Fischler–Rivoal, *The ring of values of E-functions is not a field*, arXiv:2610.16603, Theorem 2.3 and Proposition 3.1, Remark 1: https://arxiv.org/abs/2610.16603. Write E for the E-value ring, K=Frac(E), k=Qbar. For each -pi/2 < theta < pi/2 there is a ring embedding Phi_theta from E into exponential polynomials with constant complex coefficients and algebraic phases. It extends to K as a field embedding into meromorphic functions, holomorphic at z=1, and satisfies Phi_theta(x)(1)=x. It fixes k and sends exp(b) to exp(b*z) for algebraic b.

Define F_V=k(exp(v):v in V), for any Q-vector subspace V of k. In particular F=F_k and F_Q=union_{m>=1} k(exp(1/m)).

## 2. Relative algebraic closure theorem

For every V, F_V is relatively algebraically closed in K. In particular

    K intersect (algebraic closure of k(e) in C) = union_{m>=1} k(e^(1/m)).

Proof. Suppose x in K is algebraic over F_V. Its algebraic equation uses finitely many exponents from V. The numerator and denominator of Phi_theta(x) also use finitely many algebraic phases. Take a Q-basis of the finite-dimensional span of all these phases, choosing its first s elements as a basis of the intersection of this span with V. Divide the basis elements by a common integer so all phases have integral coordinates. Denote the resulting basis by b_1,...,b_r. The functions T_i=exp(b_i*z) are algebraically independent over C: each distinct monomial has a distinct exponential phase, and distinct exponentials are linearly independent by a Vandermonde determinant on their derivatives. Thus Phi_theta(x) is a rational function in C(T_1,...,T_r), algebraic over k(T_1,...,T_s).

A base field is relatively algebraically closed in a purely transcendental extension, so this rational function is in C(T_1,...,T_s). It is also in k(T_1,...,T_s): normalize its coprime numerator and denominator (one fixed denominator coefficient is 1). Every automorphism of C over k maps the rational function to one of finitely many roots of its algebraic equation. Uniqueness of the normalized pair implies its finitely many coefficients each have finite orbit. Since k is algebraically closed and every transcendental complex number has infinite orbit under Aut(C/k) (extend it to a transcendence basis), the coefficients belong to k.

Evaluate at z=1. The denominator of this rational function does not vanish at 1 by Lindemann–Weierstrass (distinct algebraic exponents). Therefore x belongs to F_V. This proves the theorem.

For V=Q, F_Q is algebraic over k(e) (each e^(1/m) is a root of X^m-e), proving the equality claimed above. For V=k, every element of K algebraic over F belongs to F. Also all directional phase maps agree on F. Thus disagreement between two phase maps on a K-element certifies its transcendence over F.

Conditional consequence: if c=e+pi is algebraic, K intersect acl(k(pi)) = union_m k((c-pi)^(1/m)). For algebraic a, sqrt(pi-a) belongs to K iff a=c: if a=c it is i*sqrt(e); otherwise X^2-((c-a)-e) is Eisenstein at a simple zero of c-a-exp(z), as in Round 16. More generally the same ramification obstruction applies to algebraic functions of pi with branch points away from c and infinity. No independent membership of such a square root is known.

## 3. Stokes derivations: explicit algebraic independence

Put d_theta(x) = (d/dz)Phi_theta(x)|_{z=1}. Because evaluation of Phi_theta at 1 is the identity, this is a derivation K -> C (C is a K-module by ordinary multiplication). It fixes k and d_theta(exp(b))=b exp(b). In particular any difference d_theta-d_theta' vanishes on F.

For nonzero algebraic lambda in the open right half-plane let

    g_lambda(x) = sum_{n>=1} (lambda*x)^n/(n*n!).

This is an E-function: the exponential coefficients have exponential common-denominator bounds from lcm(1,...,n); x*g'_lambda = exp(lambda*x)-1 gives holonomy. Its two phases are 0 and lambda. To compute the Stokes jump, take the lateral Laplace integrals

    D_lambda^+(x), D_lambda^-(x) = integral e^(-x*s)/(lambda-s) ds

along rays near the ray through lambda, one bypassing the pole on the upper side relative to the oriented ray, the other below. They are the lateral sums of the formal series sum_{k>=0} k!/(lambda*x)^(k+1). Contour rotation away from the pole gives the large-sector asymptotic expansion; the phase-0 term is -gamma-log(lambda*x) plus a sector-dependent constant. In the overlap, the simple-pole residue gives

    D_lambda^+(x)-D_lambda^-(x)=2*pi*i*exp(-lambda*x).

Since g_lambda is entire and the sum of its two phase contributions does not change, the phase-0 contribution changes by -2*pi*i. Thus the exact jump for its numerical value is

    Phi_+(g_lambda(1))(z)-Phi_-(g_lambda(1))(z)
      = 2*pi*i*(exp(lambda*(z-1))-1).

Here + and - label the pole-bypass sides (the angular labels may have opposite signs). The sector crossing is at theta=-arg(lambda). This gives the exact derivation formula

    (d_+-d_-)(g_lambda(1)) = 2*pi*i*lambda.

If lambda_1,...,lambda_m have pairwise distinct arguments in (-pi/2,pi/2), choose each pair of directions close enough to isolate one crossing. There are no other crossings for the remaining g_lambda_j between those directions. The resulting derivations J_j vanish on F, and J_j(g_lambda_k(1))=0 for k!=j, 2*pi*i*lambda_j for k=j (up to the chosen orientation).

Hence g_lambda_1(1),...,g_lambda_m(1) are algebraically independent over F. Proof by contradiction: take a nonzero polynomial relation over F of minimal total degree. Some partial derivative is a nonzero polynomial of smaller degree, in characteristic zero. Apply the corresponding J_j to the relation. Its coefficients are annihilated and all other partials disappear. Since the diagonal factor is nonzero, this gives a lower-degree relation, contradiction.

This is a consequence of the phase morphism, not a claimed new special-value transcendence theorem. The jump calculation isolates pi as a derivation value, but its being in F is not impossible by this argument: derivations of transcendental extensions may take nonzero values in the base field. Under c=e+pi algebraic, the displayed jump formula still holds; it does not require pi to be fixed as a coefficient by Phi. Treating numerical coefficients as fixed is precisely the missing comparison.

## 4. Gaussian second-jet comparison: one sharply defined missing lemma

Let I_a=integral_0^1 exp(-a*t^2)dt for positive rational a. From Round 16, its phase image in direction 0 is

    Phi(I_a)(z)=A_a-B_a*exp(-a*z),
    A_a=sqrt(pi)/(2*sqrt(a)), B_a=exp(a)*(A_a-I_a).

This follows by splitting the full half-line Gaussian integral at t=1, and expanding the tail as a Laplace integral with its Borel singularity on the negative axis. The positive-real direction is nonsingular. In particular, if d=d_0,

    d(I_a)=a*(A_a-I_a),
    Phi(I_a)''(1)=-a^2*(A_a-I_a).

Thus sqrt(pi)=2*(I_1+d(I_1)), exactly. Assume c=e+pi is algebraic. Then A_a is algebraic over K, and d has a unique extension as a derivation into C to K(sqrt(pi)), by characteristic zero. Under this assumption d(pi)=-e, so d(A_a)=-e/(4*sqrt(a*pi)). Also d(I_a) is in that algebraic extension, so its second iterated derivative is defined. Therefore

    d^2(I_a)-Phi(I_a)''(1)=a*d(A_a)=-sqrt(a)*e/(4*sqrt(pi)) != 0.

A second-jet compatibility theorem on just I_1, whenever A_1 is algebraic over K, would rule out the hypothesis. It is NOT an automatic consequence of the ring morphism. Differentiating twice with respect to the image variable is not the same as iterating the induced derivation on numerical coefficients.

Algebraic toy countermodel to automatic compatibility: choose a complex u transcendental over k(e), c in k with c>e, and s=sqrt(c-e). On L_0=k(e,u), define an injective embedding T by T(e)=exp(z), T(u)=s+(u-s)*exp(-(z-1)), and fix k. Evaluation at 1 is the identity, so no nonzero polynomial in e,u can vanish identically under this map; rational functions extend and are regular at 1. T has the same formal properties of a ring/field embedding into exponential rational functions, and its coefficients lie in L_0(s). Extend d_T by algebraicity to s. Then d_T^2(u)-T(u)''(1)=d_T(s)=-e/(2*s), nonzero. Thus even coefficients lying in a finite algebraic extension and evaluation-at-1 identity do not enforce a flow/coaction. A proof of compatibility must exploit the actual E-function construction. This countermodel is not an example involving actual E-values.

## 5. Explicit exponentially accurate limit and quantitative gap

Let P_n=4*n*I_n^2. This belongs to E, satisfies 0<P_n<pi, and tends to pi. Its exact phase image is

    Phi(P_n)(z)=pi-8*n*A_n*B_n*exp(-n*z)+4*n*B_n^2*exp(-2*n*z).

The Gaussian bound 0<B_n<=1/(2*n) follows by comparing the integrand on [1,infinity) with t*exp(-n*t^2). Thus for Re z>=delta>0,

    |Phi(P_n)(z)-pi| <= 2*sqrt(pi)/sqrt(n)*exp(-n*delta) + exp(-2*n*delta)/n.

Every fixed-order derivative converges to zero locally uniformly on that half-plane (multiply the two terms by n^k and (2*n)^k respectively). At z=1, B_n~1/(2*n) follows by the substitution s=n(t^2-1) and dominated convergence. Hence

    pi-P_n ~ 2*sqrt(pi)*exp(-n)/sqrt(n).

Under c=e+pi algebraic, the E-values xi_n=P_n+e-c are nonzero, converge exponentially to zero, and satisfy

    Phi(xi_n)(z) -> exp(z)-e, locally uniformly in Re z>0,
    d(xi_n) -> e.

This is a concrete target for a quantitative comparison theorem, not a contradiction by itself. For instance an unconditional bound |4*n*I_n^2+e-c| >= C(c)*exp(-n) for all sufficiently large n, for each rational c and C(c)>0, would suffice, since the hypothetical error has an extra 1/sqrt(n) factor. No such bound established. Fixed-family E-value estimates do not automatically apply uniformly with a sharp constant as the argument n grows; the E-functions I_n(z)=I_1(n*z) vary with n. The limit comparison is not ordinary continuity, which already fails on rational approximations to e.

## 6. Literature and limitations

- Fischler–Rivoal, *Relations between values of arithmetic Gevrey series, and applications to values of the Gamma function*, arXiv:2301.13518: https://arxiv.org/abs/2301.13518. Their Theorem 1 identifies G-values with finite asymptotic limits of E-functions, while E/G separation and mixed lifting are conjectural. None of those statements establishes the needed second-jet compatibility.
- Fischler–Rivoal, *Rational approximations to values of E-functions*, arXiv:2312.12043: https://arxiv.org/abs/2312.12043. Fixed-function irrationality exponent results are not a sharp lower bound on the varying-argument family above.
- Fischler–Rivoal, *Effective algebraic independence of values of E-functions*, arXiv:1906.05589: https://arxiv.org/abs/1906.05589. This gives independent methods for E-value algebraic independence; priority for the Stokes-derivation proof has not been established.

Neither the field-relative-closure result nor the Stokes independence result resolves the mixed special-value comparison for pi. The most focused new research question is whether the actual phase morphism has the second-jet compatibility in Section 4 for this Gaussian element under the algebraicity of its zero-phase coefficient. The toy model establishes that the morphism axioms alone do not imply it. Do not assert the comparison, or an extension of Phi that fixes periods, as a theorem. Lean and Lake were not available on PATH; no proof has been kernel-checked.
