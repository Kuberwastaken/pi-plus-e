# Round 18 — Gaussian division audit and p-adic specialization of E-values

**Status:** No proof of `Irrational (Real.pi + Real.exp 1)`. None of the results in this note has been checked by Lean. Sections 1–5 give mathematical arguments using published results; the finite computations check rational identities and congruences only. No novelty claim is made.

## 1. Close the exact Gaussian division proposal from Round 17/18

For positive real x, let

    I(x) = integral_0^1 exp(-xt²) dt,
    T(x) = integral_1^infty exp(-xt²) dt,
    F(x) = exp(x) I(x), D(x) = exp(x) T(x).

Then 4x(F+D)^2 = pi exp(2x). With r rational the expression proposed for arithmetic division was

    M_r(x) = 4x(F+D)^2 + exp(3x) - r exp(2x)
           = (pi-r) exp(2x) + exp(3x).

The algebraic Borel kernel identity from the previous turn is correct. In fact write f(s)=1/(2 sqrt(1+s)). Substitution t=sqrt(1+s) in D gives D=Laplace(f). By convolution,

    (f*f)(s) = (1/2) arcsin(s/(s+2)).

To see this, center the integration variable u at s/2: (1+u)(1+s-u)=(1+s/2)^2-(u-s/2)^2. Differentiate the convolution to get

    (f*f)'(s) = 1/(2(s+2)sqrt(1+s)).

Since (f*f)(0)=0, integration by parts gives

    xD(x)^2 = (1/2) integral_0^infty exp(-xs)/((s+2)sqrt(1+s)) ds.

The kernel is algebraic, analytic at 0, and has rational Taylor coefficients; its Laplace asymptotic expansion is an arithmetic Gevrey series (the factor (s+2)^(-1) and the binomial coefficients have exponentially bounded denominators). The script checks 81 exact coefficients of the convolution identity.

**But the whole expression M_r is not a mixed function in the sense of Fischler–Rivoal 2024.** Their definition is the sum of an E-function and an Э-function in the inverse variable, Borel-summed on a large sector. It is not a ring closed under the products in the proposed M_r construction. The failure is stronger than the lack of a closure theorem:

Lemma. If an analytic realization of a mixed function extends to an entire function H of exponential type, then H is an E-function.

Proof. Write H=E_0+S on the summation sector, with E_0 an E-function and S the sum of an arithmetic Gevrey power series in 1/z. By its asymptotic expansion, S tends to its algebraic constant coefficient on every smaller closed sector. The entire function H-E_0 has exponential type (order at most 1), and is bounded on a sector of angle strictly greater than pi. The complementary wedge has angle strictly less than pi. Phragmén–Lindelöf there shows H-E_0 is bounded on the wedge as well: the growth order 1 is strictly below pi divided by the wedge angle. Liouville gives a constant, necessarily the algebraic constant coefficient. Hence H is an E-function. QED.

Now M_r(0)=pi-r+1 is transcendental, whereas an E-function has algebraic Taylor coefficients. Since M_r is entire of exponential type, the lemma excludes mixed membership for every rational r, whether or not M_r(1)=0. Therefore Conjecture 3 of Fischler–Rivoal cannot be applied to this M_r, even conditionally.

Under H: pi+e=r, M_r/(x-1) has a removable singularity at 1 and its value at 0 is -(pi-r+1), also transcendental. Its minimal rational-coefficient scalar differential operator is the conjugate of (d/dx-2)(d/dx-3) by multiplication by (x-1): it has the two solutions exp(2x)/(x-1) and exp(3x)/(x-1). Minimality follows from the independence of these exponentials over C(x); an order-one operator would force their ratio exp(x) to be rational after separation of the two phases. Both solutions have a genuine pole at 1. André's theorem excludes this operator as the minimal annihilator of an E-function. The intended contradiction was sound *if* arithmetic division could be justified; the premise needed for that justification is false. This does not rule out other mixed expressions.

## 2. Transfer of zeros for p-adically overconvergent E-functions

For prime p, define the ring A_p of real numbers f_C(1), where f is a strict E-function with rational Taylor coefficients whose Taylor series at 0 has p-adic convergence radius strictly greater than 1. Products and sums preserve these conditions.

**Transfer lemma.** For such f, if f_C(1)=0 then f_p(1)=0.

Proof. By the André–Beukers division theorem, h(z)=f(z)/(z-1) is an E-function. Its Taylor coefficients at zero are rational (formal division by z-1). By André's singularity theorem, equivalently Theorem 4.1 of Adamczewski–Faverjon (2026), h admits a scalar linear differential equation over the algebraic numbers with 1 an ordinary point. Embed its coefficient field into C_p; write the equation in monic form near 1, of order m. If h is identically zero the claim is trivial.

The Taylor series for h agrees with f_p(z)/(z-1) on |z|_p<1. Substitution of the quotient in the differential equation, clearing its rational coefficients and all powers of z-1, gives an analytic identity on the entire open disc of convergence of f_p (the Taylor coefficients vanish because they vanish formally at 0). Therefore near z=1, the quotient is a meromorphic solution of the monic equation. If f_p(1) were nonzero, the quotient would have a simple pole. Its m-th derivative has pole order m+1 with nonzero leading coefficient, while all lower derivatives multiplied by analytic coefficients have strictly smaller pole order. This is impossible. QED.

**Consequence.** Evaluation defines a well-defined unital ring homomorphism

    eps_p : A_p -> Q_p,   f_C(1) -> f_p(1).

For two representations subtract the functions and use the lemma; addition and multiplication follow from their convergent series. Rational constants are fixed. All polynomial relations with rational coefficients therefore transfer. This is a ring map, not a claimed injective map or map on its fraction field. The converse transfer of zeros has not been established.

## 3. Exact least monic degrees and the exponential subring

Set d_p=p for odd p and d_2=4. Both exp(d_p z) and exp(-d_p z) are rational-coefficient E-functions of p-adic radius >1. Thus e^d_p and e^(-d_p) belong to A_p. Write u_p=exp_p(d_p)=eps_p(e^d_p).

For odd p, v_p(n!) <= (n-1)/(p-1) for n>=1, so for n>=2 the terms p^n/n! have valuation >=2. Hence u_p=1+p modulo p². For p=2, terms 4^n/n! with n>=3 have valuation >=4; thus u_2=13 modulo 16, and 5 modulo 8.

**Irreducibility.** X^d_p-u_p is irreducible over Q_p. For odd p substitute X=Y+1: the constant 1-u_p has valuation 1, the intermediate binomial coefficients are divisible by p, and the leading coefficient is 1. Eisenstein applies. For p=2, u_2 is not a square (odd unit squares are 1 mod 8), so there is no root. A factorization into two monic quadratics would have form (X²+aX+b)(X²-aX+c), giving a(c-b)=0 and b+c-a²=0. If a=0, c=-b, hence b²=u_2. If c=b, b²=-u_2. Both are impossible because u_2 and -u_2 have residues 5 and 3 mod 8. A square root of a unit would itself be a unit. This excludes every factorization.

**Theorem.** The least degree of a monic polynomial over A_p having e as a root is d_p.

The polynomial X^d_p-e^d_p gives the upper bound. For any monic P in A_p[X] with P(e)=0, its resultant with X^d_p-e^d_p is zero, since the polynomials have a common complex root. Apply eps_p to this determinant identity. The specialized P is still monic of the same degree and has a common root with the irreducible X^d_p-u_p. Therefore its degree is >=d_p. QED.

In particular e is not in A_p for any prime. Under H: pi+e=r rational, substitution e=r-pi (and multiplication by a sign to preserve monicity) gives the same least monic degree d_p for pi. This excludes pi from A_p under H without any bound on the numerator or denominator of r. It does NOT establish that pi belongs to A_p or that H is false.

### Sharper intersection theorem

Using Mahler's p-adic single-exponential transcendence theorem and Fischler–Rivoal's 2026 phase embedding, one obtains

    A_p intersect Q(e) = Q[e^d_p, e^(-d_p)].

Proof. Let R=P/Q be a rational function with coprime rational polynomial numerator and denominator, Q nonzero. Suppose R(e) in A_p. Apply eps_p to the vanishing resultant of X^d-e^d and P(X)-R(e)Q(X), where d=d_p. There is a root v of X^d-u_p satisfying P(v)=eps_p(R(e))Q(v). Mahler (1933) implies u_p is transcendental over Q, since d is nonzero algebraic and lies strictly in the p-adic exponential domain. Thus v is transcendental over Q and Q(v) is nonzero.

Use the rational-function-field decomposition

    R(X)=sum_{j=0}^{d-1} X^j R_j(X^d),   R_j in Q(X).

It exists uniquely because Q(X)/Q(X^d) has degree d with basis 1,X,...,X^(d-1). Evaluation at v is defined since u_p is transcendental. Since v has degree d over Q_p by the irreducibility proved above, and R(v) belongs to Q_p, the coefficients R_j(u_p) vanish for j>0. Transcendence of u_p gives R_j=0 identically for j>0. Thus R lies in Q(X^d).

It remains to exclude denominators other than monomials. R(e) belongs to the ring E of E-values, so Proposition 3.1 of Fischler–Rivoal 2026 gives an entire exponential polynomial Phi(R(e)), with

    Q(exp z) Phi(R(e))(z) = P(exp z).

If Q has a nonzero complex root a, take z with exp z=a. Then coprimeness implies P(a) != 0, contradiction. Thus Q is a nonzero constant times a monomial, and R is Laurent polynomial. Intersecting Q(X^d) with Q[X,X^-1] gives Q[X^d,X^-d] (e.g. by the above basis decomposition, or invariance under X -> zeta X for all d-th roots of unity). The reverse inclusion follows from exp(±d z) and the ring property. QED.

Corollary: if a number in Q(e) belongs to A_p for infinitely many distinct primes, it is rational. Indeed its fixed finite Laurent exponent support would have to be divisible by arbitrarily large primes. This is not a proof that pi has that property.

## 4. A Machin formula over the reals and every p-adic completion

This generalizes the earlier Round 9 example at p=3. It produces an explicit, rational-coefficient G-function G_p that converges at 1 in both completions, evaluates to pi over R and 0 over Q_p.

Put d=d_p, M=d²+1, t=d/M. Define alpha=arctan(t) in (0,pi/4). Let k be the least integer with k alpha>pi and (a+ib)=(M+id)^k. No equality k alpha=pi can occur: otherwise (M+id)/(M-id) is a root of unity in Q(i), hence one of 1,-1,i,-i, none possible for 0<t<1. Thus pi<k alpha<pi+alpha. In particular a,b<0, and beta=b/a=tan(k alpha) lies strictly between 0 and t. This is also the first k for which both integer coordinates are negative, so the selection of k uses exact integer arithmetic.

Since a=M^k mod p is a unit and b is divisible by d, beta has p-adic valuation at least v_p(d). Define

    G_p(z)=k arctan(tz)-arctan(beta z).

Its rational Taylor series has real radius >1 and p-adic radius >1. (The derivative is rational and the Taylor coefficients have exponentially bounded common denominators, so this is indeed a G-function.) The real arctangent branch identity gives G_p(1)=pi. Over Q_p(i), use the logarithm series on the 1-units (for p=2 our arguments are divisible by 4):

    arctan_p(s)=(1/(2i)) log_p((1+is)/(1-is)).

Because ((1+it)/(1-it))^k=(1+i beta)/(1-i beta), logarithm additivity gives G_{p,p-adic}(1)=0. The coefficients and hence the value itself lie in Q_p; adjoining i is only a proof convenience.

For every rational r, define the mixed E/G expression

    Z_{p,r}(z)=exp(d_p z)-(r-G_p(z))^d_p.

Under H it vanishes at z=1 over R. Its p-adic evaluation is u_p-r^d_p !=0, by the irreducibility theorem (or directly by the power-residue obstruction). This is true regardless of v_p(r). This does not contradict Section 2: G_p is not an E-function, and no legitimate zero-transfer theorem for this mixed class has been established. Its nonzero logarithmic monodromy is one way to see that G_p is not entire.

The underlying functions G_p(z) and exp(d_p z) are algebraically independent over C(z). A loop around one of G_p's logarithmic branch points, not shared with the other arctangent, translates G_p by a fixed nonzero constant while fixing exp(d_p z) and z. A nonzero polynomial relation would therefore give a polynomial with infinitely many roots, on taking arbitrarily many such loops at a regular point. Its coefficients must vanish identically, contradicting transcendence of exp(d_p z) over C(z). Functional independence therefore does not by itself solve the specialization question.

A precise missing bridge: under H, show that the G-value pi admits a rational-coefficient E-function representation of p-adic radius >1 for at least one p, or establish the specific zero-transfer result for Z_{p,r}. No general E/G comparison is being assumed. The H-provided E-representation r-exp(z) does NOT overconverge at any p. An unconditional construction of such an E-representation of pi would itself be a major result and is not being claimed.

## 5. Why enlarging the Gaussian and exponential-integral families does not supply the missing relation by itself

For distinct positive algebraic a_j and distinct nonzero algebraic lambda_k (the two parameter sets can overlap after sign change), let

    I_a(z)=integral_0^1 exp(-azt²)dt,
    g_lambda(z)=sum_{n>=1} (lambda z)^n/(n n!).

Both are E-functions; their Taylor coefficients meet the exponential height and denominator conditions (the lcm of integers up to n grows at most exponentially). Their first-order equations are 2z I_a'+I_a=exp(-az), and z g_lambda'=exp(lambda z)-1.

The combined finite family of values I_a(1), g_lambda(1) is algebraically independent over the field F_exp=Qbar(exp(alpha): alpha algebraic). Here is a derivation from the classical Kolchin–Ostrowski and Siegel–Shidlovskii theorems; no novelty claim.

Choose a rational basis beta_i of the finite phase span, rescaling by a common integer denominator so all phases are integer combinations of beta_i. Include any finite set of extra exponential phases being used in coefficients of a candidate relation. Put w=sqrt(z) and T_i=exp(beta_i w²). These T_i are algebraically independent over C(w): a finite polynomial relation, after clearing rational denominators, is a finite combination of exponentials with distinct quadratic phases, impossible by asymptotic dominance along a generic ray. Work in the differential field L=C(w,T_i) and its meromorphic extension generated by the primitives

    J_a(w)=w I_a(w²),    J_a'(w)=exp(-aw²),
    H_lambda(w)=g_lambda(w²),    H_lambda'(w)=2(exp(lambda w²)-1)/w.

The constants are C. By Kolchin–Ostrowski, an algebraic dependence would give a nontrivial C-linear combination of these primitives in L, hence an antiderivative R in L of a nontrivial linear combination of the displayed derivatives. Expand R in an iterated Laurent series in the independent variables T_i over C(w). The derivation acts termwise and preserves monomial multi-indices since T_i'=2beta_i w T_i. For each nonzero phase mu the rational function coefficient r(w) must satisfy

    r'(w)+2mu w r(w)=c+2d/w,

where c is the coefficient of the Gaussian primitive at phase mu=-a, and d that of the exponential-integral primitive at phase mu=lambda, taking missing coefficients as zero. No rational solution exists when (c,d) != (0,0): a finite pole away from 0 would yield an unmatched pole of one higher order from r'; a pole at 0 likewise produces order at least two and cannot be canceled by w r or the at-most-simple RHS pole. Thus r is a polynomial, forcing d=0. Its leading term in 2mu w r, if nonzero, has positive degree and cannot be canceled by r' or constant c. Hence r=c=d=0. Since each family has distinct nonzero phases, all primitive coefficients vanish, contradiction.

This proves algebraic independence of the primitives, hence of I_a(z), g_lambda(z) over C(z, exp(beta_i z)) (the w-factor is algebraic). Over Qbar(z), the independent exponentials and these functions belong to a finite E-function system with only 0 a possible finite singularity; include 1 and any needed exponentials of integer combinations, which do not change transcendence degree. Siegel–Shidlovskii at 1 gives the asserted independence of their values over the finitely generated exponential field, and then over F_exp by arbitrariness of that finite set.

Under H, the Gaussian tail values are obtained from these independent E-values by adjoining sqrt(r-e) and using T_a(1)=sqrt(r-e)/(2 sqrt(a))-I_a(1). The prior phase embedding and Eisenstein at a simple zero of r-exp(z) show that sqrt(r-e) has degree two over Frac(E), and hence also over the smaller E-value field generated by these values. Thus these known algebraic independence facts and the quadratic Gaussian normalization remain compatible with H. Merely adding more such E-values or more Gaussian tails provides no contradiction via these facts alone. New arithmetic comparison involving the connection constants would still be needed.

## 6. Verification and exact scope

Files: check.py, check-output.txt, runtime.txt. Run `python check.py` with Python 3 and SymPy (prime enumeration only). The calculations use integer and Fraction arithmetic. It completed:

- 130 residue identities for primes <=101, five moduli p^2,p^4,p^8,p^16,p^32;
- 26 power-residue obstructions;
- 81 Borel convolution coefficient identities.

Tail justification: for p-divisible t, arctan term n has valuation >=2n+1-v_p(2n+1)>=n+1; terms n>=m vanish mod p^m. For exp(d_p), terms n>=2m have valuation >=m by Legendre's formula. Thus these checks are exact truncation checks at the stated modulus, not floating-point estimates. They support finite instances of Sections 1,3,4; the infinite statements follow from the arguments above and the cited theorems, not from these tests.

Lean environment: the supplied archive `pi-plus-e (10).tar.gz` specifies `leanprover/lean4:v4.33.1` in lean-toolchain and mathlib rev `0df444a360eaa60ab8c11dca51a86af692955474` in lakefile.toml. Neither lean nor lake is on PATH in this runtime. Native download probes, including the pinned version from releases.lean-lang.org, and GitHub/SourceForge/online Lean host probes failed DNS. No supported proof checker was obtained. No new Lean proof, build output, or axiom audit exists in this round. The external theorems used here are not formalized by this work. No separate subagents were run, no public posts and no spending.

## 7. Sources and dependency audit (mathematical, not a Lean audit)

- Fischler & Rivoal, *Relations between values of arithmetic Gevrey series, and applications to values of the Gamma function*, arXiv:2301.13518, published 2024. Definition 1, Lemma 1, Conjecture 3, Theorem A and the warning after Theorem 4. https://arxiv.org/abs/2301.13518 . Its mixed-function conjecture is not used as a theorem here.
- Fischler & Rivoal, *The ring of values of E-functions is not a field*, arXiv:2610.16603, 12 October 2026. Proposition 3.1, Remark 1. https://arxiv.org/abs/2610.16603 . Used in the Laurent polynomial conclusion and the Gaussian field restriction, not a proof of separation of E- and G-values.
- Adamczewski & Faverjon, *The Siegel-Shidlovskii Method Revisited*, arXiv:2611.02907, 2 November 2026. Theorem 4.1 gives a scalar annihilator for E-functions without singularities outside 0 and infinity. https://arxiv.org/abs/2611.02907 . This supplies the precise property needed for Section 2. The underlying theorem is André's; the paper gives a new proof. André–Beukers division is also used.
- Mahler (1933), p-adic transcendence of exp_p(alpha) for a nonzero algebraic alpha in the convergence disc. A modern reference is Haruki Ide's 2023 Keio University dissertation, *Algebraic independence of the values of certain power series, infinite products, and Lambert type series*, §1.1, p.3. Only the single-exponential theorem is used; a full p-adic Lindemann–Weierstrass theorem is not assumed.
- Kolchin–Ostrowski primitive criterion, e.g. Roques & Singer, Annales Henri Lebesgue, §7.2, https://ahl.centre-mersenne.org/item/10.5802/ahl.120.pdf . Classical Siegel–Shidlovskii specialization at a nonzero regular point is used in Section 5.
- Calegari, Dimitrov & Tang, *Arithmetic holonomy bounds and effective Diophantine approximation*, https://arxiv.org/abs/2510.04156 . Consulted for the holonomy branch; no theorem was found that supplies the missing cross-completion E/G zero transfer here.

## 8. Handoff

The previous M_r mixed-division attack must not be briefed again without replacing its object: membership in that class is provably false. The new ring A_p and its exact intersection with Q(e) distinguish p-adic overconvergence of E-value representations from that of G-value representations. The Machin construction establishes a nonzero p-adic obstruction at every prime; what is absent is an arithmetic bridge connecting the two representation classes, even under H. A theorem establishing the bridge for this particular system would finish, but no such theorem has been proved here.

Preserve the Lean endpoint from the earlier rounds, but do not formalize another conditional criterion and call that a solution. The correct status remains: no complete proof of the target, no kernel verification, and no closed final arithmetic step.
