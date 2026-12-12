# Round 16 — meromorphic valuation obstruction for E-values

Status: no proof of irrationality of e + pi. No Lean kernel verification. The following are mathematical deductions from the published/preprint theorem explicitly cited below; no priority claim is made.

## Input

Fischler–Rivoal, *The ring of values of E-functions is not a field*, arXiv:2610.16603, Proposition 3.1 and Remark 1 (https://arxiv.org/abs/2610.16603). Write E for the ring of E-function values at algebraic points, and K=Frac(E). Their injective ring morphism Phi_0 sends E into the ring of exponential polynomials with complex constant coefficients and algebraic phases. It fixes algebraic numbers, maps e to exp(z), and extends to an injection K -> M(C), the field of meromorphic functions on the complex plane.

## Theorem 1 (unconditional)

For every nonzero algebraic c and every integer m>=2, X^m-(c-e) is irreducible in K[X].

Proof: choose a complex point z0 such that exp(z0)=c. Then c-exp(z) has a simple zero there. The order valuation at z0 on M(C) is a discrete valuation with uniformizer z-z0. The polynomial X^m-(c-exp(z)) is Eisenstein for that valuation, so is irreducible over M(C). An alleged factorization over K would map to one over M(C), preserving degrees. QED.

Corollary: if e+pi is algebraic, then [K(pi^(1/m)):K]=m, for every m>=2. In particular any independently proved membership pi^(1/m) in K would refute the hypothesis. No such membership is established here. This is not a realistic conjecture to assume unconditionally: it implies pi belongs to K.

## Theorem 2 (conditional Gaussian consequence)

Assume e+pi=c is algebraic (so c>e). For each positive real algebraic a, put F_a(x)=integral_0^1 exp(-a*x*t^2) dt. This is an E-function: its exponential Taylor coefficients are (-a)^n/(2n+1), with exponential common-denominator growth, and it satisfies 2x F_a'(x)+F_a(x)=exp(-a*x). At x=1 it is nonzero and belongs to E.

The normalized Gaussian value erf(sqrt(a)) = 2 sqrt(a) F_a(1)/sqrt(pi) has degree exactly two over K, by Theorem 1. Its square belongs to K but does not belong to E, as follows.

The exact decomposition for Re x>0 is
 F_a(x) = sqrt(pi)/(2 sqrt(a*x)) - exp(-a*x) * (1/2) integral_0^infinity exp(-a*x*s)/sqrt(1+s) ds.
The two components are the zero and -a phase terms in the asymptotic decomposition used in Proposition 3.1. This follows by the usual Laplace expansion at s=0 (Watson's lemma with Gevrey-1 bounds) and contour rotation away from the singularity s=-1. Thus
 Phi_0(F_a(1))(z)=A_a-B_a exp(-a*z),
 A_a=sqrt(pi)/(2 sqrt(a)), B_a=exp(a) integral_1^infinity exp(-a*t^2)dt.
At z0=log(c), this is strictly positive, since c>e and the Gaussian tail is strictly less than A_a. Consequently the image of 4a F_a(1)^2/pi has a simple pole at z0. Every image of an E-value is entire; the normalized Gaussian square cannot be in E. QED.

The unnormalized Gaussian E-value is related to the Round 3 extremal witness, but the normalization by sqrt(pi) is precisely the missing arithmetic issue. The Gaussian identities tested do not prove the required membership. The conditional result should not be advertised as a proof of the target.

## A separate possible specialization target

The known E-value morphism does not apply to limits of E-functions merely because their limits exist. The limit Si(x)->pi/2 as x->+infinity illustrates a potential transfer question: if that limit is itself an E-value, can its phase support be shown to be {0}? This would refute the hypothetical representation pi=c-e, whose phase support is {0,1}. The fact that every G-value can be written as a finite limit of an E-function is known (Fischler–Rivoal, arXiv:2301.13518). This does not prove phase compatibility, and continuity of Phi_0 cannot be invoked: for rational r_n->e, Phi_0(r_n) is constant r_n, but Phi_0(e) is exp(z).

## Controls and limits

- c=0 is essential to exclude: roots of -e are already exponential E-values times algebraic constants.
- c=-1 implies sqrt(e+1) is not in K (multiply by i if necessary). This rules out a blanket algebraic-root closure of K.
- The rational-sum assumption by itself gives no reason for the normalized error function or its square to be an E-value. The fact that an algebraic or period normalization occurs in an integral cannot replace an E-function representation with algebraic Taylor coefficients.
- The previous positive-certificate programme remains classified by the moment cone; Round 14-NOTES.md and HANDOFF.md v6 document this. No new polynomial searches were run.
- Lean and Lake were not found on PATH in this session. The external E-function ring morphism is not a formalized dependency in the supplied Lean project. The deductions above are mathematical, not kernel-checked.
