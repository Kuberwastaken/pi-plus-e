# Round 2 — logarithmic approximation spectrum

**Status: the irrationality of π+e is NOT proved.** The following is a necessary condition for rationality, derived from the classical Euler continued fraction for e. The arithmetic Lean draft is not kernel-checked. The Python checks are exact finite checks, not a proof of any infinite asymptotic statement. No novelty is asserted.

## 1. Define a spectrum rather than a single approximation

For irrational real x and reduced a/b, b≥3, define

    H_x(a,b) = b² |x-a/b| log(b)/log(log(b)).

Let S(x) be the set of finite real limits of H_x(a_j,b_j) along sequences of reduced rationals with b_j→∞. The following proposition is a classical-math deduction (the full analytic proof is not yet in Lean):

**Proposition.** Suppose π+e=p/q in lowest terms, q>0. Define A_0=B_0=1, A_1=3, B_1=1 and for n≥1

    A_{n+1}=(4n+2)A_n+A_{n-1},
    B_{n+1}=(4n+2)B_n+B_{n-1}.

Write g_n=gcd(p B_n-q A_n,q B_n)>0 and G={g_n:n≥1}. Then

    S(π) = { q²/(2g²) : g∈G }.

In particular, S(π) is finite, nonempty, consists of positive rational numbers with twice each number a rational square, and gcd(g,30)=1 for every g in G. Moreover, if m is the odd part of q², G can be calculated exactly using n=1,...,2m and arithmetic modulo m. Since B_1=1 and gcd(p,q)=1, g_1=1, so the maximum of S(π) is exactly q²/2. In particular, if this spectrum has a finite maximum, the only possible denominator of a rational π+e is the square root of twice that maximum. This is a necessary condition, not a way to compute the maximum unconditionally.

### 2. Proof of the approximation facts about e

Euler's continued fraction is [2;1,2,1,1,4,1,1,6,1,...]; the terms at indices 3n−2, 3n−1, 3n (n≥1) are 1, 2n, 1, respectively. Its convergents at indices 3n−2 are A_n/B_n. To see the recurrence, denote their numerator-denominator vectors by u_n and the immediately preceding convergent vectors by v_n. By the elementary convergent recurrence, the next vectors are 2n u_n+v_n, (2n+1)u_n+v_n and (4n+1)u_n+2v_n. Thus u_{n+1}=(4n+1)u_n+2v_n and 2v_n=u_n+u_{n-1}; these yield the stated recurrence, with u_0=(1,1).

For any convergent a_j/b_j of an irrational x, with next complete quotient α_{j+1}, the exact error formula is

    b_j² |x-a_j/b_j| = 1/(α_{j+1}+b_{j-1}/b_j).

For the special e convergents above, α_{3n-1} is between 2n and 2n+1, so B_n²|e−A_n/B_n| is asymptotic to 1/(2n). The positive recurrence also gives 4n+2 ≤ B_{n+1}/B_n ≤ 4n+3, hence log B_n=n log n+O(n), and log B_n/log(log B_n)∼n. Consequently H_e(A_n,B_n)→1/2.

All other convergents of e have next partial quotient 1 and therefore squared-denominator error ≥1/3. All reduced nonconvergents have squared-denominator error ≥1/2 by Legendre's criterion. Since log b/log(log b)→∞, every sequence of reduced rationals of unbounded denominator and bounded H_e must eventually consist only of the special convergents.

Reference for Euler's expansion and the closely related asymptotic theorem: C. S. Davis, *Rational approximations to e*, J. Austral. Math. Soc. A 25 (1978), 497–502, Theorem 1 and Lemma 6. https://doi.org/10.1017/S1446788700021480. (Use the theorem statement, not a potentially corrupted text extraction of the abstract.)

### 3. Proof of the rational translation step

For any reduced A/B, define C/D=(pB−qA)/(qB) in reduced form, with D=qB/g and g=gcd(pB−qA,qB). Then

    g | q²A,   g | q²B,   so g | q².

Indeed q(pB−qA)−p(qB)=−q²A, and q(qB)=q²B. Bezout for A,B gives the last assertion. Therefore B/q≤D≤qB, and reduction to lowest terms cannot destroy comparability of heights. Reflection in p/q is a bijection of reduced rational numbers, and under the rationality assumption

    |π−C/D| = |e−A/B|,
    H_π(C,D) = (q/g)² H_e(A,B) [w(D)/w(B)],
    w(t)=log(t)/log(log(t)).

The ratio w(D)/w(B) tends uniformly to 1 as B→∞ for this fixed q. Thus a bounded H_π sequence can only arise, eventually, from the special e convergents, by Section 2. Any finite limit of that sequence is q²/(2g²) for a g occurring infinitely often. Conversely, each g recurring infinitely often produces that limit. The modular recurrence below shows that every g in G recurs infinitely often. This proves the spectrum formula.

### 4. Exact modular period and cancellation factors

The recurrence for B gives B_n odd by induction. For odd positive modulus m define T_c(x,y)=(cx+y,x) and J(x,y)=(y,x). Direct multiplication gives T_{-c} J T_c=J. Extend the recurrence one step backward, with A_{−1}=1, B_{−1}=−1, so the transition from n=0 has coefficient 2. Over a block n=0,...,m−1 the coefficients 4n+2 are paired in reverse order as c and −c modulo m, with middle coefficient 0. Since T_0=J, successive pair cancellation proves that the block acts as J modulo m. A second block acts as J again, so the state of each sequence repeats after 2m. This holds for both A and B, and hence for the sequence starting at n=1 too.

For m=3 the B residues at n=0,...,5 are 1,1,1,2,2,2. For m=5 they are 1,1,2,1,1,4,4,3,4,4. None is zero, so gcd(B_n,30)=1.

Any prime dividing g_n divides q because g_n|q². If it is 2, 3, or 5, coprimality of p,q and of B_n with 30 then gives pB_n−qA_n nonzero modulo that prime, impossible. Hence gcd(g_n,30)=1. In particular, with m=oddpart(q²),

    g_n=gcd(pB_n−qA_n,qB_n,m).

That depends only on the two sequence values modulo m. The 2m-period above proves that every factor in G appears infinitely often and establishes the finite exact procedure for G. This procedure has complexity linear in m for a fixed p,q, and is NOT feasible for denominators of hundreds of digits.

### 5. What would actually close the proof?

Each of the following is a sufficient new target (none established here):

* Show that 0 is an accumulation point of H_π, i.e. S(π) contains 0.
* Show that S(π) contains an irrational number, or infinitely many distinct finite limits.
* Show that S(π) has a finite maximum which is not half the square of a positive integer.
* Show that S(π) is empty (for example by proving a uniform badly-approximable bound for π, which would force H_π→∞).

The quantization result does NOT imply that any of these is true. In particular it would be circular to infer metric continued-fraction statistics for π just because most real numbers have those statistics. A bound on its ordinary irrationality exponent, even an optimal exponent of 2, is not enough to decide these logarithmic-scale questions.

The stronger conclusion about the finite spectrum gives a concrete structural obstruction, but it is not known to be easier than the original irrationality question. No distance-to-proof or probability-of-success estimate is justified.

## 6. Files and validation

- `PadeArithmetic.lean` contains the integer reduction-factor theorem, recurrence determinant and parity, a Bezout witness, the local reflection identity, and real-error reflection/scaling lemmas. The link to Euler's continued fraction and the limit proof remain on paper. There is no theorem of the full target in the file. All declared theorems have written tactic proofs and include dependency-printing commands. **The draft has not been compiled.**
- `modular_audit.py` independently checks direct integer recurrence properties through n=250 and the full modular block for all reduced residue cases with q≤60, in exact integer and rational arithmetic. Run `python3 modular_audit.py` from this directory. It generates `modular_results.json`.
- `Round1/` preserves the prior research checkpoint; its Lean source also remains uncompiled.

To compile the new source in an existing local mathlib project:

    lake env lean PadeArithmetic.lean

Treat every error as failure; audit all printed dependencies. Do not label this file or its output as a proof of the original conjecture. There is no proof placeholder or custom assumption in the new source. The kernel was unavailable: GitHub, Lean release and web editor hosts, npm, PyPI, a Debian mirror, and a GitHub mirror failed at hostname resolution in the runtime; a separate direct download attempt also failed. Lean installation and a mathlib build were not possible here.
