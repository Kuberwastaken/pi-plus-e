# Round 3 — rigidity of the Padé recurrence

**The original problem remains open.** This checkpoint proves a general statement about integer recurrences and real approximation, not the irrationality of π+e. The proof below is written in ordinary mathematics; the accompanying algebraic Lean draft has not been compiled. The exact computational checks are tests of finite identities, not proofs of infinite asymptotics. No novelty is claimed.

## 1. A critical-scale quantization theorem

Put A_0=B_0=1, A_1=3, B_1=1, and for n≥1 define

    A_(n+1)=(4n+2)A_n+A_(n−1),
    B_(n+1)=(4n+2)B_n+B_(n−1).

These are the diagonal Padé approximants to e (equivalently the convergents at indices 3n−2 of Euler's continued fraction, with index zero for the integer part). In particular A_n/B_n→e, and

    |B_n e−A_n| < 1/(2n B_n),     n≥1.

The last inequality follows from the convergent error estimate and the next partial quotient 2n. The continued fraction and these estimates are classical; see C. S. Davis, *Rational approximations to e*, J. Austral. Math. Soc. A 25 (1978), 497–502, https://doi.org/10.1017/S1446788700021480. The elementary recurrence derivation is in Round 2.

Let ||y||=min_{k∈Z}|y−k| and define an extended nonnegative real invariant

    T(x)=limsup_{n→∞} n ||B_n x||.

**Theorem 1.** For every real x:

1. If T(x) is finite, then T(x)∈{m/4:m∈Z, m≥0}.
2. T(x)<1/4 iff T(x)=0 iff x∈ Z+((e−1)/2) Z.
3. Every value m/4, m≥0 integral, is attained by some real x. Thus the threshold 1/4 is sharp, not an artifact of the bound.

### Proof of statements 1–2

Choose an integer C_n nearest to B_n x (either choice at a tie). Write E_n=B_n x−C_n, so |E_n|=||B_n x||, and define the integer forcing term

    R_n=C_(n+1)−(4n+2)C_n−C_(n−1).

The exact identity is

    R_n=(4n+2) E_n+E_(n−1)−E_(n+1).

If T(x)<∞, then E_n=O(1/n), so

    R_n−4n E_n = 2E_n+E_(n−1)−E_(n+1) →0.

By the reverse triangle inequality, |R_n|−4n|E_n|→0, and therefore limsup |R_n|=4 T(x). A bounded sequence of nonnegative integers has integer limsup. This proves statement 1. In particular T(x)<1/4 implies R_n=0 eventually.

Now suppose R_n=0 for n sufficiently large. Both A_n and B_n satisfy the same homogeneous recurrence and

    A_n B_(n−1)−B_n A_(n−1) = 2 (−1)^(n−1).

The base case n=1 is immediate, and substitution of the recurrence negates the determinant at each step. Thus two adjacent integer values of C_n determine integers u,v such that

    2 C_n = u B_n + v A_n

for those two indices, by Cramer's rule. Because C now satisfies the same recurrence, the identity propagates to every subsequent n. All A_n and B_n are odd by induction, so u+v is even. Since |E_n|≤1/2 and B_n→∞, C_n/B_n→x. Taking limits gives

    x = (u+v e)/2 = (u+v)/2 + v(e−1)/2.

Conversely, if x=(u+v e)/2 with u+v even, then (u B_n+v A_n)/2 is an integer for every n. Its error as an approximation to B_n x is v(B_n e−A_n)/2. Hence

    n ||B_n x|| ≤ |v|/(4 B_n) →0.

This proves statement 2, including the converse. In fact, the proof shows that *eventual homogeneous recurrence for the nearest integers C_n* is equivalent to T(x)=0. The homogeneity implies the limit identity even without assuming T(x) is finite.

### Proof of sharpness (statement 3)

Fix an integer m≥1. This time construct C_0=C_1=0 and

    C_(n+1)=(4n+2)C_n+C_(n−1)+m.

Let D_n=C_n B_(n−1)−C_(n−1) B_n. Then D_1=0 and direct expansion yields D_(n+1)=mB_n−D_n. As B_(n+1)≥6 B_n for n≥1, it follows that

    |D_(n+1)| ≤ m sum_{j=1}^n B_j ≤ (6/5)mB_n,
    |D_(n+1)−mB_n| ≤ (6/5)mB_(n−1)  (n≥2).

Consequently

    C_(n+1)/B_(n+1)−C_n/B_n = D_(n+1)/(B_(n+1)B_n).

The absolute sum of these differences converges, so define x_m=lim C_n/B_n. More precisely the tail has the bound

    |x_m−C_N/B_N| ≤ (36/25)m/B_(N+1) < 2m/B_(N+1)  (N≥1).

Because B_(n+1)/B_n=4n+2+B_(n−1)/B_n and B_n/B_(n−1)→∞, the first difference in this tail is asymptotic to m/B_(n+1). The remaining differences have absolute sum ≤(36/25)m/B_(n+2)=o(m/B_(n+1)). Thus

    B_n x_m−C_n ∼ m B_n/B_(n+1) ∼ m/(4n).

Eventually |B_n x_m−C_n|<1/2, so C_n is indeed the nearest integer and T(x_m)=m/4. For m=0 take x_0=0. This finishes the proof.

## 2. Consequences and the real unresolved obligation for π

Suppose π+e=p/q (p∈Z, q∈Z_{>0}). Then

    q B_n π − (p B_n−q A_n) = −q (B_n e−A_n).

The bracketed integer is the nearest integer to qB_nπ for all sufficiently large n, hence T(qπ)=0. Theorem 1 makes the following target sufficient:

    ∀ q∈Z_{>0}, limsup n ||q B_n π|| > 0.             [OPEN]

Indeed it suffices, by quantization, to prove that limsup≥1/4 for every q. In fact this is equivalent to the stronger assertion that 1,e,π are linearly independent over Q. To verify this equivalence, if qπ lies in the lattice then π is a rational affine function of e. Conversely any rational affine relation π=a+b e with a,b rational yields qπ in the lattice after clearing denominators. Since e is irrational, a nonzero rational linear relation among 1,e,π has nonzero coefficient on π.

We can isolate the weaker *exact* target using the nearest integers C_n(q) to q B_n π. If T(qπ)=0, there are unique integers u,v with u+v even such that 2C_n(q)=uB_n+vA_n for every sufficiently large n. The real errors then satisfy

    (q B_n π−C_n(q))/(B_n e−A_n) = v/2

for every sufficiently large n. The denominator is never zero because e is irrational. Thus π+e is rational iff some positive integer q has T(qπ)=0 and v=−2q. Equivalently the original conjecture requires ruling out this coefficient, not every possible rational linear relation.

These are clean research obligations on a fixed sequence of explicit integers. Neither quantization nor sharpness proves that π has a positive value of T at any particular q. No metric theorem for almost every x may be applied to this specified constant without a separate proof. Finite tests cannot rule out eventual exact recurrence. In particular, the new criterion is not an advance to an unconditional proof of the target.

## 3. Other investigated routes and their precise failure

**Irrationality exponent 2.** The September 24, 2026 OpenAI preprint, *The irrationality exponent of π is 2*, gives an ineffective bound |π−p/q|≥q^(−2−ε) for every fixed ε>0 and all sufficiently large q. Its formalization has a reported accepted comparator run on October 26. It cannot rule out the approximation size 1/(q² log q/log log q) implied by rational-affine equivalence with e: that size is larger than q^(−2−ε) for any fixed ε at large q. Sending ε→0 would require uniform quantitative control of all constants, not provided in the statement. The determinant method's parameter order (fixed dimension/weights before approximation denominators) is especially relevant here. References: https://github.com/openai/math/tree/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026 and https://mathcommunity.github.io/oai-math-revised/papers/The-irrationality-exponent-of-pi-is-2-September-24-2026/.

**Mixed Hermite integrals.** Under e+π=r, set t=π and let P(z,t) be an integer Gaussian-coefficient polynomial divisible by z^n(z−1)^n(z−it)^n. For F(z,t)=sum_j (−1)^j ∂_z^j P(z,t)/n!, the finite sum telescopes to F+∂_zF=P/n!. Therefore the integral from 0 to 1 of e^z P/n! is (r−t)F(1,t)−F(0,t), and the one from 0 to it is −F(it,t)−F(0,t), since e^(it)=−1. The endpoint evaluations are Gaussian-integer polynomials in t: all derivatives of order below n vanish, while j!/n! is integral for j≥n. This gives polynomial forms in t of potentially very small real/complex value. A proposed route is to use many polynomial multipliers to cancel all positive-degree coefficients in t and leave a nonzero Gaussian rational constant. The large number of variables compared to coefficient constraints suggests small kernel vectors, but does not guarantee a vector outside the full kernel (where the constant term also vanishes). No uniform small-height, nonzero-constant construction is proved. Using only the integral between it and 1 also discards one independent relation: it then depends only on exp(1−it)=−(r−t), an exponential-polynomial equation that can have complex solutions. It cannot be treated as an unconditional arithmetic contradiction. Related prior low-complexity audits: Runlong Yu, *Tail Criteria, No-Go Audits, and Apéry-Type Certificate Obstructions for the Irrationality of e+π*, https://arxiv.org/abs/2606.17303.

**Transcendence and period theory.** The mixed relation would follow from Schanuel's conjecture applied to 1 and iπ, but this is not an available theorem. Separate transcendence or algebraic independence of π and exp(π) does not rule out π+e∈Q. The projected analytic surface with coordinates (s,t+exp(s),exp(it)) would have algebraic coordinates at (1,π) under the assumption, but its derivative in s depends on the omitted exp(s) coordinate, so known algebraic-group arguments cannot be invoked as though those jets were algebraic. No complete adaptation was obtained.

## 4. Validation and reproducibility

`RecurrenceRigidity.lean` contains the algebraic core: the local rounding gate, exact Cramer's rule with determinant ±2, parity, recurrence propagation, and the forcing determinant identity. It contains no placeholder proofs or additional declared mathematical axioms. It does not declare or prove the full analytic theorem or the original conjecture. The real-limit proof is in Section 1 above. Lean was not found on disk, and hostname resolution still failed for the official release host, GitHub, raw GitHub, PyPI, npm, and Lean web editor hosts. No kernel execution is claimed. Run `lake env lean RecurrenceRigidity.lean` within a working mathlib project. All `#print axioms` output should be audited, and any errors treated as failure.

`audit.py` uses exact Python integers and rational intervals to test the determinant identities, Cramer parity and propagation, and the sharpness construction for m=0,...,8. It computes bounds on x_m using the proved tail estimate, then checks that the C_n really are nearest integers in the audited range and checks the exact forcing relation. It also checks signs against an independently constructed rational interval for e. These are finite validations of the written derivation, not substitutes for the Lean kernel or proofs of infinite asymptotics.
