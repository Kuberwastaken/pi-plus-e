# Round 15 — exact closure of the free family and a two-kernel alternative

Status: no proof of Irrational (Real.pi + Real.exp 1). The closure and converse theorems below are mathematical arguments, not Lean kernel-checked. Lean/Lake are not on PATH. The elementary identities were tested in SymPy and the four finite two-kernel certificates were verified by exact rational Bernstein bounds. No claim of priority is made.

## 1. Notation and source

The supplied PositiveKernel.lean, FreeFamily (lines 433–552), defines

    w=t(1-t), e0=exp(t), g0=4/(1+t^2),
    L(U)=(5t-1)U+(t^2-1)U',
    G(U)=(1+t^2)^2(t-1)L(U),
    M(U)=(1+t)^3(t-1)^2 U,
    A(U)=G(U)+G(U)', P=q+A(U).

Use E(f)=integral f e0 and J(f)=integral f g0, both on [0,1].
The following separate identities follow directly from integration by parts:

    E(P)=q(e-1)-u0-u1,
    J(P)=q pi-8u0-4u1,

where u0=U(0), u1=U'(0). Indeed G(1)=M(1)=0, G(0)=u0+u1, M(0)=u0, and M'=aG with a=(1+t)^2/(1+t^2)^2. Also g0-g0'=4a. Adding the identities gives Claude's verified integral_free.

Endpoint identities: A(U)(0)=-5U(0)+U'(0)+U''(0); A(U)(1)=16U(1). All identities are polynomial identities apart from the two integrals, whose elementary derivations are above. check_free.py verifies the algebra.

## 2. Exact weighted density for the new free family

Let X={h continuous on [0,1] with h(0)=h(1)=0}. Then

    closure { A(w^4 R)/w : R in Z[t] }
      = { h in X : E(wh)=J(wh)=0 }                         (T1)

in the uniform norm. Inclusion is immediate from the endpoint and moment identities. For the reverse inclusion, first approximate h by smooth compactly supported functions, correcting the two moment errors by a linear combination of two fixed smooth nonnegative compactly supported functions near distinct interior points. The moment matrix is invertible since e0/g0=e^t(1+t^2)/4 has strictly positive derivative. Hence it suffices to consider smooth compactly supported h with both moments zero.

Put f=wh. Define

    g(t)=-exp(-t) integral_t^1 exp(s) f(s) ds,
    m(t)=-integral_t^1 a(s)g(s) ds,
    u(t)=m(t)/[(1+t)^3(t-1)^2].

Then g+g'=f, g is zero near both endpoints by E(f)=0, and integration by parts gives J(f)=4 integral a g. Hence m is zero near both endpoints by J(f)=0, and u extends by zero to a smooth compactly supported function. Since M(u)'=aG(u) and m'=ag, we have G(u)=g on the interior and A(u)=f.

The smooth compactly supported function r=u/w^4 is approximable in C^2 by integer polynomials. Explicitly round each unnormalized Bernstein coefficient binom(N,j)r(j/N) to the nearest integer. Unrounded Bernstein polynomials converge in C^2; rounding errors are supported on indices delta N <= j <= (1-delta)N for some delta>0, so their C^2 norms are O(N^3 4^(-delta N+2)). The operator R -> A(w^4 R)/w is bounded from C^2 to C, since its coefficients are polynomial after division. This proves T1. The same proof without division by w establishes the unweighted zero-moment density on X.

## 3. Endpoint-zero representatives of arbitrary finite-index moment triples

For (q,m,n) in 32 Z^3 set

    u0=q+m-n/4, u1=-2q-2m+n/4,
    u2=5u0-u1-q,
    U0=u0+u1 t+(u2/2)t^2+[-q/16-u0-u1-u2/2]t^3.

All coefficients are integers. By section 1, P0=q+A(U0) vanishes at both endpoints and E(P0)=qe+m, J(P0)=q pi+n.

The additional correction A(t^3(1-t)R) has zero moment coordinates, vanishes at both endpoints, and after division by w changes endpoint values by 6R(0), 48R(1), respectively. Take R integer linear to make the endpoint values of P0/w strictly positive, indeed in {1,...,6} and {1,...,48}.

## 4. Sharp converse for Claude's original free family

Define K={(u,v):v>0, 1/4<u/v<e/2}. For any (q,m,n) in 32 Z^3 whose moment pair (qe+m,q pi+n) lies in K, there is a positive-interior P=q+A(U) with integer U, P(0)=P(1)=0, with exactly this moment pair.

Proof: use section 3 to start with a P0 whose endpoint values after division by w are positive. Construct a continuous h strictly positive on [0,1], matching those endpoint values, with moment pair J_vec(wh)=(u,v). Take a tiny positive constant baseline and narrow nonnegative boundary bumps; their moments can be made as small as desired. Choose two fixed nonnegative interior bumps whose moment ratios bracket u/v, subtract the baseline moments from the target, and solve for positive coefficients of the two bumps. Then h-P0/w is in the right hand side of T1. Approximate it uniformly to within min(h)/2 using A(w^4 R)/w. Add the correction to U0. The resulting P is positive on the interior and has exactly the prescribed coordinates.

Moreover, for moment pairs tending to zero with ratios in a fixed compact subinterval of (1/4,e/2), this construction can ensure ||P||_infty ->0. Choose the two fixed bumps to bracket that subinterval, take the baseline constant O(u+v) sufficiently small, and the boundary bumps of width O(u+v) with endpoint values bounded by 48 (section 3). Their moments can be made arbitrarily small relative to u+v, while the supremum of w times them is O(u+v). The residual interior coefficients are O(u+v) by the fixed inverse moment matrix. Choose the approximation error less than both half min(h) and u+v. Thus the final P has norm O(u+v).

Theorem T2. Claude's quantified positive-small free-family assertion holds iff either 1,e,pi are Q-linearly independent, or a nonzero integer relation Ae+Bpi in Q exists with 1/4 < -B/A < e/2.

Necessity: if a rational relation Ae+Bpi=C/D exists, A E(P)+B J(P) is in (1/D)Z for integer q,U. For positive P tending uniformly to zero, both moments are positive, tend to zero, and their ratio lies strictly between the extrema of e0/g0. Thus eventually A E(P)+B J(P)=0, giving the claimed slope. Since e and pi are individually irrational, A and B are nonzero and any two such relations have proportional pairs.

Sufficiency in the independent case: Kronecker's theorem supplies arbitrarily small pairs 32(k e+m', k pi+n') in any fixed narrow interior subcone of K. In the dependent case write the relation as Ae+Bpi=C/D. Take q=32DBk, and choose integers l,k with delta=Dk e-l tending to zero from the sign making both coordinates positive. Set m=-32Bl, n=-32(kC-Al). The moments are (32B delta,-32A delta). This ray lies inside K by the hypothesis. Irrational rotation for e provides the required delta of either sign. Section 4 supplies the integer U with positive and small P.

Unconditional signed corollary: simultaneous Dirichlet approximation gives nonzero q=32k, 1<=k<=K^2, and m,n in 32 Z with both moment errors <=32/K. Use section 3 and the unweighted version of T1 to replace P0 by a polynomial of norm O(1/K), preserving the triple. To construct the real target use two fixed compactly supported bumps with invertible moment matrix, now allowing signed coefficients. This proves the existence of arbitrarily small signed free-family members with nonzero q, with no assumption about e+pi. Under the rationality hypothesis these signed forms eventually have total integral zero. This is exactly why signed smallness is not enough.

## 5. A square-based shortcut is impossible in this family

Define alpha(P)=integral_{-infty}^1 P(t)e^(t-1) dt. It is the integer e-coefficient in Claude's integration recurrence; integration by parts gives alpha(t^k)=1-k alpha(t^{k-1}). Sigma(P)=Re P(i). For a free P, alpha(P)=sigma(P)=q and P(i)=q exactly since G has (1+t^2)^2 as a factor. Thus

    alpha(P^2)-sigma(P^2)=integral_{-infty}^1 (P(t)-q)^2 e^(t-1) dt >0

for any nonconstant P. Consequently taking squares of small signed free members, or positive linear combinations of their squares with at least one nonconstant member, cannot give the coefficient-matching certificate. This is an exact obstruction, independent of height. It does not apply to arbitrary positive polynomial kernels.

## 6. New two-kernel free family: no simultaneous approximation required

Take q in 4 Z, m in Z, H in Z[t] with H(0)=m and H(1)=0. Define

    B=(q/2)t(1-t)^2,
    A=q+H+H',
    W=e^t A+4B/(1+t^2).

Then for every such H,

    integral_0^1 W = q(e+pi-4)-m = delta.                  (T3)

Indeed integral e^t A=q(e-1)-m and 4B/(1+t^2) has the antiderivative qt^2-4qt+4q arctan(t), giving q(pi-3). There are no additional congruences.

Unlike the original one-polynomial family, A and B can have opposite signs. Only the sum W needs to be positive.

Theorem T4 (sharp lifting). For every q,m as above and delta>0, and every eta>0, there exists an integer H with the stated endpoints such that W>0 on (0,1), W(0)=W(1)=0, and ||W||_infty < delta+eta. The infimum of the norms of positive members for this fixed q,m is exactly delta. Also, for any real delta=q(e+pi-4)-m of either sign, there exist signed members with norm < |delta|+eta.

Proof: first choose an integer polynomial H0 with the endpoint jets

    H0(0)=m, H0'(0)=-q-m, H0''(0)=s0-q+m,
    H0(1)=0, H0'(1)=-q, H0''(1)=q-2,

where s0 is 1 or 2 chosen so that s0-q+m is even. These jets are available by integer Hermite interpolation: the ideals (t^3) and ((1-t)^3) are comaximal over Z[t] (e.g. 1=(1-t)^3(1+3t+6t^2)+t^3(10-15t+6t^2)), and the prescribed divided derivatives are integers. For the associated W0, both endpoint values are zero and the continuous quotient W0/w has endpoint values s0 and s1=2e. This follows by differentiating W0 using B'(0)=q/2, B'(1)=0.

Choose a continuous target W*=w h with h>0 on [0,1], h(0)=s0, h(1)=s1, integral delta, and norm <delta+eta/2. Such a target exists: take a tiny positive baseline times w, narrow boundary bumps times w to match the slopes, and a nonnegative cutoff equal to one on most of the interval. Choose the cutoff multiplier to make the integral exactly delta. As the baseline and boundary widths go to zero, the multiplier tends to delta and the norm tends to delta. For a signed target, the same construction permits a signed cutoff multiplier, giving norm <|delta|+eta/2.

We need a one-weight analogue of T1:

    closure { (D+1)(w^3 R)/w : R in Z[t] }
      = { h in X : E(wh)=0 }.                             (T5)

Proof: approximate by smooth compactly supported h with corrected E moment (one fixed interior bump suffices); solve F'+F=wh with F(0)=0. E(wh)=0 implies F(1)=0, hence F vanishes near both endpoints. Approximate F/w^3 in C^1 using rounded Bernstein polynomials as above, and apply the operator. The reverse inclusion follows by integration by parts and endpoint vanishing.

Now A*=(W*-g0 B)e^(-t) is a continuous function vanishing at endpoints, A*/w extends continuously, and (A*-A0)/w belongs to X since the W/w endpoint values agree. Its weighted E moment is zero because integral W*=integral W0=delta. Use T5 to approximate this function by (D+1)(w^3R)/w, and set H=H0+w^3R. The resulting W/w is arbitrarily close uniformly to h. In the positive case choose error less than min(h)/2 after accounting for multiplication by e^t, and also small enough for the norm bound. In the signed case only the norm bound is required. Since integral W=delta, the positive-member infimum cannot be below delta. This proves T4.

Corollary T6. Existence of positive two-kernel members with norms tending to zero is **equivalent** to Irrational(e+pi), with no joint independence requirement. One direction is the usual integer-form argument. Conversely, if e+pi is irrational, the multiples of 4(e+pi-4) are dense modulo one, giving q in 4Z and m in Z with positive delta tending to zero; apply T4. This converse is explicitly conditional on the desired irrationality and is NOT a proof of it.

Unconditionally, one-dimensional Dirichlet approximation and the signed part of T4 give arbitrarily small signed members with nonzero q and |q|<=4K, error O(1/K). If the sum is rational, these eventually integrate to exactly zero. The nonzero sign remains the missing arithmetic ingredient.

## 7. Finite construction and exact verifier

The file two_kernel.py implements the constructive idea. For q>0 with a chosen delta>0, take an explicit target h=eta+(s0-eta)(1-t)^M+(s1-eta)t^M where eta is selected to give integral w h=delta. The real H solving W=W* has the explicit expression

    H(t)=exp(-t)[m+q+integral_0^t W*(s) ds-qt^2+4qt-4q arctan(t)]-q.

It has the prescribed jets. Approximate (H-H0)/w^3 numerically by a Chebyshev polynomial, convert to high-precision rational coefficients, elevate to Bernstein degree and round to integers. Floating point is used to propose a candidate, not to certify it. The final verifier checks integer Bernstein coefficients, exact endpoint values and jets, and positivity of the rational polynomial lower bound for (1+t^2)A+4 exp(-t)B (using the odd alternating Taylor truncation for exp(-t)). The even truncation gives an upper bound; since W=e^t V/(1+t^2), W <= 3 max Bernstein coefficient of the upper polynomial. All rational coefficients are exact. The certificates are in JSON, with H in the unnormalized Bernstein basis.

These are finite checks and do not improve the existing denominator ladder. In particular q,m were selected from numerical values of e+pi. Their existence at every unbounded scale is not established.

## 8. Scope and next research target

The original free family is exactly a two-coordinate simultaneous approximation problem, with no further qualitative approximation obstruction. The two-kernel family removes even that extra requirement, but cannot supply the positive scalar form by itself. The square route is rigorously blocked in the original family. Any complete proof must provide an additional arithmetic mechanism distinguishing a positive scalar residue from an exact zero, or a new proof of the original irrationality. Neither has been obtained here.

Relevant literature: B.R. Draganov, Simultaneous approximation by Bernstein polynomials with integer coefficients, J. Approx. Theory 237 (2019), 1–16, arXiv:1804.08248. Runlong Yu, Tail Criteria, No-Go Audits, and Apéry-Type Certificate Obstructions for the Irrationality of e+π, arXiv:2606.17303. An independent October 2026 AI-assisted research archive (github.com/highreading/e-plus-pi-open-research) also has mixed-moment constructions with unresolved reduced-denominator control. None supplies the missing scalar nonvanishing theorem.
