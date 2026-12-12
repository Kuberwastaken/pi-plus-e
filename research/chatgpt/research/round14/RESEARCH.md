# Round 14: exact closure and positivity for the certificate lattice

**Status:** no proof of `Irrational (Real.pi + Real.exp 1)`. The following gives a mathematical proof of a density theorem for the trivial certificate lattice and an exact characterization of the existence of Claude's positive Bernstein certificates in terms of rational linear relations. The algebraic identities and three sample polynomials were checked symbolically with SymPy; the analysis and Diophantine arguments are not Lean-kernel checked. Lean and Lake were not available on PATH. No novelty claim is made.

## 1. Notation

Use the exact recurrences and certificate conditions from `PositiveKernel.lean` in the user's archive. For an integer polynomial P let

* E(P) = integral_0^1 P(t) exp(t) dt = alpha(P)e + beta(P), where alpha, beta are integer linear functionals.
* G(P) = integral_0^1 4P(t)/(1+t^2) dt = sigma(P) pi + tau(P) 2 log 2 + rho(P), where sigma, tau are integer and rho rational.
* Gamma = {P in Z[t]: tau(P)=0, alpha(P)=sigma(P), rho(P) in Z}.
* Gamma_0 = {P in Gamma: P(0)=P(1)=0}.
* w=t(1-t), e0(t)=exp(t), g0(t)=4/(1+t^2).
* J(P) = (E(P), G(P)).

For P in Gamma, define the arithmetic triple phi(P)=(q,m,n)=(sigma(P), beta(P), rho(P)) in Z^3. Thus J(P)=(qe+m,q pi+n). The total form is q(e+pi)+m+n. In particular the rank-two total-form map loses a separate integer coordinate; it is useful to retain the rank-three triple.

## 2. Exact trivial-certificate operator

Define TQ=(1+t^2)[(t+1)Q''+(t+5)Q'+Q]. Let

A=(t+1)(1+t^2)Q'+(t^2-2t+3)Q,
B=(t+1)Q'+(t+4)Q.

Direct expansion gives TQ=A'+A=(1+t^2)B'. If Q=w^k R for R in Z[t], k>=2, then Q and Q' vanish at both endpoints, hence A and B do too. Thus E(TQ)=G(TQ)=0 by the fundamental theorem of calculus. Moreover all arithmetic coordinates vanish, not just their evaluations: alpha(TQ)=A(1), beta(TQ)=-A(0), by uniqueness of the polynomial primitive for D+1 (or the defining integration-by-parts recurrences); sigma(TQ)=tau(TQ)=0 by divisibility by 1+t^2; rho(TQ)=4(B(1)-B(0))=0 by the rational integration recursion. So TQ belongs to the exact zero-coordinate kernel of phi.

If Q=w^3 R then TQ is divisible by w in Z[t] and

(TQ/w)(0)=6 R(0), (TQ/w)(1)=24 R(1).

If Q=w^4 R then TQ/w vanishes at both endpoints. These are algebraic identities; see the symbolic check.

## 3. Weighted closure theorem

Write X={h in C[0,1]: h(0)=h(1)=0}, with the uniform norm, and define J_w(h)=J(wh). Then

closure_{sup} { T(w^4 R)/w : R in Z[t] } = { h in X : J_w(h)=(0,0) }.   (Theorem 1)

Inclusion from left to right follows from section 2 and continuity of J_w. For the other inclusion:

(a) Any h in the right hand side can be uniformly approximated by smooth compactly supported h_j with J_w(h_j)=0 exactly. First use ordinary compactly supported smooth approximation of a continuous function vanishing at endpoints. Fix two smooth nonnegative compactly supported test functions with disjoint supports near two different interior points. Their J_w vectors are linearly independent if the supports are small enough: the ratio e0/g0=e^t(1+t^2)/4 is strictly increasing. Subtract a real linear combination of the two test functions to remove the two moment errors. The correction coefficients tend to zero by invertibility of the fixed 2x2 matrix.

(b) For smooth compactly supported h with J_w(h)=0, set f=wh. There exists a smooth compactly supported real function psi with T psi=f. To see this, write T as the formal adjoint of L=a D^2+b D+c, where

a=(t+1)(1+t^2), b=-(t-1)(t^2-3), c=-2(t^2+2t-1).

L annihilates e0 and g0, and a is strictly positive on [0,1]. Solve the ordinary inhomogeneous second-order equation T psi=f with psi(0)=psi'(0)=0. By uniqueness psi vanishes near 0. Green's identity for g=e0,g0 yields

0=integral f g = [g(a psi)' - g' a psi - gb psi]_0^1.

At 1 this is a homogeneous two-by-two linear system in psi(1),psi'(1), with determinant, up to sign, a(1)^2 times the Wronskian of e0,g0 there. The Wronskian is nonzero because e0/g0 is strictly increasing with strictly positive derivative. Thus both terminal data are zero; uniqueness and f=0 near 1 imply psi=0 near 1. Hence psi is compactly supported in (0,1).

(c) The function r=psi/w^4, extended by zero at the endpoints, is smooth and compactly supported. It can be approximated in C^2 by integer polynomials R_N. Explicitly use ordinary Bernstein coefficients binom(N,j)r(j/N), round them to the nearest integer, and set

R_N(t)=sum_j round(binom(N,j)r(j/N)) t^j(1-t)^(N-j).

Classical Bernstein simultaneous approximation gives convergence in C^2 of the unrounded polynomials. For the rounding error, all nonzero error coefficients occur with delta N <= j <= (1-delta)N, for fixed delta>0 determined by the compact support. They have absolute value <=1/2. Derivatives of order k<=2 of each unnormalized basis polynomial are bounded by O(N^k) 4^(-delta N+2) uniformly, since after at most two differentiations both exponents are >=delta N-2. Sum over N+1 terms to get convergence to zero even in C^2. This also gives a direct special-case proof of the integer simultaneous approximation needed here. Related general literature: B. R. Draganov, 'Simultaneous approximation by Bernstein polynomials with integer coefficients', J. Approx. Theory 237 (2019), 1–16, DOI 10.1016/j.jat.2018.08.003; arXiv:1804.08248.

(d) The operator R -> T(w^4 R)/w has polynomial coefficients in R,R',R'' on the entire closed interval, so it is continuous from C^2 to C. Therefore T(w^4 R_N)/w converges uniformly to T psi/w=h. Combining (a)–(d) proves Theorem 1.

## 4. A full-rank arithmetic image

The following three explicit polynomials belong to Gamma_0 (all coordinates checked exactly against the recurrences):

P1=-3t^4-3t^3+9t^2-3t        -> (-12,33,38)
P2=-3t^5+3t^4+25t^3-53t^2+28t -> (56,-148,-167)
P3=-15t^6+15t^5-770t^3+1555t^2-785t -> (-1540,4085,4613).

The matrix with these rows has determinant 384. By its integer adjugate, phi(Gamma_0) contains 384 Z^3. No claim is made that 384 is minimal.

## 5. Exact positivity lift

The ratio e0/g0 ranges strictly increasingly from 1/4 to e/2. Define the open cone K={(u,v): v>0, 1/4<u/v<e/2}.

**Theorem 2.** Given P0 in Gamma_0 with J(P0)=(u,v) in K, one can find P in Gamma_0 with the same entire arithmetic triple as P0 and with P/w strictly positive on [0,1]. Consequently P has a nonnegative integer expansion in the unnormalized Bernstein basis at some degree, and 7 integral P <= (7/3)(u+v).

Proof: First add T(w^3 R) with R a linear integer polynomial. Using the endpoint identities, choose R(0),R(1) independently to make h0=P0/w (after adjustment) strictly positive at both endpoints. These two integer endpoint values may be large. This does not change any arithmetic coordinates.

Choose a continuous h>0 on [0,1] having exactly the same two endpoint values and J_w(h)=(u,v). For existence, choose a small positive constant and narrow nonnegative boundary bumps to match the endpoints, obtaining a positive baseline with arbitrarily small moment vector. Choose two nonnegative smooth interior bumps with moment ratios strictly on opposite sides of u/v. With the baseline small enough, the residual moment vector lies strictly between their two positive rays. Solve the invertible two-by-two linear system: both coefficients are positive. Add these bumps to the baseline.

Then h-h0 has zero endpoints and zero J_w. Apply Theorem 1 to approximate h-h0 uniformly by T(w^4 R)/w. With error less than min(h)/2, P=P0+T(w^4 R) after the first adjustment has P/w>0 everywhere and the original arithmetic triple. This is a constructive existence argument using the ODE and Bernstein rounding, not an appeal to lattice search.

For the required natural Bernstein coefficients, let H=P/w in Z[t], strictly positive on the closed interval. Its normalized Bernstein coefficients of degree N converge uniformly (over j) to H(j/N) as N grows, by the formula for the coefficient of t^k, (j)_k/(N)_k (zero for j<k). Hence all are eventually positive. The corresponding *unnormalized* coefficients are integers, since t^k=sum_{j=k}^N binom(N-k,j-k)t^j(1-t)^(N-j). Multiplication by w shifts the indices and increases the degree by two; the resulting coefficients are nonnegative integers and not all zero. Finally e0+g0>=3 on [0,1], so 3 integral P <= E(P)+G(P)=u+v. This proves Theorem 2.

## 6. Exact classification of the infinite-certificate claim in handoff v4

**Theorem 3.** Claude's S5 (existence of positive Bernstein certificates with 7 integral P tending to zero) holds if and only if one of the following is true:

(i) 1,e,pi are Q-linearly independent;
(ii) there is a nontrivial relation A e+B pi in Q with integers A,B and 1/4 < -B/A < e/2.

Since e and pi are individually irrational, A,B in any nontrivial relation are nonzero, and any two such relations have proportional coefficient pairs. Thus the slope in (ii) is well-defined if a relation exists.

Necessity: For every nonzero positive Bernstein certificate P, its integrals u=E(P), v=G(P) are strictly positive, with ratio strictly between 1/4 and e/2. If integral P tends to zero, then u,v tend to zero. If Ae+Bpi=C/D is rational, A u+B v=q C/D+A m+B n belongs to (1/D)Z, so for sufficiently small u,v it equals zero exactly. This forces u/v=-B/A, which must lie in the open interval.

Sufficiency in case (i): By Kronecker's theorem, the orbit k(e,pi) modulo Z^2 is dense. With M=384, choose integers k,m',n' so M(k e+m',k pi+n') lies in the open cone K and has sum as small as desired. Set (q,m,n)=M(k,m',n'). Section 4 gives a polynomial P0 with this triple. Apply Theorem 2 to lift to a positive Bernstein certificate with the same moments and the required small bound. The degree can be made unbounded by degree elevation.

Sufficiency in case (ii): Write Ae+Bpi=C/D, with D>0. Use q=M D |B| k. Put s=D sign(B) k e. Since e is irrational, choose integers k,l with delta=s-l arbitrarily small and of either prescribed sign. Then qe=M B s, qpi=M(sign(B) k C-A s). Choose m=-M B l, n=-M(sign(B) k C-A l). The moment pair equals (M B delta,-M A delta). Choose the sign to make both coordinates positive; its ratio is -B/A in the allowed interval, and the pair can be arbitrarily small. Invoke sections 4–5 again.

In particular if e+pi is rational, A=B=1 and the required slope is -1, so S5 fails, as expected. The theorem also explains why S5 is not just a generic short-vector problem: it requires excluding all rational relations with slopes outside the interval, not just the specific sum relation. This does not prove any new independence statement about e,pi. Nor does it show that a relation outside the interval actually exists.

## 7. Consequences and limits

The weighted closure theorem resolves the question of whether the trivial lattice can approximate away the unwanted shape of a signed certificate while preserving each arithmetic coordinate. It can, with the exact two-moment and endpoint constraints. In particular, once a sufficiently small pair of positive individual moments is found, finding nonnegative Bernstein coefficients is no longer an additional mathematical obstruction; there is an existence proof and a rounding procedure. No quantitative bound on the resulting degree is given, and the procedure may be expensive.

The remaining task is Diophantine, not a positive-polynomial construction. Theorem 3 is strictly more informative than merely saying that S5 implies irrationality. It identifies exactly which possible rational relations would preclude this particular construction. Proving the exact original theorem still requires a new result excluding the relation e+pi in Q. The density argument does not provide it.

The symbolic script `check_operator.py` and `output.txt` verify the algebra, endpoint identities, and determinant 384; they do not constitute proof checking of Theorems 1–3. No Lean verification was performed.

## 8. Corollary: exact unweighted closure of the full endpoint-zero lattice

Let X_0={f in C[0,1]: f(0)=f(1)=0}. Repeating Theorem 1 without division by w gives closure {T(w^4 R):R in Z[t]}=ker(J|X_0): approximate f by smooth compactly supported functions with the two moments corrected, solve the same ODE, and use the same integer rounding. Therefore

closure(Gamma_0) = {f in X_0: J(f) in closure(J(Gamma_0))}.

Necessity is continuity. For sufficiency, choose P_j in Gamma_0 with J(P_j) tending to J(f). Add real linear combinations of two fixed compactly supported bumps to f to make f_j with J(f_j)=J(P_j) and f_j tending uniformly to f. Apply the unweighted zero-moment density statement to f_j-P_j, then add back P_j. In particular Gamma_0 is uniformly dense in X_0 if and only if 1,e,pi are Q-linearly independent: independence gives density of the image using the contained lattice 384 Z^3 and Kronecker, whereas any rational relation Ae+Bpi=C/D forces A E(P)+B G(P) in (1/D) Z, a closed proper restriction on X_0. Thus the full uniform-density proposal is equivalent to the stronger joint linear independence question, not merely to the absence of the single relation e+pi in Q (unless one can exclude all other relations separately).

## 9. Unconditional existence of arbitrarily small informative signed certificates

For every epsilon>0 there exists P in Gamma_0 with phi(P)=(q,m,n), q nonzero, and ||P||_infty<epsilon. This is unconditional and is a different statement from the existence of positive certificates.

Proof: simultaneous Dirichlet approximation supplies, for every integer K>=2, integers 1<=k<=K^2 and m',n' with |ke+m'|, |k pi+n'|<=1/K. Put (q,m,n)=384(k,m',n'). Section 4 gives P0 with this triple. Use the two fixed compactly supported bumps with invertible moment matrix to construct f with J(f)=J(P0) and ||f||_infty<=C/K, for an absolute constant C depending only on the fixed bumps. By section 8, f-P0 is uniformly approximable by exact zero-coordinate integer corrections T(w^4 R). Choose error <=1/K. The resulting P has q nonzero and norm <=(C+1)/K. Since e is irrational, a bounded set of nonzero q cannot give moment errors tending to zero, so these q are necessarily unbounded along a sequence.

This shows that the finite-degree observation that all short signed solutions have q=0 cannot be elevated to a qualitative asymptotic obstruction. It gives no contradiction if e+pi is rational: for all sufficiently small signed certificates the total form is then exactly zero, even though q is nonzero and the separate moments need not vanish. Positivity remains the decisive issue. No quantitative degree bound follows from this construction.
