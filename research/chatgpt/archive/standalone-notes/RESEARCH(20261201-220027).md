# Round 23: local specialization and cyclotomic descent

Status: no proof of the irrationality of pi + e. No new Lean kernel verification. The results below are mathematical deductions from the cited E-function theorems, not claims of novelty or closure of the main gap. The new research task is scheduled hourly; this is a record of the current pass, not a continuously running computation.

## 1. Local ramification for rational exponential arguments

Let A_p be the ring of values f(1) of rational-coefficient E-functions whose p-adic Taylor radius exceeds 1. The Round 18 zero-transfer argument gives a ring map epsilon_p:A_p -> Q_p. It uses the Andre-Beukers division theorem for a complex algebraic zero, and the existence of an annihilating differential operator ordinary at the nonzero algebraic point: a pole of f(z)/(z-1) in the p-adic disk would have a strictly highest-order pole in the highest derivative, impossible at an ordinary point.

For nonzero alpha in Q, put h=1 for odd p and h=2 for p=2, and d=p^max(0,h-v_p(alpha)). Then the least degree of a monic polynomial over A_p vanishing at exp(alpha) is d.

Proof: exp(d alpha) belongs to A_p. If d>1, set u=exp_p(d alpha); v_p(d alpha)=h. For odd p, v_p(u-1)=1, so (X+1)^d-u is Eisenstein at p. For p=2, u=5 mod 8. The polynomial X^2-u is irreducible. Inductively, if X^(2^j)-u is irreducible with root beta, then Norm(beta)=-u, nonsquare in Q_2 (it is 3 mod 8). Thus beta is not a square in Q_2(beta), and taking its square root doubles the degree. This proves X^d-u irreducible. The case d=1 is immediate. If a monic polynomial P of lower degree over A_p vanished at exp(alpha), its resultant with X^d-exp(d alpha) would vanish. Apply epsilon_p; the specialized P is still monic of lower degree and has zero resultant with the irreducible polynomial X^d-u, a contradiction.

In fact A_p intersect Q(exp(alpha)) = Q[exp(d alpha),exp(-d alpha)]. Here is a proof relying additionally on the phase embedding from Fischler-Rivoal (2026) and Mahler's p-adic exponential transcendence theorem. Write an element of the intersection as R(exp(alpha)) with R rational over Q. Write R(X)=sum_{j=0}^{d-1} X^j R_j(X^d), where R_j are rational over Q. Use a resultant with X^d-exp(d alpha) and the polynomial numerator of R(X)-R(exp(alpha)), then apply epsilon_p. There exists v in an algebraic closure of Q_p with v^d=u and R(v) equal to the specialization of the original element. The denominators do not vanish, because u is transcendental over Q by Mahler and hence so is v. The basis 1,v,...,v^(d-1) over Q_p forces R_j(u)=0 for j>0. Transcendence of u gives R_j=0 for j>0. Thus R is a rational function of X^d. The complex phase embedding sends exp(d alpha) to exp(d alpha z), with the original E-value mapping to an entire exponential polynomial. Consequently the reduced rational function of exp(d alpha z) cannot have a pole at any nonzero complex argument, all of which exp(d alpha z) attains. Its denominator is therefore a monomial; it is a Laurent polynomial. Reverse inclusion follows from the convergence radii of exp(+-d alpha z).

Under H: pi+e=r in Q, the least monic degree of pi over A_p is d_p=p for odd p and 4 for p=2. The least monic degree of the positive real root (r-pi)^(1/m) is p^(h+v_p(m)). These are conditional restrictions, not contradictions.

## 2. A cyclotomic Galois-descent obstruction

For a number field L, let E_L be the ring of values at 1 of E-functions with Taylor coefficients in L. Then E_L intersect Qbar = L. Indeed, if f(1)=a is algebraic, (f-a)/(z-1) is an E-function by the division theorem. For every sigma fixing L, conjugating its Taylor coefficients gives an entire E-function satisfying (z-1) h^sigma=f-sigma(a). Evaluate at 1: a=sigma(a), so a belongs to L. The same argument explains the well-defined Galois action on E-values.

Assume H and write zeta_n=exp(2 pi i/n), U_n=exp(2 i e/n), n>=3. Euler's identity gives U_n=zeta_n^(-1) exp(2 i r/n). For every number field L containing i, we therefore have

    U_n belongs to E_L  iff  zeta_n belongs to L.

Proof: the exponential on the right is an E-unit over Q(i), so multiplication by its inverse and the algebraic-intersection theorem give necessity. The displayed identity gives sufficiency. In particular U_3 would not belong to E_{Q(i)}, even though its natural iterated-exponential expression exp((2i/3) exp(z)) has Taylor coefficients in Q(i). A contradiction would follow from an independent descent theorem placing this value in E_{Q(i)} whenever it is an E-value. No such theorem was proved. The defining iterated exponential is not an E-function; the coefficient field of an arbitrary entire representation of a number does not determine the coefficient field of an E-function representation. Do not assume it does.

## 3. A residue-level variant

For any prime p>=5 not dividing the denominator of r, take lambda=2ip/3. Under H, U=exp(lambda e)=zeta_3^(-p) exp(lambda r) is a value of an E-function over L=Q(i,zeta_3) with p-adic radius exceeding 1 at any chosen place over p. The zero-transfer argument applies over L as well, with evaluation in its p-adic completion. The residue of its specialization is zeta_3^(-p), a nontrivial cube root of unity. On the other hand, in an algebraic closure of Q_p take v satisfying v^p=exp_p(p), so v is a unit; exp_p(lambda v) converges and has residue 1. On the rational exponential subfield Q(e), e can be sent to v because v is transcendental over Q; the earlier specialization agrees on the Laurent subring Q[e^p,e^-p]. A comparison theorem identifying even the residues of these two expressions would yield a contradiction.

Gap: the E-function specialization theorem does not compare this nested exponential to exp_p(lambda v). Ordinary analytic convergence over each completion does not supply that comparison. This is not a proof or a proved intermediate bridge. The residue condition is a narrower research question than a full transfer theorem, but it may be just as difficult as the original problem.

## 4. Routes checked and limitations

* The E/G mixed-function division conjecture still does not cover products of Gaussian tail functions. No new valid lifting argument was found.
* Compact polynomial-chain exponential-period results do not automatically cover logarithmic or circle periods: polynomially parametrized compact chains with polynomial phase and amplitude are not arbitrary semialgebraic domains or rational forms.
* No applicable theorem on nested exponentials or the p-adic compatibility needed above was found.
* Claude's generic approximation-theory obstruction does not prove impossibility of estimates specific to pi; it does exclude deductions from approximation properties invariant under rational affine transformations alone.
* Do not rerun finite denominator checks or count conditional restatements as progress toward the exact theorem.

Sources: Fischler-Rivoal, Values of E-functions are not Liouville numbers (2024), section on Galois action; Fischler-Rivoal, The ring of values of E-functions is not a field, https://arxiv.org/abs/2610.16603 ; earlier mixed arithmetic Gevrey paper https://arxiv.org/abs/2301.13518 ; Round 18 specialization argument and Mahler's p-adic transcendence theorem.

Runtime: no lean or lake executable found. No working independent-subagent tool is exposed in this chat. No new kernel proof or axiom audit. Main objective remains `Irrational (Real.pi + Real.exp 1)` without custom axioms or trust escapes.
