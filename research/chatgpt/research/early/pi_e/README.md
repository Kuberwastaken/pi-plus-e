# π + e: partial results, not a proof of irrationality

The full target is `Irrational (Real.pi + Real.exp 1)`. It remains open in the sources checked. Neither the finite denominator bounds nor the general certificate criteria prove the full target.

## Contents and validation

* `PiPlusE.lean` — Draft Lean 4 source with a general unimodular interval lemma, a finite exclusion from existing mathlib bounds, and the small-form/determinant reductions. The target and the unresolved certificate statement are definitions of propositions, never assumed as axioms. No proof placeholders. The source includes dependency-audit commands. **Not kernel-checked:** neither Lean nor elan is installed in the execution container, and the GitHub installation attempt failed at DNS resolution. The relevant mathlib theorem signatures were checked against its documentation. Compilation errors may remain.
* `certificate.py` — Executed exact rational arithmetic search for progressively sharper finite denominator exclusions, without floating point. It uses classical analytic identities (not themselves formalized in this script). The arithmetic certificate is verified separately from the search.
* `certificates.json` — The exact integer quadruples from the executed search. The largest tested bound has 359 digits. This is finite evidence, not an irrationality proof or a claimed record.

To test the Lean file, put it inside an existing mathlib project, then run `lake env lean PiPlusE.lean`. Treat any diagnostic as a failure until fixed. Audit the printed dependencies: standard Lean foundations are allowed, but no `sorryAx`, additional mathematical assumptions, or imported unproved statements. The full target must eventually be proved directly without hypotheses. For Python, run `python3 certificate.py --json certificates.json`.

## Why the finite certificate is valid

For a positive integer n, the alternating series for arctan(1/k) lies strictly between the n-term and (n+1)-term partial sums, for k>=2. Machin's identity is π = 16 arctan(1/5) − 4 arctan(1/239). For E_n = sum_{j=0}^n 1/j!, the positive exponential tail is strictly less than 1/(n n!), using the geometric majorant 1/(n+1)^j for n!/(n+j)! and strictness for j>=2. These give exact rational lower and upper bounds for π+e. If a/b < π+e < c/d, b,d>0 and bc−ad=1, any representation π+e=p/q with q>0 satisfies bp−aq>=1 and cq−dp>=1. Hence q=d(bp−aq)+b(cq−dp)>=b+d. All interval comparisons and determinant calculations are exact.

## Analytic research frontier

A sufficient certificate consists of two integer linear forms in x = π+e, `a_n x+b_n` and `c_n x+d_n`, both tending to zero, with nonzero determinant a_n d_n−b_n c_n at arbitrarily large n. Rationality forces both forms to vanish eventually (multiply by a hypothetical fixed denominator), contradicting the determinant condition. The determinant can prove nonvanishing without relying on a numerical residual. The missing part is a rigorously constructed infinite family with both estimates and nonzero determinant; choosing better rational approximations numerically does not establish it. The generic reduction is not a new result and does not itself make the conjecture easier. 

A crossed-approximation experiment explains why individual smallness is insufficient. Given e approximants A/B with B*|Be−A| tending to zero, choose an integer Q near sqrt(B/|Be−A|). Dirichlet approximation gives integers C,D with 1<=D<=Q and |Dπ−C|<=1/Q. Then BD(π+e)−AD−BC is bounded in absolute value by Q*|Be−A|+B/Q, which tends to zero. However, the constructed form may vanish; in fact it must vanish eventually if π+e is rational. Neither a second independent row nor a sign follows from this argument. (Euler's continued fraction for e supplies such a subsequence.)

Background: Runlong Yu, *Tail Criteria, No-Go Audits, and Apéry-Type Certificate Obstructions for the Irrationality of e+π*, arXiv:2606.17303. See also the existing bounds in `Mathlib.Analysis.Real.Pi.Bounds` and `Mathlib.Analysis.Complex.ExponentialBounds` and `Mathlib.NumberTheory.Real.Irrational`. This project makes no novelty claim for the reductions.
