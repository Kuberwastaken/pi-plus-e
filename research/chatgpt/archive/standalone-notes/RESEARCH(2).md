# Round 13: Frobenius boundary structure of the mixed moment problem

**Status.** No proof of `Irrational (Real.pi + Real.exp 1)`; no new Lean kernel check. The exact lemmas below are mathematical derivations for independent review, not a claimed priority result. Experiments use Python rational arithmetic, SymPy prime enumeration, and mpmath where stated. The current environment has neither `lean` nor `lake`.

## 1. Definitions

Use the positive Stieltjes measure from Round 11 with support [0,1/4]:

- theta = e + pi, T = theta - 1.
- T = integral dnu(t)/(1+t).
- m_j = integral t^j dnu(t), all rational.
- C(P) = integral (P(t)-P(-1))/(1+t) dnu(t).
- c_j=C(t^j), c_0=0, c_{j+1}=m_j-c_j.
- D_N=lcm(denominators of c_1,...,c_N).

Set

```
A(z) = sum z^k/(2^(2k)*(2k)!)
B(z) = sum z^k/(2^(2k+1)*(2k+1)!)
E(z) = 2 B(z)/(A(z)-B(z))
G(z) = sum [4*(-1)^k/(2k+1)] * [2^(-2k-1)+3^(-2k-1)] z^k.
```

The moment generating series is `M(z)=E(-z)+G(-z)`. In particular

```
H(z) = sum_{j>=0} c_{j+1} z^j = M(z)/(1+z).
```

Here m_0=16/3. These series and all tests use exactly this normalization.

## 2. Exact Frobenius boundary theorem

Let p>=5 be prime and h=(p-1)/2. Work in the totally ramified extension Q_p(varpi), varpi^h=p, with residue field F_p. Write X=W^h. Define

```
S_p(X) = sum_{a>=0} (-1)^a X^((p^a-1)/(p-1)),
F_p(X) = 1/(2-S_p(X)) = sum_{k>=0} f_k X^k.
```

Then S_p=1-X S_p^p in characteristic p. The reduction of H(varpi W) modulo varpi is

```
4 F_p((-1)^h X) - 2 + (10/3)(1+X).
```

In particular, for all j>=0,

```
v_p(c_{j+1}) >= -floor(j/h).
```

For j=hk, the exact residue of p^k c_{hk+1} modulo p is

```
4*(-1)^(hk)*f_k - 2*[k=0] + (10/3)*[k=0 or k=1].
```

For k>=2 this is 4*(-1)^(hk)*f_k; for k=1 it is 10/3-4*(-1)^h.

**Proof.** Legendre's formula v_p(l!)=(l-s_p(l))/(p-1) gives the integrality of A(varpi W) and B(varpi W). For A, the valuation of its scaled coefficient at k>0 is s_p(2k)/(p-1)>0, so its reduction is 1. For B, the valuation is (s_p(2k+1)-1)/(p-1), zero exactly when 2k+1=p^a. The unit part of (p^a)! is (-1)^a modulo p: recursively remove the multiples of p and use Wilson's theorem on each complete block, then recurse on (p^(a-1))!. Also 2^(p^a)=2 modulo p. Thus B reduces to S_p(X)/2, and E reduces to 2 S_p/(2-S_p)=4 F_p-2. The denominator A-B has unit constant coefficient 1/2. For G, only k=0 and k=h can have valuation zero after scaling, because v_p(2k+1)<=2k/(p-1) with equality only for 2k+1=1 or p. For k=h, the scaled G coefficient reduces to (10/3)(-1)^h. Substituting -z, and dividing by 1+z, which reduces to 1, gives the displayed formula. For j divisible by h the coefficient is the rational number p^k c_{hk+1}, so reduction modulo varpi is its ordinary residue modulo p. QED.

## 3. Long blocks of exact leading denominator cancellations

For any p>=5, any a>=0, and any 0<=r<p^a,

```
f_{(2p-1)*p^a+r}=0 in F_p.
```

Consequently, throughout these blocks, with k=(2p-1)*p^a+r,

```
v_p(c_{hk+1}) >= -k+1.
```

**Proof.** For a series U=sum u_n X^n, define the Cartier operator Lambda_r U=sum u_{pn+r} X^n (0<=r<p). From S=1-X S^p and F=1/(1+X S^p),

```
F = sum_{r=0}^{p-1} (-1)^r X^r (S^r F)^p,
Lambda_r F = (-1)^r S^r F.
```

Polynomial division gives `S^r F=2^r F-sum_{j=0}^{r-1}2^(r-1-j) S^j`. Also `Lambda_r S^j=(-1)^r binom(j,r) S^r` for j<p, with value zero for r>j. Therefore V=span{F,1,S,...,S^(p-2)} is stable under every Cartier operator.

At the seed degree n=2p-1, S=1-X+X^(p+1)+O(X^(p^2+p+1)). To reach n with S^j for j<=p-2 would require one factor X^(p+1) and p-2 factors X, i.e. p-1 factors; it is impossible. The coefficient of F at n is the coefficient of `1/(1+X)+X^(p+1)/(1+X)^2`, namely -1-(p-1)=-p=0. Thus coefficient extraction at n annihilates all V. Apply an arbitrary sequence of a Cartier operators to F. Its coefficient at n equals the coefficient of F at p^a n+r for the corresponding base-p digits r. Every such coefficient is zero. QED.

This is a leading-layer cancellation, not a claim that v_p(c_{hk+1}) is improved by a quantity proportional to k. Higher precision is precisely the missing information.

## 4. Sharp global denominator growth

**Theorem.** `log D_N = 2 N log N + O(N)` as N tends to infinity. Logs are natural.

For p>11, put K=floor((N-1)/h). More precisely,

```
(1-2/p) K <= v_p(D_N) <= K.
```

**Proof.** The upper bound follows from Section 2. For the lower bound first prove that, for every integer K>=1, some f_m is nonzero with (1-2/p)K<=m<=K, m>=1. The identity Lambda_0 F=F gives f_{pn}=f_n. For 0<=n<p, f_n=(-1)^n. For n=ap+b<p^2, 0<=a,b<p, write g_b=(-1)^(a+b) f_{ap+b}. The Cartier formula and S=1-X+O(X^(p+1)) give

```
g_0=1,
g_b=2^b - sum_{j=0}^{b-1} 2^(b-1-j) binom(j,a),
g_{b+1}=2 g_b - binom(b,a).
```

When b<a the sum is empty and g_b nonzero. For a<=b<p the binomial coefficient is nonzero modulo p, so two consecutive zeros are impossible inside a block. The first element of each block is nonzero. Thus throughout 0<=n<p^2 there are no consecutive zero coefficients.

If K>=p^2, take its leading two base-p digits, t=floor(K/p^s) in [p,p^2). Either f_t or f_(t-1) is nonzero. Multiplying the corresponding index by p^s preserves its coefficient, and the resulting index m exceeds K-2p^s >= (1-2/p)K. For K<p^2 the same conclusion follows directly from no consecutive zeros or the fact f_K is nonzero for K<p. For p>11 the k=1 mixed residue is also nonzero, so Section 2 gives v_p(c_{hm+1})=-m for the chosen m>=1. This proves the local inequalities.

For p>11, the error from replacing v_p(D_N) with 2N/(p-1) is O(N/p^2+1). No such primes greater than 2N contribute. The sum of the errors weighted by log p is O(N), using convergence of sum log p/p^2 and the Chebyshev estimate sum_(p<=x) log p=O(x). The finitely many primes <=11 contribute only O(N) by coefficient valuation bounds from Legendre's formula and inversion of the series with unit constant term (multiply A-B by 2 at p=2). The arctangent denominators at 2 and 3 also have valuations O(N). Finally sum_(p<=x) log p/(p-1)=log x+O(1) (standard Mertens estimate). The claimed asymptotic follows. QED.

## 5. Why leading data are not sufficient

A useful rational control is nu'=(1+t)nu. It is positive on the same interval, has rational moments, and its transform at 1 is m_0=16/3, a rational number. Its functional coefficients are `c'_j=m_j-(-1)^j*m_0`. For p>=5 and k>=1,

```
p^k c'_(hk) = p^k c_(hk+1) mod p,
```

since m_j=c_(j+1)+c_j and the lower-degree coefficient has valuation greater than -k at j=hk. Therefore the rational control shares the leading finite-field cancellation blocks on a shifted degree grid. This is not an exact match of all coefficients or subleading data; it does show that positivity, factorial-size denominators and these leading gaps alone are insufficient as a general irrationality criterion.

## 6. Deterministic positive carry construction (S5)

Choose a positive integer-polynomial basis P_j of degree j (monomials, or t^a(1-4t)^b, a+b=j). Let gamma_j=C(P_j), D_j=lcm denominators of gamma_1..gamma_j, d_j=D_j/D_(j-1). Suppose x has denominator dividing D_j. Then choose

```
lambda_j = -(D_j*x)*(D_j*gamma_j)^(-1) mod d_j,
0<=lambda_j<d_j
```

when d_j>1, otherwise lambda_j=0. The inverse exists because every prime in d_j has its maximal denominator exponent in gamma_j. Then x+lambda_j gamma_j has denominator dividing D_(j-1). Start at degree N with lambda_N=d_N and descend. This gives exact positive kernels without LLL and can stop at a cutoff m, clearing only the residual denominator. It is useful as an arithmetic construction but does not make the low-degree corrections small enough: `carry.py` tests both bases through N=200, using rational uniform upper bounds. Best selected upper bounds are 10^0.9495 and 10^0.6416, not below 1. The actual forms are about 1.4504 and 2.1395 respectively. No numerical value of theta is used to choose weights. The selected forms, including exact coefficients and rational upper bounds, are in carry-certificates.json.

The missing step is to eliminate the low-degree correction or reduce its residual denominator without paying the factorial-scale full modulus. Ordinary pigeonhole yields signed relations, not positive zero-sums. The rational control above makes the same obstruction transparent.

## 7. Other new construction tests

### Power pushforward

For odd m, use `1/(1+t)=(sum_{j=0}^{m-1}(-t)^j)/(1+t^m)`, push the positively weighted measure forward by s=t^m. The support shrinks to [0,4^(-m)] while the functional coefficients become c_(mk). Exact local Smith calculations in `power_sparse.py` compare the necessary integral-lattice index with an upper bound on the Minkowski volume, for m=1,3,5,7,9. The index/volume ratio worsens (at degree 24, 3.095 for m=1 and 8.397 for m=9). This is a test of those sparse spaces, not an impossibility theorem for individual positive solutions.

### Shifted/sparse Hankel minors

For distinct nonnegative indices i_j, the matrix with entries `w_(i_j+i_k+s)=c_(i_j+i_k+s)+(-1)^(i_j+i_k+s) T` is positive definite. Its determinant is affine in T by the rank-one identity and strictly positive by the measure representation. `hankel_sparse.py` computes primitive integer forms exactly and evaluates them with high precision. Ordinary sparse indices, shifts, and indices near the p=5 Frobenius gap all worsen the score. The numerical logarithms are not interval-certified.

### Exact Rodrigues annihilation of the continuous component

One can remove the pi component from all but one row before building a determinant. For the representation pi=4 arctan(1), the continuous measure has moments 4/(2j+1). For the original representation use endpoints 1/4 and 1/9. With A=1 for the first case, or A in {4,9} for the second, set

```
R_(n,l)(t) = (4^n/n!) t^(1/2) (d/dt)^n [t^(n+l-1/2) product_A (1-A t)^n].
```

Coefficients are integers since 4^n binom(n+l+k-1/2,n) is integral. Integration by parts n times, using the endpoint vanishing, proves integral R_(n,l)(t) t^j dnu_G(t)=0 for every j<n. At 0 the boundary terms vanish even for l=0 because of the exponent n-1/2. Rows P_i=(1+t)R_(n,l), columns t^j, then have exactly the pure E moment entries; one row P_0=1 or R_(n,n-1) retains the sum. The determinant is affine in T. This is an actual removal of the G block, not a numerical smallness approximation. `rodrigues.py` verifies orthogonality exactly for every tested row, computes primitive forms and evaluates them with high precision through n=20. It nevertheless fails: for the single-interval case at n=8, log10|form|=163.574 (constant row), 178.880 (high row). At n=20 these are 1375.855, 1434.421. The two-interval version is worse. Nonvanishing for all n was not proved; this family has not produced small forms.

## 8. Next concrete open step

The newly available arithmetic information is the full first Newton-boundary reduction and its automatic zero blocks. To make progress toward S5, a higher-lift construction must exploit the exact coefficient arithmetic to simultaneously cancel denominators at many primes, with a cost controlled by the real positivity kernel. A one-layer zero does not provide that. A global counting argument using only the leading data is not justified, and the rational control supplies a counterexample to a generic claim.

## 9. Reproducibility

From this directory, run:

```
python frobenius.py
python denominators.py
python carry.py
python power_sparse.py
python hankel_sparse.py
python rodrigues.py
```

Each has a corresponding `*-output.txt` from the actual run. `local.py` contains the exact rational moment routine and local Smith elimination reused from Round 12. The tested Python runtime has no `lean`, `lake`, `flint`, or `fpylll`. The full mathematical proof is not available; these are auxiliary statements and tests only.
