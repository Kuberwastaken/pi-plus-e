# Round 13 — the arithmetic conditions solved in closed form (Lean), and ChatGPT's Frobenius structure checked

No proof of Irrational (π + e).

## New: a free family (Lean-verified, `PositiveKernel.lean`, namespace `FreeFamily`)
For EVERY real q and EVERY real polynomial U put
  L = (5X−1)U + (X²−1)U′,   G = (1+X²)²(X−1)L,   P_{q,U} = q + G + G′.
`integral_free`:   ∫₀¹ P_{q,U}(t)·(e^t + 4/(1+t²)) dt = q(π+e) − (q + 9U(0) + 5U′(0)).
`irrational_pi_add_e_of_free`:  if for every ε > 0 there are an integer q and an integer polynomial U with
  0 < P_{q,U} on (0,1) and P_{q,U} ≤ ε on [0,1], then π + e is irrational.
There is no arithmetic hypothesis left (the three conditions of Round 12 hold automatically: `free.py`, 200 random
cases). The proof is the fundamental theorem of calculus with the antiderivative
  (q + G)e^t + 4q·arctan t + 4(M + S),   M = (1+X)³(X−1)²U,  S = (1+X²)(X−1)L.
Axioms: propext, Classical.choice, Quot.sound.

What remains is a statement of real approximation theory: integer polynomials U such that the second-order
operator U ↦ G + G′ lands one-sidedly within ε of the integer −q on [0,1].
Equivalently U must approximate q·Φ, where Φ is the analytic solution of the same equation with right side −1;
Φ(0) = 1 − e + π/4 and Φ′(0) = 2e − π/4 − 2, so q must be a simultaneous denominator for e and π/4.

`free_search.py`: lattice search inside the free family finds positive members with certified bound
0.74 (deg U = 16), 0.054 (30), 0.0084 (36), 0.0037 (42). Weaker than the full lattice at equal degree, still decaying.

## ChatGPT Round 13 (Frobenius structure of the moment denominators) — verified independently
`verify_frob.py` (own code): 1345 checks of v_p(c_{j+1}) ≥ −⌊j/h⌋ and of p^k c_{hk+1} ≡ 4(−1)^{hk} f_k (mod p) for
p = 5, 7, 11, 13, j ≤ 260: no failure; the predicted zero blocks hold; log D_N tracks 2N log N + O(N).
Assessment: correct and a real structure, but (i) its own control (the measure (1+t)dν, whose transform is rational)
shows the same first-layer cancellations, so this layer cannot separate rational from irrational;
(ii) in the free family above there are no denominators at all, so the denominator structure of the single-measure
version is no longer on the critical path. The carry algorithm (best form 1.45) and the Rodrigues determinant
(+1375 at order 20) fail by its own tables.
