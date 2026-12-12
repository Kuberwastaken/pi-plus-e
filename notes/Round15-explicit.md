# Round 15 / explicit — explicit families in the two-kernel setting

**NOT PROVED.** No family below satisfies C1, C2 or C3 with a proof. Every table is finite and proves nothing about π + e.

Setting: Λ(A, P0) = ∫₀¹ e^t A + ∫₀¹ P0/(1+t²) = X·e + Y·π + Z, X = α(A), Y = P0(i)/4, R = e^t(1+t²)A + P0.

## 0. Files (all in /home/claude/hunch/r15/explicit/)

| file | content |
|---|---|
| `core.py`, `pik.py` | exact functionals: α, β, (1+t²)-adic digits, ∫₀¹ P/(1+t²)^(c+1) = rat + y·π + τ·ln 2 (checked against quadrature to 1e-40) |
| `baseline.py` → `baseline_out.txt`, `baseline_long.txt` | Task 1 |
| `rigid.py` → `rigid_out.txt` | Task 2(a): Hermite–Padé with the ±i conditions built in (unique solution, no search) |
| `freemult.py` → `freemult_out.txt` | Task 2(a): free multipliers, exact image lattice |
| `generic.py` → `generic_out.txt` | what lattice reduction returns once the image is Z³ |
| `kernels.py` → `kernels_out.txt` | Task 2(b),(c): kernels t^a(1−t)^b/(1+t²)^(c+1) |
| `rigidc.py` → `rigidc_out.txt` | Task 2(c): pole of order c+1 (π-coefficient through the residue of a c-jet) |
| `contour.py` → `contour_out.txt` | Task 2(c): the three contour identities, checked numerically |
| `product.py` → `product_out.txt` | Task 2(d): family with X = Y exactly and proved smallness |
| `lemmaB.py` → `lemmaB_out.txt` | divisibility lemma for flat kernels |
| `task4.py` → `task4_out.txt` | Task 4 |
| `SameSide.lean` | compiled (axioms: propext, Classical.choice, Quot.sound): reduction theorems for the product family. It is a reduction, not a proof; `check.sh` not applicable (no `PiPlusE_main`). |

## 1. Baseline (Task 1) — reproduced, with two corrections

R = c_n R_n + c_{n+1} R_{n+1}, deg c ≤ 1. The solution is unique up to scale: c_{n+1} = (2·i^k·Q_n(i)) read as a + bt, c_n = −(2·i^k·Q_{n+1}(i)).
Casoratian Q_{n+1}P_n − Q_nP_{n+1} = 2(−1)^{n+1}·t^{2n+1} (checked exactly, n ≤ 60). Padé identity and Λ checked by quadrature (n ≤ 6, error < 1e-55).

Corrections to the coordinator's description:
* the primitive solution has **Y = 1/2** (P0(i) = 2), so an integer form needs a factor 2 and the denominator of ρ (D ≈ lcm(1..n+2));
* **X ≈ ((2n)!/n!)²·n^(−O(1))**, the square of what was stated (the multipliers themselves have size (2n)!/n!).

| n | Y | log10 X | log10 (2n)!/n! | log10 D | Λ | n·Λ | raw score log Λ / log(X−Y) | score after clearing D |
|---|---|---|---|---|---|---|---|---|
| 3 | 1/2 | 1.98 | 2.08 | 0.78 | +0.2824 | 0.847 | −0.277 | +0.083 |
| 4 | 1/2 | 4.47 | 3.23 | 1.48 | −0.2256 | 0.902 | −0.145 | +0.140 |
| 6 | 1/2 | 9.69 | 5.82 | 2.32 | −0.1608 | 0.965 | −0.082 | +0.127 |
| 8 | 1/2 | 15.42 | 8.72 | 2.80 | −0.1249 | 0.999 | −0.059 | +0.104 |
| 10 | 1/2 | 21.59 | 11.83 | 3.84 | −0.1021 | 1.021 | −0.046 | +0.112 |
| 12 | 1/2 | 28.11 | 15.11 | 4.96 | −0.0864 | 1.036 | −0.038 | +0.118 |
| 20 | 1/2 | 56.76 | 29.53 | 7.46 | −0.0534 | 1.068 | −0.022 | +0.096 |
| 40 | 1/2 | 139.33 | 70.94 | 16.14 | −0.0273 | 1.093 | −0.011 | +0.094 |
| 60 | 1/2 | 231.09 | 116.91 | 25.57 | −0.0184 | 1.101 | −0.0075 | +0.093 |

Growth law: |Λ| ≈ 1.1/n, Y = 1/2, X ≈ ((2n)!/n!)². C3 needs score < −1; the raw score tends to 0⁻ like −ln n/(2n·ln(4n/e)) ≈ −1/(2n), and it is positive once ρ is made integral. Full table for n ≤ 12 in `baseline_out.txt`.

## 2. Task 2(a): rigid Hermite–Padé with the conditions at ±i

Problem: deg A ≤ p, deg P0 ≤ q, R = e^t(1+t²)A + P0 = O(t^(p+q)), Im P0(i) = 0. One-dimensional solution space.

**Integral representation (verified, `rigid.py verify`).** G := (1+D)^(q+1)[(1+t²)A] = t^(p−1)·g(t) with deg g ≤ 3, and

    R(t) = t^(p+q)/q! · ∫₀¹ (1−x)^q x^(p−1) g(tx) e^(tx) dx,     4Y = R(i),
    e^t(1+t²)A(t) = (1/q!) ∫_{−∞}^t (t−s)^q e^s G(s) ds,          X = α(A).

So Y is a Beta integral of G over [0, i] (size (p−1)!·q!/(p+q)! · |g| / q!) and X is a Gamma integral of the same G over (−∞, 1]
(size (p+q)!/q! · |g|). Hence, independently of g,

    **X / Y ≍ (p+q)!² / (p!·q!)   up to a factor polynomial in p+q.**

Measured residual log10(X/Y) − log10((p+q)!²/(p!q!)):

| (p,q) | log10 X | log10 Y | log10 X/Y | residual | log10 Λ/Y | raw C3 score | after clearing D |
|---|---|---|---|---|---|---|---|
| (4,6) | 7.15 | −0.60 | 7.75 | −1.13 | −0.85 | −0.20 | +0.037 |
| (8,10) | 18.41 | −0.60 | 19.01 | −1.43 | −1.12 | −0.093 | +0.064 |
| (12,14) | 31.38 | −0.60 | 31.98 | −1.61 | −1.28 | −0.060 | +0.092 |
| (24,26) | 76.05 | −0.60 | 76.65 | −1.91 | −1.57 | −0.029 | +0.089 |
| (40,42) | 143.56 | −0.60 | 144.16 | −2.14 | −1.79 | −0.017 | +0.088 |
| (12,60) | 114.20 | −0.60 | 114.80 | (law 117.1) | −1.57 | | +0.158 |
| (60,12) | 185.79 | 71.34 | 114.45 | (law 117.1) | −2.31 | | +0.372 |
| (2,60) | 85.48 | −0.60 | 86.08 | (law 88.8) | −1.49 | | +0.201 |
| (60,2) | 164.83 | 79.24 | 85.59 | (law 88.8) | −1.65 | | +0.471 |

Y can be made large (p ≫ q gives Y ≈ 10^79) but X/Y does not move: the imbalance is symmetric in (p,q) and factorial in every shape.
Multiplying by (1−t)^(4b) (Y ↦ (−4)^b·Y, Λ/Y geometric) makes X/Y worse: (24,26), b = 24: log10 X/Y = 225.7, Λ/Y = 10^(−55.7), score +0.029.

Scores for this (the best closed-form pointwise-small family): **C1 gap** |X−Y|/|Y| ≍ (p+q)!²/(p!q!) → ∞; **C2** infeasible (X − Y is not bounded, let alone fixed);
**C3 exponent** → 0 (raw: 0⁻ like −1/(2n); integral form: ≈ +0.09), need < −1. Nothing moves in the right direction.

## 3. Task 2(a): free multipliers and lattice reduction — the family is everything

c_n, c_{n+1} ∈ Z[t] of degree ≤ k. Structure (exact): solutions = Z·(baseline) ⊕ (1+t²)·(c̃_n, c̃_{n+1}); the second summand consists of pure
e-forms (Y = 0). Exact image of the solution lattice in (X, Y, Z)-space intersected with Z³ (`freemult.py`):

| n | k=2 (rank 3) | k=3 | k=4 | k=6 | k=8 |
|---|---|---|---|---|---|
| 2 | index 7 | **1** | 1 | 1 | 1 |
| 3 | 27 | **1** | 1 | 1 | 1 |
| 4 | 11 | **1** | 1 | 1 | 1 |
| 6 | 225 | 5 | **1** | 1 | 1 |
| 8 | 133 | 7 | 7 | **1** | 1 |

Index 1 means **every integer triple (X, Y, Z) occurs**. "Minimise |X − Y| by lattice reduction inside the family" is therefore the same computation as
reducing the lattice of all forms in (1, e, π); there is no closed form to recognise because nothing depends on n any more.
What reduction returns (`generic.py`): exponent log|Λ|/log|X−Y| ≈ −2.0 at every height 10^4 … 10^48, and for C2 with d = 1 values such as
‖−2θ + e‖ = 1.5e-3, ‖783θ + e‖ = 1.3e-6, ‖890331964983θ + e‖ = 1.2e-13. These "satisfy" C2 and C3 numerically and prove nothing
(under H they stop at 1/b with b > 10^250). With d fixed and Y fixed, Λ mod 1 = Yθ + d·e mod 1 does not depend on n at all.

Underlying fact: ∫e^tA depends on A only through (α, β) and ∫P0/(1+t²) only through (P0(i), ρ). A family is a sequence of integer triples;
the polynomials can only contribute a proof of an inequality.

## 4. Task 2(b),(c): kernels, poles, contours

* Single kernel K = t^n(1−t)^n against e^t + 4/(1+t²): X factorial, Y = 2^(n/2): n = 40: log10 X = 118.6, log10 Y = 6.0, D·Λ = 10^5.1 (diverges), score +0.034.
* **Lemma B (gap principle).** (1−t)^b | A ⇒ b! | α(A); t^a | A ⇒ a! | β(A) (300 random checks in `lemmaB.py`; proof: A^(k)(1) = k!·[(t−1)^k]A).
  So in any flat family R = t^a(1−t)^b(e^t(1+t²)A1 + P̃): X = 0 or |X| ≥ b!, while 4Y = Re(i^a(1−i)^b P̃(i)) is only forced to be divisible by 2^⌊b/2⌋.
* Hermite e-side alone (A = t^n(1−t)^n/n!): exponent −log|Λ_e|/log X = 1.145, 1.069, 1.034, 1.017 at n = 8, 16, 32, 64 (→ 1⁺: pure e-forms sit exactly at the bar).
* Real π-kernels t^a(1−t)^b/(1+t²)^(c+1): the ln 2 term vanishes for **all** shapes with a + b = 2c (288/288 tested) and for the classical c = 0 pattern.
  π-coefficient and decay are geometric, and D·I **diverges** in every shape tested: (n,n,n): n = 48, log10 Y = 42.2, log10 I = −33.8, log10 D·I = +6.1;
  (4n,4n,0): n = 24: +19.1; (2n,4n,3n): n = 48: +11.8. κ = −log|DI|/log|Y| ∈ [−0.24, −0.10] at the largest sizes (the positive κ at tiny sizes are accidents).
  (Literature, from memory, not measured here: complex kernels give κ = 1/(μ−1) ≈ 0.16.)
* Pole of order c+1 (`rigidc.py`): Y now sees the c-jet of R at i. X/Y drops only geometrically: (24, ·): log10 X/Y = 76.7, 70.8, 67.5, 63.0 for c = 0, 6, 12, 24. Still factorial.
* Contours (`contour.py`): ∫_1^i e^z f dz with the e^i-free condition equals −2e·G(1) (no π); Gaussian kernels on [0,i] split into two real forms;
  winding adds 4πk·B(i). None produces a π-coefficient of factorial size. π enters only through a residue of a rational kernel, e only through endpoint values of e^z·polynomial: the form is a direct sum.

**Growth law for (b),(c):** every closed-form π-side has Y_n ≈ C^n (geometric); every closed-form small e-side has X_n ≥ 1/|Λ_e| (factorial). They are never commensurable inside one closed formula.

## 5. Task 2(d): a family with X = Y exactly and proved smallness (the only one found)

e = [2; 1,2,1, 1,4,1, …], a_{3m−1} = 2m; i = 3m−2; δ_i = q_i e − p_i. π-convergents P_j/Q_j, δ′_j = Q_jπ − P_j.

    Λ = q_i Q_j (π+e) − (p_i Q_j + q_i P_j) = Q_j δ_i + q_i δ′_j,     X = Y = q_i Q_j,     |Λ| < Q_j/q_{i+1} + q_i/Q_{j+1}.

* j := largest index with Q_j ≤ q_{i+1}/√(2m) gives **|Λ| < 2/√(2m) → 0 unconditionally** (both ‖qe‖ and ‖qπ‖ are < 1/√(2m) for q = q_iQ_j:
  the product of an e-denominator and a π-denominator keeps both errors small along e's large partial quotients; only the quality exponent is lost).
* If some Q_k lies in the window [q_i/ε, ε·q_{i+1}] then j = k and j = k−1 both give |Λ| < 2ε, and one of them has sign δ′_j = sign δ_i, so Λ ≠ 0.
* Lean (`SameSide.lean`, compiled): `irrational_pi_add_e_of_same_side`, `window_bound`, `product_form`, `irrational_of_nonzero_small_forms`.

**Honest status: this is the Round-14 end state S6 again** (`EndState.irrational_pi_add_e_of_fract`: a simultaneous denominator q with both errors on the
same side), with the cone condition dropped and with an explicit q = q_iQ_j. Smallness of a simultaneous denominator is free (Dirichlet); the sign condition is the whole content.
What is added here: the e-half is closed-form, and the sign condition is reduced to a window condition because two consecutive π-convergents lie on opposite sides.

So: **π + e is irrational if infinitely many windows [q_i/ε_m, ε_m q_{i+1}] (ε_m → 0) contain a denominator of a convergent of π.**
This is a statement about the continued fraction of π alone, but it is not new information: under H, π = a/b − e is a Möbius image of e, its expansion is
Hurwitzian, the shadow convergent (aq_i − bp_i)/(bq_i) has denominator < q_i/ε as soon as ε < 1/b, and its partial quotient ≈ 2m·g²/b² jumps over the window. Consistent, no contradiction.
Measured (π's expansion from digits, 7008 terms): 968 of 1000 windows (ε = m^(−1/4)) are hit; certified non-zero values

| m | 50 | 100 | 300 | 600 | 1000 |
|---|---|---|---|---|---|
| λ_m = min same-sign \|Λ\| | 4.5e-2 | 1.0e-3 | 2.4e-2 | 1.4e-2 | 1.1e-2 |
| log10 X = log10 Y | 187 | 433 | 1586 | 3536 | 6336 |

median λ_m·√(2m) = 1.25–1.30 on all three ranges; smallest value for m ≤ 1000 is 9.95e-4, which excludes b ≤ 1004 (Round 8 has b > 10^250).
Growth law: λ_m ≈ 1.3/√(2m) while X = Y ≈ exp(c·m·log m): a C1 family with gap 0 and Λ → 0, whose non-vanishing for infinitely many m is unproved.
To prove it one needs rational approximations P/Q of π, on a prescribed side, with Q·‖Qπ‖ = o(log Q/log log Q) at the scales Q ≈ q_i·m^(±1/4).
Explicit approximations of π have ‖Qπ‖ ≈ Q^(−0.16) at best; the requirement is Q^(−1+o(1)). Missing factor ≈ Q^0.84.

## 6. Task 4: the classical obstruction for K_n ≈ q·g, g = e^(−t)(θ − 3 − t² + 4t − 4·arctan t)

Exact facts (sympy): g^(k)(0) = (−1)^k(θ − σ_k) with σ_k ∈ Z, σ = 3, 3, 5, 17, 47, 7, −383, 1189, 18171, −68949, …;
g(1) = 1, g′(1) = −1, g″(1) = 1, **g‴(1) = −1 − 2/e**, g⁗(1) = 1 + 8/e.

* Taylor at 0, degree N: q(θ − σ_k)/k! ∈ Z for k ≤ N. Hence b | q, and (θ-free) k!/gcd(k!, σ_{k+1} − σ_k) | q for k < N: T_N | q with T_N ≈ N!/10^4.
* Two-point Hermite: only 3 jets at t = 1 are rational; from the 4th on the jet is in Q + Q·e^(−1) with non-zero e^(−1) part, no integer q works. Table uses N−2 jets at 0 and 3 at 1.
* Bernstein with nodes k/N: q·g(k/N) involves e^(−k/N) and arctan(k/N); no divisibility condition on q makes it integral. With rounding (Kantorovich) the rounding error is O(1/N) but
  the approximation error is q·‖g − B_N g‖ ≈ 0.293·q/N and the endpoint defect is dist(q(θ−3), Z).

| N | log10 T_N | log10 N! | Taylor sup error | log10(q_min·err) | Hermite(N−2,3) error | log10(q_min·err) | Bernstein error | N·err |
|---|---|---|---|---|---|---|---|---|
| 4 | 0.00 | 1.38 | 4.3e-1 | −0.37 | 1.5e-2 | −1.83 | 6.8e-2 | 0.273 |
| 8 | 2.56 | 4.61 | 9.4e-2 | 1.53 | 4.0e-4 | −2.92 | 3.5e-2 | 0.283 |
| 16 | 10.64 | 13.32 | 4.2e-2 | 9.26 | 1.7e-5 | 2.54 | 1.8e-2 | 0.288 |
| 32 | 32.12 | 35.42 | 2.0e-2 | 30.42 | 8.8e-7 | 21.68 | 9.1e-3 | 0.291 |
| 64 | 85.20 | 89.10 | 9.7e-3 | 83.18 | 4.9e-8 | 72.53 | 4.6e-3 | 0.293 |

(q_min here is the θ-free part T_N only; the true requirement also contains b.) Laws: Taylor error ≈ 0.6/N (arctan has radius 1), Hermite ≈ N^(−4),
Bernstein ≈ 0.293/N; forced divisor ≈ N!. So q·error ≥ N!/N^4 → ∞ for the interpolants, and Bernstein needs N > 0.29·q ≥ 10^249 and still leaves dist(qθ, Z).
The only obstruction that survives all three is the endpoint value K(0) ∈ Z against q(θ − 3): the error is ≥ dist(qθ, Z), which is the problem itself.

## 7. Summary of scores

| family | closed form? | C1 gap X−Y | C2 (fixed d) | C3 exponent (need < −1) | smallness proved? |
|---|---|---|---|---|---|
| baseline | yes | ≈ ((2n)!/n!)² | no | → 0⁻ (−0.0075 at n = 60); +0.09 integral | yes, 1.1/n |
| rigid HP (p,q) | yes (3×4 system) | ≈ Y·(p+q)!²/(p!q!) | no | → 0 | yes |
| rigid HP × (1−t)^(4b), pole order c+1 | yes | worse / geometrically better | no | → 0 | yes |
| free multipliers, k ≥ 3…6 | no (image = Z³) | anything | anything | −2 numerically | no: Λ ≡ Xe + Yπ mod 1 |
| product q_iQ_j (= S6 with explicit q) | half (π's convergents) | **0** | — | — | **yes, 2/√(2m)**; non-vanishing (same side) unproved |

## 8. Lead

None inside this direction. The one construction with X = Y and proved smallness reduces to near-optimal one-sided rational approximations of π at
scales fixed by e's convergents; explicit π-approximations miss that by a factor Q^0.84.
