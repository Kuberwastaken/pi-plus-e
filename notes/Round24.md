# Round 24 — new literature review, a Catalan-type determinant attempt, and why it stops at the E/G divide

**Status: no proof of `Irrational (π + e)`.** This round used two independent agents (a literature review and a
construction attempt) plus my own checks. Their reports reached me as text; the summaries below are mine, and the
construction numbers that matter were re-derived by me with separate code (`mine/`).

## 1. Literature review (to 2 Dec 2026)

**On the target: nothing.** No proof, announcement or serious partial result on π + e, π·e, π/e, e + log 2, or
Q-linear independence of 1, e, π. The only claims are in arXiv math.GM (Carella 2007.15000, 1706.08394; Foukzon
0907.0467) and are circular or unaccepted.

**No theorem of the needed type exists in any year**: none proves linear independence of 1, x, y with x an
E-function value and y a period. Every unconditional mixed statement is Siegel–Shidlovskii applied to
(period-like constant) = (E-value) − e^ρ·(value of a divergent series), with the last term uncontrolled. Closest:
Rivoal (2012), Cor. 2: Q(π, e, e·√π·erfc(1)) has transcendence degree ≥ 2.

**The 2026 wave is entirely on the period side**: μ(π) = 2 (OpenAI, with a published Lean statement), μ(log r) = 2
(Liu–Jiang–Zhang, arXiv:2610.10192), four Chudnovsky preprints (logarithms, CM periods), Catalan's constant
(OpenAI, determinant of mixed moments), Calegari–Dimitrov–Tang. None mentions E-functions or exponential values.
Since E-values at rational points already have exponent 2 (Fischler–Rivoal, arXiv:2312.12043), both worlds now
have the same approximation exponent. Unrefereed; I verified none of these proofs.

**Fischler–Rivoal** (arXiv:2610.16603, 2301.13518): "π ∉ E" is proved nowhere and is a case of E ∩ G = Q̄, which
the authors call out of reach. New consequences of H from their theorems: 1/π ∉ E; and (agent's derivation, which
I re-checked line by line against their Prop. 3.1) H is refuted by any E-function whose asymptotic coefficients
at 1 lie in Q̄ + Q̄π and are not all algebraic. Expected to be an empty criterion.

**Corrections to this project's files** (applied):
* Priority: R. Yu, arXiv:2606.17303 (June 2026, math.GM) proves the factorial-digit criterion (our S1 /
  `lean/Criteria/Digits.lean`) and reports a negative Apéry-type search. It predates our Lean theorem. Cited now.
* SYNTHESIS §2, row on e^{π²}: the theorem is the disjunction "e, π algebraically independent, or e^{π²}
  transcendental". The parenthesis "two of the three are independent" overstated it.
* HANDOFF, Stokes row: the needed statement is about (E·D) ∩ E, not D ∩ E.
* μ(π) = 2: status changed from "claimed" to "claimed, Lean statement published, method reused by Chudnovsky and
  by Liu–Jiang–Zhang; unrefereed; not verified by me".

**Novelty check**: "π + e rational ⇒ e and e^e algebraically independent" was not found in eight searches and
six surveys. Say "not found in the literature", not "new".

## 2. The construction attempt: a Catalan-type determinant for θ = π + e

The September 2026 Catalan preprint uses a mechanism this project had not tried: a growing determinant whose
entries lie in Q + Q·G (an unwanted ζ(2) is cancelled by "Taylor contact" between two moment families); under
G ∈ Q it is a rational number with controlled denominator; a Vandermonde/energy estimate makes it too small; the
contradiction lives at scale n², not in any small linear form. Its two bounds are −2.29081 and −2.29094: a margin
of 1.3·10⁻⁴.

Transplant: two moment families m₁ = e·K₁ + R₁ and m₂ = π·K₂ + R₂ (rational K, R), rows (P, D) with contact
P·K₁ = D·K₂, so that every entry is in Q + Qθ and the determinant is an integer polynomial p_n(θ) of degree n.
A proof needs 0 < |p_n(θ)| → 0 fast (under θ = a/b, |p_n(θ)| ≥ b^(−n)).

**Measured** (primitive integer polynomial, evaluated at the true θ; exact arithmetic):

| Design | degree in θ | n | log10 \|p_n(θ)\| | verdict |
|---|---|---|---|---|
| A: weight e^t + 4/(1+t²), doubly orthogonal polynomial | 1 | 14 | +335 | exponent −0.95 |
| B: e-moments × 1/√(1−t²)-moments, contact | n | 64 | +3663 | grows |
| C: bilinear kernel K(ts), Cauchy π-kernel | n | 12 | +1335 | grows |
| D: Taylor tails × Chebyshev | 1 | 14 | +23 | exponent −1.04 |
| **control: e + 1/e** (two E-families, same code) | n | 64 | **−2360** | works |
| control: e + e² | n | 64 | −2313 | works |
| control: 2e (same family twice) | n | 64 | ≈ 0 | exactly at the boundary |
| control: e + log 2 | n | 32 | +967 | grows, like e + π |

Independent re-derivation (`mine/recheck.py`, no shared code): Design B gives log10|lead| = 4.99, 16.66, 35.15 and
log10|p_n(θ)| = 3.65, 10.07, 24.51 at n = 4, 6, 8, identical to the agent's table; and for the control e + 1/e
it gives log10|p_n| = −3.14, −8.92, −17.39 at n = 4, 6, 8, again identical (n = 4, 8) to the agent's. `mine/dblorth.py` reproduces
Design A (form of size 10^127 at n = 9, exponent −0.92).

**Why** (agent's identity, checked against quadrature): for square contact systems
Δ_n ∝ det K₁ · det K₂ · det(θ·I − X_e − X_π), with X = −K⁻¹R rational. Each X has eigenvalues clustering at its own
constant; the determinant asks the eigenvalues of the *sum* to cluster at θ. They do, but with the weaker side's
accuracy and both sides' denominators. At n = 32: the e-side has smallness 10^(−1484) for denominator 10^592; the
π-side 10^(−285) for 10^534; the mixed determinant 10^(−245) for 10^997. Smallness is geometric (≈ −0.25·n²), the
denominator factorial (≈ 0.635·n²·log10 n). The deciding ratio is ≈ 0.40/log10 n → 0, so no tuning of parameters
at a fixed scale repairs it. Inside one world the scales agree and the method works (e + 1/e: ratio 1.65;
Catalan: 1.00006 claimed).

**What would be needed**: a family *linear in π* with factorial-type arithmetic, i.e. rational matrices whose
eigenvalues approach π with factorially small error on factorial denominators. That is π behaving like an
E-function value: crack A of SYNTHESIS in matrix form. Under H it is true and cannot be exhibited without H.

Limits: fits on n ≤ 64, no asymptotic proved; rows not optimised the way the Catalan proof's are (that moves
constants, not the n² log n versus n² scale); the Catalan proof itself was read in part and not verified; the
agent did not reproduce a success in the pure period world (its crude π + log 2 control fails by a constant).

## 3. Other things I ran or reasoned through this round

* H creates no degenerate matrix of exponentials: a rank-1 matrix (x_i·y_j) with entries in Q + Q·iπ is forced
  to be trivial (unique factorisation in Q[T]). So six-exponentials-type theorems, Brownawell–Waldschmidt, and
  Waldschmidt's theorems on G_a^{d0} × G_m^{d1} cannot see H at all.
* H ⟺ e^{i} and e^{ie} are multiplicatively dependent ⟺ tan(e) = tan(r) for a rational r. Restatements.
* H ⟹ e lies in Baker's space (Q̄-span of 1 and logarithms of algebraic numbers): e = r + i·Log(−1). "e is not a
  linear form in logarithms" is open even in rank one.
* Hankel determinant with moments in Q + Qe + Qπ and H used to rewrite π: a polynomial in e of degree n; Mahler's
  measure allows it to be as small as e^(−c·n³); the analytic size is e^(−c·n²). No contradiction, by a factor n.

## 4. New rows for "what H implies"

| Consequence of H | Uses |
|---|---|
| 1/π ∉ E | Fischler–Rivoal 2610.16603, Thm 1.3 |
| π is a transcendental element of E ∩ G | definition |
| e·√π·erfc(1) is transcendental over Q(e) | Rivoal 2012 |
| ∫₁^∞ (sin t)/t dt ∈ E | π = 2·Si(1) + 2∫₁^∞ (sin t)/t dt |
| e ∈ Q + Q·i·Log(−1): e is a linear form in logarithms | definition |

## 5. Scores

* Literature agent: its own score 1/10 for yield toward a proof. I agree on yield; as a review it is solid
  (three corrections to our files, one priority finding). Several sources were read through automated summaries.
* Construction agent: its own score 5.5/10; I put it at 5/10. −2 target untouched; −1 fits only; −1 the engineered
  Catalan rows were not reproduced, so "constants cannot fix it" rests on the scale argument alone; −0.5
  period-world control not reproduced; −0.5 two exact phenomena unexplained.
* This round overall: **3/10**. −5 target untouched; −1 the determinant result is a fifth instance of the same
  E/G arithmetic mismatch, not a new obstruction; −1 the literature result is "nothing exists". Credit: a method
  that did not exist before September 2026 was tested properly, with a positive control that works.

Files: `det/` (agent's scripts and outputs), `lit/check_identities.py`, `mine/` (my independent checks).
