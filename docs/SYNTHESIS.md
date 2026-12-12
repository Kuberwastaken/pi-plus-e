> **Frozen document.** Written before OpenAI's release of 12 Dec 2026 (see `../POSTMORTEM.md`); file paths updated to the current layout, nothing else changed.
> One correction: row 4 of §1 calls the factorial-digit statement an equivalence. `lean/Criteria/Digits.lean` proves one direction only (digits not eventually n − 2 ⇒ irrational); the equivalence is R. Yu's.

# π + e: what is proved, what any proof must do, and where the cracks are

Status after 22 rounds: `Irrational (π + e)` is NOT proved. This file collects everything that survived
verification, in the order a reader needs it. θ = π + e; H is the hypothesis θ = a/b.

## 1. Machine-checked theorems (Lean 4.33.1 + Mathlib, standard axioms, no sorry)

| # | Statement | File |
|---|---|---|
| 1 | H ⇒ b > 10^250 | lean/PiPlusE/Basic.lean |
| 2 | **No integer relation A·e + B·π + C = 0 with \|A\|, \|B\| ≤ 10^163** other than 0 (new, Round 19) | lean/Bounds/HeightIndep_500.lean |
| 3 | At most one rational s has e + s·π rational; if it exists, max(\|num s\|, den s)·den(e + sπ) > 10^163 (new) | same |
| 4 | θ irrational ⟺ the factorial digits of π are not eventually n − 2 (priority: R. Yu, arXiv:2606.17303, June 2026) | lean/Criteria/Digits.lean |
| 5 | θ irrational ⟺ arbitrarily small positive two-kernel certificates exist (`TwoKernel.iff`) | lean/PositiveKernel/TwoKernelLift.lean |
| 6 | Positive single-kernel certificates ⇒ A·e + B·π irrational for every integer pair in a cone | lean/PositiveKernel/Cone.lean |
| 7 | Free family: ∫₀¹ P·(e^t + 4/(1+t²)) = q(π+e) − integer with no side condition | lean/PositiveKernel/PositiveKernel.lean |
| 8 | Limit-point, fixed-gap and measure criteria; e irrational; \|N·e − M\| ≥ 1/((N+1)(N−1)!) | lean/Criteria/Limit.lean |
| 9 | Leading-coefficient criterion for small integer polynomials at θ | lean/Criteria/LeadCoeff.lean |
| 10 | At least one of π + e, π − e is irrational | lean/PiPlusE/Basic.lean |
| 12 | Zero–one law: 1, e, π are Q-independent ⟺ for every B ≥ 1, B·Q_n·π is ≥ 1/(8n+8) from Z infinitely often; Padé recurrence; e irrational | lean/Pade/ZeroOne.lean |
| 13 | Given Nesterenko's theorem as a hypothesis: any Q-linear relation among 1, e, π makes e^e transcendental. Given Gelfond's: π/e ∈ Q ⇒ e^e transcendental; π·e ∈ Q ⇒ e^(1/e) transcendental | lean/Transcendence/Dichotomy.lean |
| 17 | **Unconditional:** rational relations between π and Q[e] form a space of dimension ≤ 1 modulo constants; at most one pair (β, m) has β·π + e^m rational | lean/Transcendence/OneDim.lean |
| 16 | Given Baker's theorem as a hypothesis: a relation among 1, e, π makes e^(β·e) transcendental for every nonzero algebraic β; π + e and e + log α are never both rational | lean/Transcendence/BakerDichotomy.lean |
| 15 | **Unconditional:** e is transcendental (Hermite); π + e or π·e is irrational, indeed transcendental; at most one f ∈ Q[X] modulo constants has π + f(e) rational | lean/Transcendence/Hermite.lean |
| 14 | Given Nesterenko's theorem as a hypothesis: any Q-linear relation among 1, e, π makes e^e transcendental over Q(e) (so e, e^e algebraically independent); anything transcendental over Q(π, e^π) becomes transcendental over Q(e, e^e) (so e, e^e, Γ(1/4) independent) | lean/Transcendence/AlgIndep.lean |
| 11 | Explicit Padé integers Q_n, P_n with \|Q_n·e − P_n\| ≤ 3/(4^n n!); H ⇒ b·Q_n·π is within 3b/(4^n n!) of an integer for every n; one good n per candidate b suffices for irrationality | lean/Pade/Pade.lean |

Certified but not in Lean (Arb ball arithmetic): H ⇒ b ≥ 10^100014 (experiments/01-denominator-frontiers/Round19-height-independence/frontier.py); no relation A·e + B·π + C = 0 with |A|, |B| ≤ 10^99996 (experiments/01-denominator-frontiers/Round22-relation-frontier/frontier2.py); no polynomial relation P(π, e) = 0 of degree ≤ 2 / 3 / 4 / 6 / 8 with coefficients ≤ 10^166665 / 10^49998 / 10^26665 / 10^7140 / 10^2219 (experiments/01-denominator-frontiers/Round23-polynomial-relation-frontier/algfront.py).

## 2. What the world looks like if π + e is rational

Each line is a consequence of H; none contradicts a known theorem. The right-hand column says what was used.

| Consequence of H | Uses |
|---|---|
| The factorial digits of π equal n − 2 for all n > b | series for e |
| π has irrationality exponent exactly 2 — no longer distinguishing: an OpenAI preprint (24 Sep 2026) claims μ(π) = 2 unconditionally (Lean statement published, method reused by Chudnovsky and Liu–Jiang–Zhang; unrefereed; not verified by me) | e's measure |
| Sharper: q²\|π − p/q\| is as small as c·log log q / log q infinitely often; Σ_{n≤X} 1/(n² sin² n) ≍ (log X/log log X)³; Σ 1/(n²(log n)^s sin² n) converges iff s ≥ 3 | e's continued fraction (ChatGPT R20, audited) |
| e^e = e^{a/b}·e^{−π}, so e and e^e are algebraically independent, and e^e is transcendental | Nesterenko (π, e^π independent) |
| e^{π²} is transcendental | Brownawell–Waldschmidt (either e, π are algebraically independent, or e^{π²} is transcendental) |
| 1/π ∉ E; π is a transcendental element of E ∩ G; e is a linear form in logarithms (e = r + i·Log(−1)) | Fischler–Rivoal arXiv:2610.16603; definitions (Round24) |
| e^{i·b·e} = ±e^{i·a}: the E-function e^{ibz} takes the same value up to sign at z = e and z = a/b | e^{iπ} = −1 |
| π is a value of an E-function; its image under the Fischler–Rivoal morphism is a/b − e^z; √π is not a ratio of E-values | arXiv:2610.16603 |
| e is a period-type (G-) value | π = 4·arctan 1 |
| 1, e, π have exactly one relation; every other combination A·e + B·π is irrational | #3 above |
| The continued fraction of π is eventually quasi-periodic with arithmetic-progression slots (Hurwitzian), starting near index 3b²; π has only O(log Q / log log Q) convergents below Q | Hurwitz's theorem; checked numerically on a/b − e for b ≤ 10 (Round 20) |

Checked this round and found NOT to bite: six exponentials; the three Brownawell–Waldschmidt inequalities
(dℓ ≥ 2(d+ℓ), dℓ ≥ d+2ℓ, dℓ ≥ d+ℓ; stated from memory) with the natural choices of x's and y's in the span of
1, i, e, π; Schneider–Lang over Q(e, e^{ia}). This was done by hand, not by exhaustive search. Reason in every case: H is a LINEAR relation between a logarithm (π) and an exponential (e). It
creates no new number whose exponential is algebraic, and the theorems guarantee transcendence degree 2 where
H leaves degree 2 available. A contradiction needs a guaranteed degree 3; the known large-degree bounds (of the
shape dℓ/(d+ℓ), from memory) need about 36 exponentials for that, far more than H can keep inside a small field.

## 3. Five tests any proposed proof must pass

1. **Certificates are complete and empty.** By #5 a positivity certificate exists for every true inequality
   q·θ > m. Studying which polynomials exist cannot help; only an explicit infinite family with a uniform proof can.
2. **Direct sums give simultaneous approximation only.** Any positive measure of the form (e-part) + (π-part)
   forces both parts to be small together; the best exponent is 1/2 and the statement proved would be linear
   independence of 1, e, π, not the target (Round 14).
3. **The twin test.** e^{3x} − e·e^{2x} vanishes at x = 1 with no hypothesis. A "lifting" or "division" argument
   that does not fail on this function proves nothing (Round 18).
5. **The invariance test.** If π = r − e, every approximation property of π is a legal property of e, and theorems of
   Roth/Schmidt/Ridout type allow the exceptional plane p₁ + p₂ = r·q. No approximation theorem can separate H
   from its negation; the argument must use that π is a period and e an exponential value (Round 22).
4. **The control test.** Replace e by a rational number close to it, or π by a rational: if the construction
   performs equally well, it has not used the arithmetic of both numbers (Rounds 5–6, π-only control).

## 4. The cracks, ranked by how little would have to be true

| Crack | Strength vs target | What is missing | Evidence |
|---|---|---|---|
| A. Infinitely many factorial digits of π differ from n − 2 | equivalent | any infinite information on ⌊n!π⌋ mod n | digit n − 2 occurs at n = 2, 53, 85, 128, 2519 only (n ≤ 3000); no known series for π has factorial denominators |
| B. One explicit integer sequence q_k with q_k·θ mod 1 → an irrational limit, or small and non-zero | equivalent | an identity coupling e and π; none known besides e^{iπ} = −1 | Hermite–Padé couplings measured at exponent −0.6 … −1.0 |
| C. Explicit q_k with q_k·e and q_k·π both near integers, errors on the same side | stronger (gives independence of 1, e, π) | π-approximations with error o(log Q / (Q log log Q)) at scales fixed by e's convergents | best explicit π-families reach about Q^(−0.16) (literature value, from memory) |
| D. π is not a value of an E-function with rational coefficients (or: e is not a G-value) | stronger | a separation theorem between E-values and G-values, in one explicit case | Fischler–Rivoal's conjectures; no case proved |
| F. The continued fraction of π is not Hurwitzian; or merely: π has more than C·log Q / log log Q convergents below Q, for every C | sufficient, about π alone, expected true | any statement about infinitely many partial quotients of π; today only N(Q) ≥ c·log log Q is provable | translates a/b − e with b = 157 look exactly like π through 13,000-digit denominators |
| E. A recurrence with polynomial coefficients whose solutions approximate θ (Apéry-type) | equivalent if found | existence | large searches (ours and published) found none for mixed e, π constants |

Honest reading: A and B are restatements with the hypothesis moved; C and D are harder problems that happen to
be cleaner; E would be a discovery, and the structural reason to doubt it is that e-recurrences have factorial
growth and π-recurrences geometric growth, so a common recurrence has two growth scales and its small solution
is not small enough.

## 5. What would change my assessment

* A logarithmic-scale irrationality measure for π: q²·|π − p/q|·(log q / log log q) → ∞, or its mean-square form
  Σ_{n≤X} 1/(n² sin² n) = o((log X / log log X)³) along a sequence. Either finishes. The claimed μ(π) = 2 theorem
  gives q^(−2−ε) for fixed ε with no rate; this asks for ε(q) ≈ log log q / log q, and for π to beat e there.
* A transcendence-degree-3 theorem for few exponentials.
* A series or integral for π with denominators dividing n! and tail o(1/n!·n) — crack A.
(An earlier version listed "μ(π) > 2 would finish". If the claimed μ(π) = 2 result holds, that is impossible.)

## 6. Scores
Progress toward the proof across 19 rounds: 2/10. −5 no mechanism exists in any of the routes; −2 several rounds
(11–13) were spent inside a framework later shown to be a restatement; −1 the finite results, however large, do
not accumulate toward the target. The 2 is for the map: the equivalences, the four tests, and the consequence
table are correct, checked, and save anyone else from repeating this.
