# Complete Index of Results & Tested Routes (Rounds 1–10)

## Part 1: Verified Lean 4 Theorems (Zero `sorry`)

### 1. Certified Denominator Ladder (`PiPlusE/Basic.lean`)
- `farey_bound`: Any rational strictly between Farey neighbours $p_1/q_1 < p_2/q_2$ has denominator $\ge q_1 + q_2$.
- `den_ge_d20`, `den_ge_d40`, `den_ge_d60`, `den_ge_d100`, `den_ge_d200`, `den_ge_d500`: Formal lower bounds on any rational denominator $q$ of $\pi + e$, reaching $q \ge 1.78 \times 10^{250}$.
- `factorial_mul_exp_one_near_int`: $m! \cdot e$ lies within $(m+2)/(m+1)^2$ of an integer.
- `irrational_pi_add_e_of_simultaneous`, `irrational_of_dominance`, `irrational_pi_add_e_of_factorial`, `irrational_pi_add_e_or_pi_sub_e`.

### 2. Sharp Rigidity for $e$ (`lean/rigidity/`)
- **`M5_GapQuarter.lean`** (*flagship standalone result*):
  - `gap_quarter`: For any $x \in \mathbb{R}$, either $2x \in \mathbb{Z}e + \mathbb{Z}$ or $\limsup_{n \to \infty} n \cdot \|B_n x\| \ge 1/4$, where $B_n$ are the Padé/continued-fraction denominators of $e$ satisfying $B_{n+2} = (4n+6)B_{n+1} + B_n$.
  - `xstar_spec` & `quarter_sharp`: Explicit construction of $x^* \approx 0.155898\dots$ achieving the constant $1/4$ exactly, proving optimality.
- **`R3_Rigidity.lean`**: Forward rigidity and converse recurrence lemmas from Round 1.
- **`M2_SeqDet.lean`**: Positivity, monotonicity, oddness (`B_odd`), Wronskian identity $B_n A_{n+1} - A_n B_{n+1} = 2(-1)^n$, and consecutive gap bounds.

### 3. Reduction Criteria (`lean/reductions/`)
- **`Digits.lean`**: `digit_of_rational` and `irrational_pi_add_e_of_digits` — exact equivalence between $\pi + e \notin \mathbb{Q}$ and $c_n \neq n - 2$ infinitely often for the factorial-base digits of $\pi$.
- **`LeadCoeff.lean`**: `den_dvd_lead_of_small`, `irrational_of_small_polys`, `irrational_of_monic_small_polys` — reduces non-vanishing to a single leading-coefficient divisibility check.
- **`R8.lean`**: Sharp $b=1$ factorial-distance criterion (`irrational_pi_add_e_of_factorial_sharp`) and shifted-denominator criterion (`irrational_pi_add_e_of_shift`).
- **`R1_HermitePade.lean` & `R4_SameSign.lean`**: Rough-denominator, same-sign, coprime-consecutive criteria, and `pi_add_e_not_int`.

### 4. Classical Dichotomies (`lean/classical/R5_Liouville.lean`)
- `irrational_exp_one`: Irrationality of $e$.
- `exp_one_not_quadratic`: $e$ is not a root of any nonzero integer quadratic.
- `irrational_pi_add_e_or_pi_mul_e`, `irrational_pi_add_e_or_pi_div_e`, `irrational_pi_add_e_or_pi_add_inv_e`, `irrational_pi_add_e_or_sq_add_sq`.

### 5. Documented Obstructions (`lean/obstructions/`)
- `R2_Determinant.lean`: Helper inequalities for determinant gap analysis.
- `M3_Reflection.lean`: Formal `SignSym` reflection lemma (verified in Lean, documented in Round 2 as circular because `SignSym` presupposes $\pi \notin \mathbb{Q}(e, \pi^2)$).

---

## Part 2: Measured 16-Route No-Go Map (Rounds 1–10)

| # | Route / Mechanism | Category | Measured / Structural Verdict | Evidence Location |
|---|---|---|---|---|
| 1 | Mixed Hermite–Padé / determinants ($e^z$ with $\arctan, \arcsin, \log$; interior $z=1/2$; unbalanced degrees; $(1,e,\theta,e\theta)$) | Padé / $E+G$ | Exponent $\eta \in [-0.97, -0.60]$; no cancellation across $E/G$ boundary. | `experiments/pade_and_determinants/` |
| 2 | Padé of $e^z$ at $1+i\pi$, Hermite $(1, e^z, \dots, e^{Dz})$ at $1+i\pi$, directions $j+ik\pi$ | Padé | Degree in $\pi$ grows with order; $\eta \le D$ vs Mahler bar $\ge D+n$; $\pi$-only control at $i\pi$ scores higher ($+0.53$ vs $+0.51$). | `experiments/pade_and_determinants/r06_pade_bar.py` |
| 3 | Resultants / elimination between small forms | Elimination | Exponent $\to -0.93$; no cancellation survives elimination. | `research_log/round06_notes.md` |
| 4 | Lattice ("certificate") combinations landing in $\mathbb{Z}[e+\pi]$ | Lattice / LLL | Small polynomials exist by pigeonhole, but all vanish at $a/b$ under $H$; ruling out common root reduces to continued fraction of $\theta$. | `research_log/round06_notes.md`, `round07_notes.md` |
| 5 | $\mu(\pi) = 2$ separated-weight interpolation | Diophantine | Requires exponent $> 2$ strictly; $H$ predicts exponent $2$ (matching $\mu(e)=2$). | `research_log/round07_notes.md`, `HANDOFF_v2.md` |
| 6 | Schneider–Lang using $e^{ibez} = e^{iaz}e^{-ib\pi z}$ | Transcendence | Rank-1 parameter count gives $5/3 < 2$ (deficit $+1.00$). | `experiments/group_counts_and_audits/r10_group_count.py` |
| 7 | Higher-rank CM group $\mathbb{G}_a \times \mathbb{G}_m \times E^\natural$ & Tate curve at $q = 1/e$ | Transcendence | Extra period derivatives worsen deficit: $+1.75$, $+4.00$ (CM), $+2.00$ (Tate) vs $+1.00$ without curve. | `experiments/group_counts_and_audits/r10_group_count_output.txt` |
| 8 | Stirling / Binet / Gamma reflection | Analytic | Heights $e^{cN\log N}$ overwhelm accuracy $e^{-2\pi N}$. | `research_log/HANDOFF_v2.md` |
| 9 | Stokes jump of $\sum n! x^n$, Gompertz congruences, mixed $E/\text{Э}$ | Resurgence | No recessive solution on Stokes line; requires $\mathcal{D} \cap \mathcal{E} = \overline{\mathbb{Q}}$ (open). | `research_log/round02_reports.md` |
| 10 | $\pi = 6\operatorname{Im}\operatorname{Ein}(m e^{i\pi/6}) + O(e^{-0.87m})$ | $E$-limit | Evaluation at $m$ costs $\exp(c m \log m)$, swamping $e^{-0.87m}$ decay. | `experiments/e_function_and_lifts/r08_elimit.py` |
| 11 | Beukers $E$-function lifting search ($A(\xi) + \pi B(\xi) = 0$ & quadratic) | $E$-functions | 52 independent $E$-values tested (heights to $10^{16.1}$ vs $10^{15.9}$ chance); no relation found (planted control detected). | `experiments/e_function_and_lifts/r09_elift.py`, `r10_elift2.py` |
| 12 | Confluent bivariate hypergeometric & matrix fields | Hypergeometric | New $\operatorname{Ei}$-type periods appear instead of coupled forms in $1, e, \pi$. | `research_log/HANDOFF_v2.md` |
| 13 | Nesterenko at $q = 1/e$, iterated exponentials, Gaussian pivot ($\sqrt{\pi}$) | Modular / Gaussian | $e$ enters as nome; infinite order; full-line Gaussians give only $\sqrt{\pi}e^q$ and finite contours introduce $\operatorname{erf}$. | `research_log/round05_notes.md`, `HANDOFF_v2.md` |
| 14 | 3-adic certificate ($\exp_3(3) \equiv 4 \pmod 9$) & real-to-3-adic bridge | $p$-adic | Bridge false in same system: $\cos(G(z))+1$ is $0$ in $\mathbb{R}$ and $2$ in $\mathbb{Q}_3$ at $z=1$; truncation loses by $10^{6000}$ at order 256. | `experiments/padic_and_artin_hasse/r09_padic.py` |
| 15 | Artin–Hasse / Dwork exponentials | $p$-adic | 3-integral, but full denominator unchanged (418 digits) and error only $10^{-1.6}$ at order 243. | `experiments/padic_and_artin_hasse/r10_artin_hasse.py` |
| 16 | Generating function of $\lceil m!\pi \rceil$ & pattern mining of 441 best forms | Combinatorial / LLL | Generating function is coefficientwise restatement of S1; 441 best forms up to 330 digits show generic Dirichlet median $2.006$. | `experiments/pattern_mining/r07_mine.py` |
