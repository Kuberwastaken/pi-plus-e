# π + e: Formalized Partial Results, Reductions & 10-Round No-Go Map (Lean 4)

A multi-round AI-assisted mathematical research archive investigating the irrationality of $\pi + e$, culminating in **zero-`sorry` Lean 4 + Mathlib formalizations**, a **sharp $1/4$ rigidity theorem for $e$**, **250+ digit certified denominator bounds**, and a **measured 16-route no-go map** across classical Diophantine approximation, Padé, $E$-function, $p$-adic, and algebraic-group methods.

> **Historical Note (December 12, 2026):** Shortly after Round 10 concluded, OpenAI released a claimed proof and Lean formalization of **Schanuel's Conjecture** (`openai/math`, *Arithmetic Tensor Geometry*), establishing the algebraic independence of $e$ and $\pi$ (and thus the **transcendence** of $\pi + e$ and $\pi e$) as a corollary—rather than via direct Diophantine approximation. Our 10-round no-go map empirically documents *why* direct approximation in $\mathbb{Q} + \mathbb{Q}e + \mathbb{Q}\pi$ hits a structural wall and why a global Schanuel-type framework was required.

---

## Verified Lean 4 Highlights (Zero `sorry`, Standard Axioms Only)

All Lean files target **Lean 4.33.1** and **Mathlib `0df444a`**, using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry` and no `native_decide`.

| Category | File | Headline Verified Result |
|---|---|---|
| **Denominator Ladder** | `PiPlusE/Basic.lean` | `den_ge_d20` … `den_ge_d500`: If $\pi + e = p/q$ ($q > 0$), then $q \ge 1.78 \times 10^{250}$ (certified to 500 digits via Farey neighbours). |
| **Sharp Rigidity for $e$** | `lean/rigidity/M5_GapQuarter.lean` | `gap_quarter` & `quarter_sharp`: For any $x \in \mathbb{R}$, either $2x \in \mathbb{Z}e + \mathbb{Z}$ or $\limsup n \cdot \|B_n x\| \ge 1/4$. Optimality proved via explicit witness $x^* \approx 0.155898\dots$ (4× sharper than the Kraaikamp–Liardet $1/16$ constant). |
| **Exact Digit Equivalence** | `lean/reductions/Digits.lean` | `digit_of_rational` & `irrational_pi_add_e_of_digits`: $\pi + e \notin \mathbb{Q} \iff$ the factorial-base digits $c_n = \lfloor n!\pi \rfloor - n\lfloor (n-1)!\pi \rfloor$ satisfy $c_n \neq n - 2$ infinitely often. |
| **Leading-Coeff Criterion** | `lean/reductions/LeadCoeff.lean` | `irrational_of_small_polys`: Reduces non-vanishing of small integer polynomials $W_k(\pi+e)$ to a single coefficient ($b \nmid \text{lead}(W_k)$, automatically satisfied by any monic polynomial or $|\text{lead}| < 10^{250}$). |
| **Sharp Factorial & Shift** | `lean/reductions/R8.lean` | `irrational_pi_add_e_of_factorial_sharp` & `irrational_pi_add_e_of_shift`: Sharp single-denominator ($b=1$) factorial distance criterion and shifted-denominator criterion. |
| **Classical Dichotomies** | `lean/classical/R5_Liouville.lean` | `irrational_exp_one`, `exp_one_not_quadratic`, `irrational_pi_add_e_or_pi_mul_e` (plus $\pi/e$, $\pi + e^{-1}$, $\pi^2 + e^2$). |

---

## Repository Structure

```text
pi-plus-e-partial-results/
├── README.md                          # Project overview & key results
├── RESULTS_SUMMARY.md                 # Full categorized index of theorems & 16 tested routes
├── lakefile.toml / lean-toolchain     # Lean 4.33.1 + Mathlib build config
├── PiPlusE.lean & PiPlusE/Basic.lean  # Core certified denominator ladder & foundational reductions
├── lean/                              # Standalone sorry-free Lean 4 modules by category
│   ├── rigidity/                      # Sharp 1/4 theorem (M5_GapQuarter), B_n/A_n Wronskian (M2_SeqDet)
│   ├── reductions/                    # Exact digit equivalence, LeadCoeff, R8, R1, R4
│   ├── classical/                     # Liouville / quadratic irrationality of e & dichotomy theorems
│   └── obstructions/                  # Determinant inequalities & formal SignSym circularity record
├── experiments/                       # Categorized Python scripts & logged numerical outputs
│   ├── denominator_ladder/            # Farey witness generator & certified witness files (40–500 digits)
│   ├── pade_and_determinants/         # Mixed Hermite-Padé, 1+iπ Padé, quadratic slack, Mahler bar tests
│   ├── pattern_mining/                # LLL search over 441 best forms a + b·e + c·π (up to 330-digit height)
│   ├── e_function_and_lifts/          # Beukers lifting search (52 E-values, linear & quadratic relations)
│   ├── padic_and_artin_hasse/         # 3-adic bridge counterexample (cos(G(z))+1) & Artin-Hasse tests
│   └── group_counts_and_audits/       # CM elliptic curve / Tate curve zero-estimate counts & Round 8 audits
└── research_log/                      # Complete chronological notes (Rounds 1–10), HANDOFF_v2 & ERRATA
```

---

## Building the Lean Library

```bash
lake build PiPlusE
```

Standalone files in `lean/` can be checked individually with `lake env lean <path/to/file.lean>` (see `lean/check.sh`).
