# Lean files

Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. No `sorry`, no `native_decide`, no added axioms.
Every file imports Mathlib only and stands alone. None proves `Irrational (π + e)` without a hypothesis.

## Checking

```bash
cd lean
lake update && lake exe cache get        # or build Mathlib's dependency cone from source
lake build                               # builds PiPlusE/Basic.lean, the denominator ladder
lake env lean Transcendence/Hermite.lean # any other file, one at a time
```

`COMPILE_LOG.txt` is the output of compiling every file in this layout on 13 Dec 2026, including the axiom
reports. `tools/check.sh` (one level up) is the acceptance test used during the project: it accepts only a proof
of `theorem PiPlusE_main : Irrational (Real.pi + Real.exp 1)` and rejects `sorry`, new axioms and
`native_decide`. Nothing ever passed it. The script has the project machine's paths hard-coded.

## Index

"Hypotheses" says what a file assumes beyond Mathlib. "Round" is when it was written (`../TIMELINE.md`).

### `PiPlusE/` and `Bounds/`: finite bounds

| File | Main theorems | Hypotheses | Round |
|---|---|---|---|
| `PiPlusE/Basic.lean` | `den_ge_d20` … `den_ge_d500` (if π + e = p/q then q exceeds a 251-digit number), `farey_bound`, `irrational_pi_add_e_or_pi_sub_e`, `irrational_pi_add_e_of_simultaneous`, `irrational_pi_add_e_of_factorial`, `factorial_mul_exp_one_near_int` | none | 0 |
| `Bounds/HeightIndep_500.lean` | `no_relation_height` (no A·e + B·π + C = 0 with \|A\|, \|B\| ≤ 10^163), `combo_not_int`, `exceptional_slope_unique`, `exceptional_slope_height` | none | 19 |

Both are generated files (1.6 MB and 1.3 MB) carrying 500-digit certificates; the generators are in
`../experiments/01-denominator-frontiers/`.

### `Transcendence/`: classical theorems and what they imply

| File | Main theorems | Hypotheses | Round |
|---|---|---|---|
| `Hermite.lean` | `transcendental_exp_one`, `transcendental_add_or_mul`, `irrational_add_or_mul` (π + e or π·e irrational), `unique_exceptional` | none | 23 |
| `R5_Liouville.lean` | `exp_one_not_quadratic`, `irrational_exp_one`, `irrational_pi_add_e_or_pi_mul_e` and variants with π/e, π + 1/e, π² + e² | none | 1 |
| `OneDim.lean` | `relation_unique`, `at_most_one_power` | "e is transcendental" as an argument (proved in `Hermite.lean`) | 26 |
| `Dichotomy.lean` | `irrational_or_transcendental` (π + e irrational or e^e transcendental), `transcendental_exp_exp_of_relation`, `…_of_ratio`, `transcendental_exp_inv_of_product` | `Nesterenko`, `Gelfond` (stated as `Prop`s) | 22 |
| `AlgIndep.lean` | `transcendental_over_e` (a relation makes e^e transcendental over Q(e)), `irrational_or_algIndep`, `transfer` | `Nesterenko` | 23 |
| `BakerDichotomy.lean` | `transcendental_exp_mul_e`, `irrational_or_all_exp`, `irrational_or_exp_exp`, `not_both_rational` | `BakerExpPi`, `BakerPiLog` | 25 |

### `Bridge/`: the target from OpenAI's statement

| File | Main theorems | Hypotheses | Round |
|---|---|---|---|
| `FromAlgebraicIndependence.lean` | `Bridge.irrational_pi_add_e`, `irrational_pi_mul_e`, `irrational_pi_sub_e`, `irrational_aeval_of_not_const` | `AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]`, which is OpenAI's `algebraicIndependent_e_pi`; not proved or re-verified here | after 26 |

### `Pade/`: the Padé approximants of e and what π would inherit

| File | Main theorems | Hypotheses | Round |
|---|---|---|---|
| `Pade.lean` | `exp_one_approx` (\|Q_n·e − P_n\| ≤ 3/(4^n n!)), `pi_inherits`, `irrational_pi_add_e_of_pade` | none | 21 |
| `ZeroOne.lean` | `linIndep_iff_far` (zero–one law), `rec_Q`, `rec_P`, `rigidity`, `irrational_exp_one`, `irrational_pi_add_e_of_far`; repeats the lemmas of `Pade.lean` | none | 22 |
| `R3_Rigidity.lean` | `Bs_mul_exp_sub_As` (exact integral error formula), `forward_rigidity`, `rigid_iff`, `rigid_pi_iff_dependent` | none | 1 |
| `M5_GapQuarter.lean` | `gap_quarter`, `quarter_sharp`, `lattice_of_rec`; repeats part of `R3_Rigidity.lean` | none | 2 |

### `Criteria/`: sufficient or equivalent conditions for the target

| File | Main theorems | Round |
|---|---|---|
| `Digits.lean` | `digit_of_rational`, `irrational_pi_add_e_of_digits` | 9 |
| `LeadCoeff.lean` | `den_dvd_lead_of_small`, `irrational_of_small_polys`, `irrational_of_monic_small_polys` | 7 |
| `R8.lean` | `irrational_pi_add_e_of_shift`, `irrational_pi_add_e_of_factorial_sharp` | 8 |
| `Limit.lean` | `irrational_pi_add_e_of_limit_point`, `…_of_forms_fixed_gap`, `…_of_measure`, `…_of_dual`, `…_of_primal`, `exp_one_measure`, `irrational_exp_one` | 15 |
| `R4_SameSign.lean` | `irrational_pi_add_e_of_same_sign`, `irrational_pi_add_e_of_coprime_consecutive`, `pi_add_e_not_int` | 1 |
| `R1_HermitePade.lean` | `den_dvd_eventually_of_rational`, `irrational_pi_add_e_of_rough` | 1 |
| `R2_Determinant.lean` | three obstruction lemmas for the determinant route | 1 |
| `M2_SeqDet.lean` | `wronskian`, `consecutive_gap`, `pair_integer_of_errors` | 2 |
| `M3_Reflection.lean` | `irrational_add_of_reflection`, `irrational_pi_add_e_of_signSym` | 2 |

All hypotheses in this folder are the open statements themselves (existence of some sequence or family).

### `PositiveKernel/`: the certificate programme of Rounds 11–15

| File | Main theorems | Round |
|---|---|---|
| `PositiveKernel.lean` | `irrational_pi_add_e_of_certificates`, `certified_form_14`, `FreeFamily.integral_free`, `FreeFamily.irrational_pi_add_e_of_free` | 12–13 |
| `Cone.lean` | `FreeFamily.irrational_combo_of_free`, `EndState.irrational_pi_add_e_of_fract` | 14 |
| `TwoKernel.lean` | `irrational_pi_add_e_of_two_kernel` | 15 |
| `TwoKernelLift.lean` | **`TwoKernel.iff`**, `exists_pos_small`, `liftingStatement` | 15 |
| `SameSide.lean` | `irrational_pi_add_e_of_same_side`, `window_bound` | 15 |

`PositiveKernel.lean` was stored twice in the round-based layout (Rounds 12 and 13, byte-identical); one copy is kept.
