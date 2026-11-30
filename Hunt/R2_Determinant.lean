import Mathlib.Analysis.Real.Pi.Bounds

/-! Route r2 (interpolation determinant on Z + 2πiZ). Nothing here proves the target.
These are (i) the route's basic identity under the negated target and
(ii) two certificates for the obstruction. -/

/-- Under `π + e = r`, the exponential on the integer direction takes values in `ℚ[π]`.
Hypothesis category (c): it is the negation of the target, so this is only a reformulation. -/
theorem r2_exp_nat_of_pi_add_e (r : ℝ) (h : Real.pi + Real.exp 1 = r) (k : ℕ) :
    Real.exp (k : ℝ) = (r - Real.pi) ^ k := by
  have he : Real.exp 1 = r - Real.pi := by linarith
  rw [← he, ← Real.exp_nat_mul, mul_one]

/-- Certificate 1: the best gap in the OpenAI determinant comparison,
`g = ν(A - θ) - (1 - θ)` with `A ≤ √θ = s` and `ν = 2 + λ`, is at most `λ²/(4(1+λ))`.
Hypothesis category (a): unconditional. -/
theorem r2_gap_le (lam s : ℝ) (hlam : 0 < lam) :
    (1 - s) * ((1 + lam) * s - 1) ≤ lam ^ 2 / (4 * (1 + lam)) := by
  have h1 : 0 < 4 * (1 + lam) := by linarith
  rw [le_div_iff₀ h1]
  nlinarith [sq_nonneg (2 * (1 + lam) * s - (2 + lam))]

/-- Certificate 2: `(log w)² < 4w` for `w ≥ 1`, so `w·λ² < 4` when `λ ≤ log w / w`
(the quality H transports from `e` to `π`). The paper's error terms need `w·λ² > 24·c_err ≈ 225`.
Hypothesis category (a): unconditional. -/
theorem r2_log_sq_lt (w : ℝ) (hw : 1 ≤ w) : Real.log w ^ 2 < 4 * w := by
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt (by linarith)
  have hlog : Real.log w = 2 * Real.log (Real.sqrt w) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    norm_num
  have h1 : Real.log (Real.sqrt w) ≤ Real.sqrt w - 1 := Real.log_le_sub_one_of_pos hs
  have h0 : 0 ≤ Real.log w := Real.log_nonneg hw
  nlinarith
