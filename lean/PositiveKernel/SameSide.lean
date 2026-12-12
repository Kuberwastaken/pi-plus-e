import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Round 15 (explicit): the same-side product criterion

`X = Y` exactly.  For integers `p q P Q` put `u = Q (q e - p)` and `v = q (Q π - P)`.  Then
`u + v = (q Q) (π + e) - (p Q + q P)` is an integer linear form in `1, π + e`.
If `u` and `v` have the same sign the form does not vanish, and `|u + v| = |u| + |v|`.

With `p/q` a convergent of `e` followed by the partial quotient `2m`, and `P/Q` a convergent of `π`
whose denominator lies in `[q_i / ε, ε q_{i+1}]`, both `|u|` and `|v|` are `< ε` (unconditionally), and
one of two consecutive convergents of `π` is on the right side.  What is NOT proved is that such
convergents of `π` exist for infinitely many `m`; this file only records the reduction.
This is the Round-14 end state (`EndState.irrational_pi_add_e_of_fract`, a simultaneous denominator with both
errors on the same side) written with the explicit denominator `q Q` and without the cone condition.
-/

open Real

namespace R15Explicit

/-- Non-vanishing integer forms `m θ - n` tending to `0` force `θ` to be irrational. -/
theorem irrational_of_nonzero_small_forms (θ : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ m n : ℤ, (m : ℝ) * θ - n ≠ 0 ∧ |(m : ℝ) * θ - n| < ε) :
    Irrational θ := by
  rintro ⟨r, hr⟩
  have hbpos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
  obtain ⟨m, n, hne, hlt⟩ := h (1 / (r.den : ℝ)) (by positivity)
  have hθ : θ * (r.den : ℝ) = (r.num : ℝ) := by
    rw [← hr]
    have := Rat.mul_den_eq_num r
    exact_mod_cast this
  have key : ((m : ℝ) * θ - n) * (r.den : ℝ) = ((m * r.num - n * (r.den : ℤ) : ℤ) : ℝ) := by
    push_cast
    linear_combination (m : ℝ) * hθ
  have hint : (m * r.num - n * (r.den : ℤ) : ℤ) ≠ 0 := by
    intro h0
    rw [h0] at key
    have h1 : ((m : ℝ) * θ - n) * (r.den : ℝ) = 0 := by simpa using key
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hne h2
    · exact (ne_of_gt hbpos) h2
  have habs : (1 : ℝ) ≤ |((m * r.num - n * (r.den : ℤ) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hint
  rw [← key, abs_mul, abs_of_pos hbpos] at habs
  have h3 : |(m : ℝ) * θ - n| * (r.den : ℝ) < 1 / (r.den : ℝ) * (r.den : ℝ) :=
    mul_lt_mul_of_pos_right hlt hbpos
  rw [one_div, inv_mul_cancel₀ (ne_of_gt hbpos)] at h3
  linarith

/-- The exact identity behind the product family: `X = Y = q Q`. -/
theorem product_form (p q P Q : ℤ) :
    ((q * Q : ℤ) : ℝ) * (π + exp 1) - ((p * Q + q * P : ℤ) : ℝ)
      = (Q : ℝ) * (q * exp 1 - p) + (q : ℝ) * (Q * π - P) := by
  push_cast
  ring

/-- **Same-side product criterion.**  If for every `ε > 0` there are an approximation `p/q` of `e` and an
approximation `P/Q` of `π` whose weighted errors `Q (q e - p)` and `q (Q π - P)` have the same sign and are
both smaller than `ε`, then `π + e` is irrational. -/
theorem irrational_pi_add_e_of_same_side
    (h : ∀ ε : ℝ, 0 < ε → ∃ p q P Q : ℤ,
      0 < ((Q : ℝ) * (q * exp 1 - p)) * ((q : ℝ) * (Q * π - P)) ∧
      |(Q : ℝ) * (q * exp 1 - p)| < ε ∧ |(q : ℝ) * (Q * π - P)| < ε) :
    Irrational (π + exp 1) := by
  apply irrational_of_nonzero_small_forms
  intro ε hε
  obtain ⟨p, q, P, Q, hs, h1, h2⟩ := h (ε / 2) (by linarith)
  refine ⟨q * Q, p * Q + q * P, ?_, ?_⟩
  · rw [product_form]
    intro h0
    have h4 : (Q : ℝ) * (q * exp 1 - p) = -((q : ℝ) * (Q * π - P)) := by linarith
    rw [h4] at hs
    nlinarith [sq_nonneg ((q : ℝ) * (Q * π - P))]
  · rw [product_form]
    calc |(Q : ℝ) * (q * exp 1 - p) + (q : ℝ) * (Q * π - P)|
        ≤ |(Q : ℝ) * (q * exp 1 - p)| + |(q : ℝ) * (Q * π - P)| := abs_add_le _ _
      _ < ε := by linarith

/-- Window form.  `δ = q e - p` with `|δ| < 1/q'` (`q'` the next denominator), `Q ≤ ε q'`;
`δ' = Q π - P` with `|δ'| < 1/Q'`, `q ≤ ε Q'`; same sign.  Then `0 < |q Q (π+e) - (pQ + qP)| < 2 ε`. -/
theorem window_bound (p q P Q : ℤ) (q' Q' ε : ℝ) (hq : 0 < q) (hQ : 0 < Q) (hq' : 0 < q') (hQ' : 0 < Q')
    (he : |(q : ℝ) * exp 1 - p| < 1 / q') (hp : |(Q : ℝ) * π - P| < 1 / Q')
    (h1 : (Q : ℝ) ≤ ε * q') (h2 : (q : ℝ) ≤ ε * Q')
    (hs : 0 < ((q : ℝ) * exp 1 - p) * ((Q : ℝ) * π - P)) :
    ((q * Q : ℤ) : ℝ) * (π + exp 1) - ((p * Q + q * P : ℤ) : ℝ) ≠ 0 ∧
    |((q * Q : ℤ) : ℝ) * (π + exp 1) - ((p * Q + q * P : ℤ) : ℝ)| < 2 * ε := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have b1 : |(Q : ℝ) * (q * exp 1 - p)| < ε := by
    rw [abs_mul, abs_of_pos hQR]
    calc (Q : ℝ) * |(q : ℝ) * exp 1 - p| < (Q : ℝ) * (1 / q') := mul_lt_mul_of_pos_left he hQR
      _ ≤ (ε * q') * (1 / q') := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε := by field_simp
  have b2 : |(q : ℝ) * (Q * π - P)| < ε := by
    rw [abs_mul, abs_of_pos hqR]
    calc (q : ℝ) * |(Q : ℝ) * π - P| < (q : ℝ) * (1 / Q') := mul_lt_mul_of_pos_left hp hqR
      _ ≤ (ε * Q') * (1 / Q') := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε := by field_simp
  have hs' : 0 < ((Q : ℝ) * (q * exp 1 - p)) * ((q : ℝ) * (Q * π - P)) := by
    have : ((Q : ℝ) * (q * exp 1 - p)) * ((q : ℝ) * (Q * π - P))
        = ((Q : ℝ) * q) * (((q : ℝ) * exp 1 - p) * ((Q : ℝ) * π - P)) := by ring
    rw [this]
    positivity
  rw [product_form]
  constructor
  · intro h0
    have h4 : (Q : ℝ) * (q * exp 1 - p) = -((q : ℝ) * (Q * π - P)) := by linarith
    rw [h4] at hs'
    nlinarith [sq_nonneg ((q : ℝ) * (Q * π - P))]
  · calc |(Q : ℝ) * (q * exp 1 - p) + (q : ℝ) * (Q * π - P)|
        ≤ |(Q : ℝ) * (q * exp 1 - p)| + |(q : ℝ) * (Q * π - P)| := abs_add_le _ _
      _ < 2 * ε := by linarith

end R15Explicit

#print axioms R15Explicit.irrational_pi_add_e_of_same_side
#print axioms R15Explicit.window_bound
