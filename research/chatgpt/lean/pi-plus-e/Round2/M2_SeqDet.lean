import Mathlib.Analysis.Real.Pi.Bounds

/-! m2_seqdet: structural facts about the e-sequence that π would inherit under `π + e = r`.
Same recurrence as `Bs`/`As` in r3_contfrac/RigidityPiE.lean (Bs n * e - As n = ±J n / n!).
None of this proves the target. Every statement is unconditional (category (a)). -/

namespace SeqDet

def B : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | (n + 2) => (4 * n + 6) * B (n + 1) + B n

def A : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | (n + 2) => (4 * n + 6) * A (n + 1) + A n

lemma B_ss (n : ℕ) : B (n + 2) = (4 * n + 6) * B (n + 1) + B n := rfl
lemma A_ss (n : ℕ) : A (n + 2) = (4 * n + 6) * A (n + 1) + A n := rfl

/-- `1 ≤ B n` and `B n ≤ B (n+1)`. -/
theorem B_pos_mono (n : ℕ) : 1 ≤ B n ∧ B n ≤ B (n + 1) := by
  induction n with
  | zero => exact ⟨le_refl _, le_refl _⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨le_trans h1 h2, ?_⟩
    rw [B_ss]
    have : (0 : ℤ) ≤ 4 * (k : ℤ) := by positivity
    nlinarith

theorem B_pos (n : ℕ) : 0 < B n := lt_of_lt_of_le one_pos (B_pos_mono n).1

/-- The Wronskian of consecutive inherited approximants is the constant `2(-1)^n`. -/
theorem wronskian (n : ℕ) : B n * A (n + 1) - A n * B (n + 1) = 2 * (-1) ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [B_ss, A_ss, pow_succ]
    linear_combination (-1 : ℤ) * ih

/-- `B n` is odd (all approximant denominators avoid 2). -/
theorem B_odd (n : ℕ) : B n % 2 = 1 ∧ B (n + 1) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [B_ss]
    have h : (4 * (k : ℤ) + 6) * B (k + 1) = 2 * ((2 * k + 3) * B (k + 1)) := by ring
    rw [h]; omega

/-- Liouville saturation: consecutive inherited approximants sit at exactly twice the Liouville
floor, `A(n+1)/B(n+1) - A n/B n = 2(-1)^n/(B n B(n+1))`. Under `π + e = r` the transported
centres `r - A n/B n` (denominator `q B n`) inherit this, so any analytic saving from their
proximity is cancelled by the arithmetic cost of the denominators up to the constant `2q²`. -/
theorem consecutive_gap (n : ℕ) :
    (A (n + 1) : ℝ) / B (n + 1) - A n / B n = 2 * (-1) ^ n / (B n * B (n + 1)) := by
  have h0 : (B n : ℝ) ≠ 0 := by exact_mod_cast (B_pos n).ne'
  have h1 : (B (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (B_pos (n + 1)).ne'
  have hw : ((B n * A (n + 1) - A n * B (n + 1) : ℤ) : ℝ) = ((2 * (-1) ^ n : ℤ) : ℝ) := by
    rw [wronskian]
  push_cast at hw
  field_simp
  linear_combination hw

/-- Generic identity (any real `x`, any approximants): the pairwise integer
`W = p₁ Q₂ - p₂ Q₁` is determined by the denominators and the signed errors
`ηᵢ = x - pᵢ/Qᵢ`.  Hence linear relations among approximants carry no information
beyond (denominators, signed errors), which is all an interpolation determinant sees. -/
theorem pair_integer_of_errors (x p₁ q₁ p₂ q₂ : ℝ) (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0) :
    p₁ * q₂ - p₂ * q₁ = q₁ * q₂ * ((x - p₂ / q₂) - (x - p₁ / q₁)) := by
  field_simp
  ring

end SeqDet
