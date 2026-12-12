/-
# Leading-coefficient criterion

Nonvanishing for free: if θ = a/b in lowest terms and an integer polynomial W of degree ≤ d
satisfies |W(θ)| · b^d < 1, then b divides the top coefficient of W.

So integer polynomials that are small at θ and whose top coefficients are not all divisible by
the (hypothetical) denominator prove irrationality; "two polynomials with no common rational
root" weakens to "top coefficient not divisible by b".  With a proved lower bound B on the
denominator (the ladder `den_ge_d500` has exactly the shape of `hB`), any top coefficient
0 < |w d| < B qualifies; a monic polynomial always does.

No `sorry`, no `native_decide`.  This does NOT prove π + e irrational: the polynomials are missing.
-/
import Mathlib.Analysis.Real.Pi.Irrational

open Finset

namespace PiPlusE

theorem den_dvd_lead_of_small {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a (b : ℤ))
    (d : ℕ) (w : ℕ → ℤ)
    (hs : |∑ i ∈ range (d + 1), (w i : ℝ) * ((a : ℝ) / b) ^ i| * (b : ℝ) ^ d < 1) :
    (b : ℤ) ∣ w d := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hcast : ((∑ i ∈ range (d + 1), w i * a ^ i * (b : ℤ) ^ (d - i) : ℤ) : ℝ)
      = (∑ i ∈ range (d + 1), (w i : ℝ) * ((a : ℝ) / b) ^ i) * (b : ℝ) ^ d := by
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsplit : (b : ℝ) ^ d = (b : ℝ) ^ i * (b : ℝ) ^ (d - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, div_pow]
    field_simp
  have hN0 : (∑ i ∈ range (d + 1), w i * a ^ i * (b : ℤ) ^ (d - i)) = 0 := by
    have habs : |((∑ i ∈ range (d + 1), w i * a ^ i * (b : ℤ) ^ (d - i) : ℤ) : ℝ)| < 1 := by
      rw [hcast, abs_mul, abs_of_pos (pow_pos hbR d)]; exact hs
    have : |(∑ i ∈ range (d + 1), w i * a ^ i * (b : ℤ) ^ (d - i))| < 1 := by exact_mod_cast habs
    exact Int.abs_lt_one_iff.mp this
  rw [Finset.sum_range_succ] at hN0
  simp only [Nat.sub_self, pow_zero, mul_one] at hN0
  have hdiv : (b : ℤ) ∣ ∑ i ∈ range d, w i * a ^ i * (b : ℤ) ^ (d - i) := by
    apply Finset.dvd_sum
    intro i hi
    have hlt : i < d := Finset.mem_range.mp hi
    exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
  have h2 : (b : ℤ) ∣ w d * a ^ d := by
    have : w d * a ^ d = -(∑ i ∈ range d, w i * a ^ i * (b : ℤ) ^ (d - i)) := by linarith
    rw [this]; exact (dvd_neg).mpr hdiv
  exact (hab.symm.pow_right).dvd_of_dvd_mul_right h2

/-- Irrationality from small integer polynomials whose top coefficient avoids the denominator.
`hB` is a proved lower bound on any denominator of θ (take `B = 1` if none is available). -/
theorem irrational_of_small_polys (θ : ℝ) (B : ℤ)
    (hB : ∀ p q : ℤ, 0 < q → (p : ℝ) / q = θ → B ≤ q)
    (h : ∀ b : ℕ, 0 < b → B ≤ (b : ℤ) → ∃ (d : ℕ) (w : ℕ → ℤ), ¬ (b : ℤ) ∣ w d ∧
        |∑ i ∈ range (d + 1), (w i : ℝ) * θ ^ i| * (b : ℝ) ^ d < 1) :
    Irrational θ := by
  rintro ⟨r, hr⟩
  have hden : 0 < r.den := r.den_pos
  have hθ : ((r.num : ℤ) : ℝ) / ((r.den : ℤ) : ℝ) = θ := by
    rw [← hr]; push_cast; exact (Rat.cast_def r).symm
  have hBb : B ≤ (r.den : ℤ) := hB r.num r.den (by exact_mod_cast hden) hθ
  obtain ⟨d, w, hnd, hs⟩ := h r.den hden hBb
  apply hnd
  have hcop : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact r.reduced
  refine den_dvd_lead_of_small hden hcop d w ?_
  have : θ = (r.num : ℝ) / (r.den : ℝ) := by rw [← hθ]; push_cast; rfl
  rw [← this]; exact hs

/-- Monic version: a non-integer θ with monic integer polynomials P_b, |P_b(θ)| · b^deg < 1 for every
b ≥ 2, is irrational. -/
theorem irrational_of_monic_small_polys (θ : ℝ)
    (hint : ∀ p q : ℤ, 0 < q → (p : ℝ) / q = θ → 2 ≤ q)
    (h : ∀ b : ℕ, 2 ≤ b → ∃ (d : ℕ) (w : ℕ → ℤ), w d = 1 ∧
        |∑ i ∈ range (d + 1), (w i : ℝ) * θ ^ i| * (b : ℝ) ^ d < 1) :
    Irrational θ := by
  refine irrational_of_small_polys θ 2 hint ?_
  intro b _ hb2
  have hb2' : 2 ≤ b := by exact_mod_cast hb2
  obtain ⟨d, w, hw, hs⟩ := h b hb2'
  refine ⟨d, w, ?_, hs⟩
  rw [hw]
  intro hdvd
  have := Int.le_of_dvd one_pos hdvd
  omega

end PiPlusE

#print axioms PiPlusE.den_dvd_lead_of_small
#print axioms PiPlusE.irrational_of_small_polys
#print axioms PiPlusE.irrational_of_monic_small_polys
