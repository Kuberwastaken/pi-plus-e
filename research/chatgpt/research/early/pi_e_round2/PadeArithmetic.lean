import Mathlib

/-! Arithmetic layer of the rational-translation approach to π + e.
    No unproved mathematical declarations are introduced. The link between
    the recurrence and the real number e, and the asymptotic obstruction for π,
    are NOT formalized in this file. This is an uncompiled draft. -/

namespace PiPlusE.Round2

/-- Cancellation in a rational translation of a reduced fraction is bounded
    by the square of the translating denominator. A Bezout identity is
    supplied explicitly, rather than invoking coprimality APIs. -/
theorem reduction_factor_dvd_sq (p q a b g u v : ℤ)
    (hbez : a * u + b * v = 1)
    (hx : g ∣ p * b - q * a) (hy : g ∣ q * b) : g ∣ q ^ 2 := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  refine ⟨(p * t - q * s) * u + q * t * v, ?_⟩
  calc
    q ^ 2 = q ^ 2 * (a * u + b * v) := by rw [hbez, mul_one]
    _ = (p * (q * b) - q * (p * b - q * a)) * u + q * (q * b) * v := by ring
    _ = g * ((p * t - q * s) * u + q * t * v) := by rw [ht, hs]; ring

/-- ((A_{n+1}, B_{n+1}), (A_n, B_n)). The initial diagonal
    Padé numerator and denominator pairs are (1,1) and (3,1). -/
def pade : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((3, 1), (1, 1))
  | n + 1 =>
      let s := pade n
      let c : ℤ := 4 * (n : ℤ) + 6
      ((c * s.1.1 + s.2.1, c * s.1.2 + s.2.2), s.1)

def det (s : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ :=
  s.1.1 * s.2.2 - s.1.2 * s.2.1

theorem pade_det_step (n : ℕ) : det (pade (n+1)) = -det (pade n) := by
  simp only [pade, det]
  ring

theorem pade_det_sign (n : ℕ) : det (pade n) = 2 ∨ det (pade n) = -2 := by
  induction n with
  | zero => left; norm_num [pade, det]
  | succ n ih =>
      rcases ih with h | h
      · right; rw [pade_det_step, h]
      · left; rw [pade_det_step, h] <;> norm_num

/-- Every denominator in the recurrence is odd. -/
theorem pade_odd (n : ℕ) : ∃ r s : ℤ,
    (pade n).1.2 = 2*r+1 ∧ (pade n).2.2 = 2*s+1 := by
  induction n with
  | zero => exact ⟨0, 0, by norm_num [pade], by norm_num [pade]⟩
  | succ n ih =>
      obtain ⟨r, s, hr, hs⟩ := ih
      refine ⟨(2 * (n : ℤ) + 3) * (2*r+1) + s, r, ?_, ?_⟩
      · change (4 * (n : ℤ) + 6) * (pade n).1.2 + (pade n).2.2 = _
        rw [hr, hs]
        ring
      · exact hr

/-- The determinant ±2 and odd denominator imply a Bezout identity. -/
theorem pade_bezout (n : ℕ) : ∃ u v : ℤ,
    (pade n).1.1 * u + (pade n).1.2 * v = 1 := by
  obtain ⟨r, s, hr, hs⟩ := pade_odd n
  rcases pade_det_sign n with h | h
  · change (pade n).1.1 * (pade n).2.2 -
      (pade n).1.2 * (pade n).2.1 = 2 at h
    refine ⟨-r * (pade n).2.2, 1 + r * (pade n).2.1, ?_⟩
    linear_combination (-r) * h + hr
  · change (pade n).1.1 * (pade n).2.2 -
      (pade n).1.2 * (pade n).2.1 = -2 at h
    refine ⟨r * (pade n).2.2, 1 - r * (pade n).2.1, ?_⟩
    linear_combination r * h + hr

theorem pade_reduction_factor_dvd (n : ℕ) (p q g : ℤ)
    (hx : g ∣ p * (pade n).1.2 - q * (pade n).1.1)
    (hy : g ∣ q * (pade n).1.2) : g ∣ q^2 := by
  obtain ⟨u, v, huv⟩ := pade_bezout n
  exact reduction_factor_dvd_sq p q _ _ g u v huv hx hy

/-- The local identity that collapses a reflected odd-length modular
    block of recurrence matrices. True over any commutative ring. -/
def step {R : Type*} [Ring R] (c : R) (s : R × R) : R × R :=
  (c * s.1 + s.2, s.1)

def flipPair {R : Type*} (s : R × R) : R × R := (s.2, s.1)

theorem reflected_step {R : Type*} [CommRing R] (c : R) (s : R × R) :
    step (-c) (flipPair (step c s)) = flipPair s := by
  apply Prod.ext <;> simp [step, flipPair] <;> ring

/-- Exact error under reflection about a rational constant. -/
theorem reflected_error (x y : ℝ) (p q a b : ℤ)
    (hq : q ≠ 0) (hb : b ≠ 0)
    (hxy : x + y = (p : ℝ) / (q : ℝ)) :
    x - ((p*b-q*a : ℤ) : ℝ) / ((q*b : ℤ) : ℝ) =
      -(y - (a : ℝ) / (b : ℝ)) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hx : x = (p : ℝ) / (q : ℝ) - y := by linarith only [hxy]
  rw [hx]
  push_cast
  field_simp [hqR, hbR] <;> ring

/-- Squared-denominator error scales exactly by (q/g)^2. The parameter
    g denotes a cancellation factor; a separate lemma bounds it above. -/
theorem reflected_square_error (x y : ℝ) (p q a b g : ℤ)
    (hq : q ≠ 0) (hb : b ≠ 0)
    (hxy : x + y = (p : ℝ) / (q : ℝ)) :
    (((q : ℝ) * (b : ℝ)) / (g : ℝ))^2 *
      |x - ((p*b-q*a : ℤ) : ℝ) / ((q*b : ℤ) : ℝ)| =
    ((q : ℝ) / (g : ℝ))^2 * ((b : ℝ)^2 * |y - (a : ℝ) / (b : ℝ)|) := by
  rw [reflected_error x y p q a b hq hb hxy, abs_neg]
  simp only [div_eq_mul_inv]
  ring

#print axioms reduction_factor_dvd_sq
#print axioms pade_det_step
#print axioms pade_det_sign
#print axioms pade_odd
#print axioms pade_bezout
#print axioms pade_reduction_factor_dvd
#print axioms reflected_step
#print axioms reflected_error
#print axioms reflected_square_error

end PiPlusE.Round2
