import Mathlib

/-!
# Pi plus e: unconditional partial results and a certificate interface.

No conjectural declarations are installed. The target is a Prop, not a theorem.
This draft has not been checked by Lean in the authoring environment.
-/

namespace PiPlusE

abbrev x : ℝ := Real.pi + Real.exp 1

def Target : Prop := Irrational x

/-- Every rational strictly between unimodular neighbors has a large denominator. -/
theorem farey_gap (z : ℝ) (a b c d p q : ℤ)
    (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (hdet : b * c - a * d = 1)
    (hl : (a : ℝ) / (b : ℝ) < z)
    (hu : z < (c : ℝ) / (d : ℝ))
    (hz : z = (p : ℝ) / (q : ℝ)) : b + d ≤ q := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [hz] at hl hu
  have hleft : (a : ℝ) * (q : ℝ) < (p : ℝ) * (b : ℝ) :=
    (div_lt_div_iff₀ hbR hqR).mp hl
  have hright : (p : ℝ) * (d : ℝ) < (c : ℝ) * (q : ℝ) :=
    (div_lt_div_iff₀ hqR hdR).mp hu
  have hli : a * q < p * b := by exact_mod_cast hleft
  have hri : p * d < c * q := by exact_mod_cast hright
  have h1 : 1 ≤ p * b - a * q := by omega
  have h2 : 1 ≤ c * q - p * d := by omega
  calc
    b + d = d * 1 + b * 1 := by ring
    _ ≤ d * (p * b - a * q) + b * (c * q - p * d) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hd.le)
        (mul_le_mul_of_nonneg_left h2 hb.le)
    _ = q * (b * c - a * d) := by ring
    _ = q := by rw [hdet, mul_one]

/-- A finite interval using existing mathlib bounds, not floating-point estimates. -/
theorem interval : (16687677659 : ℝ) / 2847787561 < x ∧
    x < (4617039282 : ℝ) / 787907539 := by
  have he := abs_le.mp Real.exp_one_near_20
  have heL : (363916618873 : ℝ) / 133877442384 - 1 / 10 ^ 20 ≤ Real.exp 1 := by
    linarith only [he.1]
  have heU : Real.exp 1 ≤ (363916618873 : ℝ) / 133877442384 + 1 / 10 ^ 20 := by
    linarith only [he.2]
  have hlo : (16687677659 : ℝ) / 2847787561 ≤
      (3.14159265358979323846 : ℝ) +
      363916618873 / 133877442384 - 1 / 10 ^ 20 := by norm_num
  have hhi : (3.14159265358979323847 : ℝ) +
      363916618873 / 133877442384 + 1 / 10 ^ 20 ≤
      (4617039282 : ℝ) / 787907539 := by norm_num
  constructor
  · change (16687677659 : ℝ) / 2847787561 < Real.pi + Real.exp 1
    linarith only [hlo, heL, Real.pi_gt_d20]
  · change Real.pi + Real.exp 1 < (4617039282 : ℝ) / 787907539
    linarith only [hhi, heU, Real.pi_lt_d20]

/-- Excludes every positive denominator smaller than 3,635,695,100. -/
theorem denominator_lower_bound (p q : ℤ) (hq : 0 < q)
    (h : x = (p : ℝ) / (q : ℝ)) : 3635695100 ≤ q := by
  have H := farey_gap x 16687677659 2847787561 4617039282 787907539 p q
    (by norm_num) (by norm_num) hq (by norm_num) interval.1 interval.2 h
  norm_num at H
  exact H

/-- If z=p/q, a sufficiently small integer linear form must vanish. -/
theorem small_form_zero_of_rational (z : ℝ) (p q a b : ℤ)
    (hq : q ≠ 0) (hz : z = (p : ℝ) / (q : ℝ))
    (hsmall : |(a : ℝ) * z + (b : ℝ)| < 1 / |(q : ℝ)|) :
    (a : ℝ) * z + (b : ℝ) = 0 := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hqpos : 0 < |(q : ℝ)| := abs_pos.mpr hqR
  have hzq : z * (q : ℝ) = (p : ℝ) := (eq_div_iff hqR).mp hz
  have hmul : (q : ℝ) * ((a : ℝ) * z + (b : ℝ)) =
      ((a * p + b * q : ℤ) : ℝ) := by
    calc
      (q : ℝ) * ((a : ℝ) * z + (b : ℝ)) =
          (a : ℝ) * (z * (q : ℝ)) + (b : ℝ) * (q : ℝ) := by ring
      _ = ((a * p + b * q : ℤ) : ℝ) := by rw [hzq] <;> push_cast <;> ring
  by_contra hne
  have hneZ : a * p + b * q ≠ 0 := by
    intro h0
    have h0R : ((a * p + b * q : ℤ) : ℝ) = 0 := by exact_mod_cast h0
    exact (mul_ne_zero hqR hne) (hmul.trans h0R)
  have habs : (1 : ℝ) ≤ |((a * p + b * q : ℤ) : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hneZ)
  rw [← hmul, abs_mul] at habs
  have hlt : |(q : ℝ)| * |(a : ℝ) * z + (b : ℝ)| < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hqpos).mp hsmall
  exact (not_lt_of_ge habs) hlt

/-- Apéry-style criterion. The existence hypothesis must be proved separately. -/
theorem irrational_of_small_forms (z : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ a b : ℤ,
      (a : ℝ) * z + (b : ℝ) ≠ 0 ∧ |(a : ℝ) * z + (b : ℝ)| < ε) :
    Irrational z := by
  rw [irrational_iff_ne_rational]
  intro p q hq hz
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  obtain ⟨a, b, hne, hs⟩ := h (1 / |(q : ℝ)|) (one_div_pos.mpr (abs_pos.mpr hqR))
  exact hne (small_form_zero_of_rational z p q a b hq hz hs)

/-- Two small forms with a nonzero integer determinant avoid an analytic
    nonvanishing argument for an individual form. Still a reduction, not a proof
    of the existence of the pairs. -/
theorem irrational_of_two_forms (z : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ a b c d : ℤ,
      a * d - b * c ≠ 0 ∧
      |(a : ℝ) * z + (b : ℝ)| < ε ∧ |(c : ℝ) * z + (d : ℝ)| < ε) :
    Irrational z := by
  apply irrational_of_small_forms z
  intro ε hε
  obtain ⟨a, b, c, d, hdet, ha, hc⟩ := h ε hε
  by_cases h0 : (a : ℝ) * z + (b : ℝ) = 0
  · refine ⟨c, d, ?_, hc⟩
    intro h1
    have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 0 := by
      calc
        (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) =
            (a : ℝ) * ((c : ℝ) * z + (d : ℝ)) -
            (c : ℝ) * ((a : ℝ) * z + (b : ℝ)) := by ring
        _ = 0 := by rw [h0, h1] <;> ring
    apply hdet
    exact_mod_cast hdetR
  · exact ⟨a, b, h0, ha⟩

/-- Sufficient open target, kept as a proposition, not assumed. -/
def CertificateTarget : Prop := ∀ ε : ℝ, 0 < ε → ∃ a b c d : ℤ,
    a * d - b * c ≠ 0 ∧
    |(a : ℝ) * x + (b : ℝ)| < ε ∧ |(c : ℝ) * x + (d : ℝ)| < ε

theorem certificate_implies_target (h : CertificateTarget) : Target :=
  irrational_of_two_forms x h

#print axioms farey_gap
#print axioms interval
#print axioms denominator_lower_bound
#print axioms small_form_zero_of_rational
#print axioms irrational_of_small_forms
#print axioms irrational_of_two_forms
#print axioms certificate_implies_target

end PiPlusE
