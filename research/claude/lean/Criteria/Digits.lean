/-
Exact factorial-digit criterion (the correct form of sub-claim S1).

If π + e = a/b then for every m ≥ max(b,1) the factorial-base digit of π at position m+1,
  ⌊(m+1)!·π⌋ − (m+1)·⌊m!·π⌋,
equals m − 1 (that is, "n − 2" at position n = m+1).  Hence infinitely many digits ≠ n − 2
give irrationality.  This hypothesis is strictly weaker than the distance inequality of
`R8.irrational_pi_add_e_of_factorial_sharp` (which is sufficient but not equivalent).
No `sorry`, no `native_decide`.  This does NOT prove π + e irrational: nothing is known about the digits.
-/
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds

open Real Filter Topology

namespace R9

theorem digit_of_rational (r : ℚ) (hr : (r : ℝ) = π + rexp 1) (m : ℕ) (hm : r.den ≤ m) (hm1 : 1 ≤ m) :
    ⌊((m + 1).factorial : ℝ) * π⌋ - ((m : ℤ) + 1) * ⌊(m.factorial : ℝ) * π⌋ = (m : ℤ) - 1 := by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial r.pos hm
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hfpos : (0 : ℝ) < m.factorial := by positivity
  -- e side
  have hsum : (((∑ j ∈ Finset.range (m + 1), m.factorial / j.factorial : ℕ) : ℤ) : ℝ) =
      (m.factorial : ℝ) * ∑ j ∈ Finset.range (m + 1), 1 / (j.factorial : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (by positivity)]
    field_simp
  set S : ℤ := ((∑ j ∈ Finset.range (m + 1), m.factorial / j.factorial : ℕ) : ℤ) with hS
  set ρ : ℝ := (m.factorial : ℝ) * rexp 1 - S with hρ
  have hup : ρ ≤ ((m : ℝ) + 2) / ((m + 1) * (m + 1)) := by
    have hb := Real.exp_bound (x := 1) (by simp) (n := m + 1) (by omega)
    simp only [one_pow, abs_one, one_mul] at hb
    have hb' := (abs_le.mp hb).2
    rw [hρ, hsum, ← mul_sub]
    calc (m.factorial : ℝ) * (rexp 1 - ∑ j ∈ Finset.range (m + 1), 1 / (j.factorial : ℝ))
        ≤ (m.factorial : ℝ) * (((m + 1).succ : ℝ) / ((m + 1).factorial * (m + 1 : ℕ))) := by
          gcongr
      _ = ((m : ℝ) + 2) / ((m + 1) * (m + 1)) := by
          rw [Nat.factorial_succ]; push_cast; field_simp; ring
  have hlo : 1 / ((m : ℝ) + 1) < ρ := by
    have hl := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one (m + 3)
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hl
    simp only [one_pow] at hl
    have h1 : (m.factorial : ℝ) * (1 / ((m + 1).factorial : ℝ)) = 1 / ((m : ℝ) + 1) := by
      rw [Nat.factorial_succ]; push_cast; field_simp
    have h2 : (0 : ℝ) < (m.factorial : ℝ) * (1 / ((m + 1 + 1).factorial : ℝ)) := by positivity
    have : (m.factorial : ℝ) * (∑ j ∈ Finset.range (m + 1), 1 / (j.factorial : ℝ)
        + 1 / ((m + 1).factorial : ℝ) + 1 / ((m + 1 + 1).factorial : ℝ))
        ≤ (m.factorial : ℝ) * rexp 1 := by gcongr
    rw [hρ, hsum]; nlinarith [this, h1, h2]
  -- π side
  have hprod : (m.factorial : ℝ) * (π + rexp 1) = ((k * r.num : ℤ) : ℝ) := by
    rw [← hr, Rat.cast_def, hk]; push_cast; field_simp
  have hπ : (m.factorial : ℝ) * π = ((k * r.num - S : ℤ) : ℝ) - ρ := by
    rw [hρ]; push_cast at hprod ⊢; linarith
  have hρ1 : ρ ≤ 1 := by
    refine hup.trans ?_
    rw [div_le_one (by positivity)]; nlinarith
  have hρ0 : 0 < ρ := lt_trans (by positivity) hlo
  have hmρ_lo : 1 < ((m : ℝ) + 1) * ρ := by
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have := mul_lt_mul_of_pos_left hlo hpos
    rwa [mul_one_div_cancel hpos.ne'] at this
  have hmρ_up : ((m : ℝ) + 1) * ρ ≤ 2 := by
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h3 : ((m : ℝ) + 1) * ρ ≤ ((m : ℝ) + 1) * (((m : ℝ) + 2) / ((m + 1) * (m + 1))) :=
      mul_le_mul_of_nonneg_left hup hpos.le
    have h4 : ((m : ℝ) + 1) * (((m : ℝ) + 2) / ((m + 1) * (m + 1))) = ((m : ℝ) + 2) / (m + 1) := by
      field_simp
    have h5 : ((m : ℝ) + 2) / (m + 1) ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
    linarith
  have hfl1 : ⌊(m.factorial : ℝ) * π⌋ = k * r.num - S - 1 := by
    rw [Int.floor_eq_iff, hπ]; push_cast; constructor <;> linarith
  have hfl2 : ⌊((m + 1).factorial : ℝ) * π⌋ = ((m : ℤ) + 1) * (k * r.num - S) - 2 := by
    have hfac : ((m + 1).factorial : ℝ) * π = ((m : ℝ) + 1) * ((m.factorial : ℝ) * π) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [Int.floor_eq_iff, hfac, hπ]; push_cast; constructor <;> nlinarith
  rw [hfl1, hfl2]; ring

/-- Exact digit criterion: infinitely many factorial-base digits of π different from "n − 2". -/
theorem irrational_pi_add_e_of_digits
    (h : ∃ᶠ (m : ℕ) in atTop,
      ⌊((m + 1).factorial : ℝ) * π⌋ - ((m : ℤ) + 1) * ⌊(m.factorial : ℝ) * π⌋ ≠ (m : ℤ) - 1) :
    Irrational (π + rexp 1) := by
  rintro ⟨r, hr⟩
  obtain ⟨m, hm, hge⟩ := (h.and_eventually (eventually_ge_atTop (r.den + 1))).exists
  exact hm (digit_of_rational r hr m (by omega) (by omega))

end R9

#print axioms R9.digit_of_rational
#print axioms R9.irrational_pi_add_e_of_digits
