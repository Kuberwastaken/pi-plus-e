import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

open Real Filter Topology

namespace R4

/-- Sign-synchronised shared-denominator criterion.  If an integer sequence `q` makes `q n * x`
and `q n * y` both converge to integers, and infinitely often the two errors are both strictly
positive, then `x + y` is irrational.  (Nonvanishing comes from positivity, as in Apéry-type
proofs, instead of from a divisibility condition.) -/
theorem irrational_add_of_same_sign (x y : ℝ) (q P R : ℕ → ℤ)
    (hx : Tendsto (fun n => (q n : ℝ) * x - P n) atTop (𝓝 0))
    (hy : Tendsto (fun n => (q n : ℝ) * y - R n) atTop (𝓝 0))
    (hpos : ∃ᶠ n in atTop, 0 < (q n : ℝ) * x - P n ∧ 0 < (q n : ℝ) * y - R n) :
    Irrational (x + y) := by
  rintro ⟨r, hr⟩
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hxy : (r.den : ℝ) * (x + y) = r.num := by
    rw [← hr, Rat.cast_def]; field_simp
  have hint : ∀ n, (r.den : ℝ) * (((q n : ℝ) * x - P n) + ((q n : ℝ) * y - R n)) =
      ((q n * r.num - r.den * (P n + R n) : ℤ) : ℝ) := by
    intro n; push_cast; linear_combination (q n : ℝ) * hxy
  have hlim : Tendsto (fun n => (r.den : ℝ) * (((q n : ℝ) * x - P n) + ((q n : ℝ) * y - R n)))
      atTop (𝓝 0) := by simpa using (hx.add hy).const_mul (r.den : ℝ)
  have hev : ∀ᶠ n in atTop,
      (r.den : ℝ) * (((q n : ℝ) * x - P n) + ((q n : ℝ) * y - R n)) < 1 := by
    have := (Metric.tendsto_nhds.mp hlim) 1 one_pos
    filter_upwards [this] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact lt_of_le_of_lt (le_abs_self _) hn
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (hpos.and_eventually hev).exists
  have hp : (0 : ℝ) < (r.den : ℝ) * (((q n : ℝ) * x - P n) + ((q n : ℝ) * y - R n)) := by
    positivity
  rw [hint n] at hp h3
  have a : (0 : ℤ) < q n * r.num - r.den * (P n + R n) := by exact_mod_cast hp
  have b : q n * r.num - r.den * (P n + R n) < (1 : ℤ) := by exact_mod_cast h3
  omega

/-- Specialisation to π and e (hypotheses mention π and e only separately). -/
theorem irrational_pi_add_e_of_same_sign (q P R : ℕ → ℤ)
    (hπ : Tendsto (fun n => (q n : ℝ) * π - P n) atTop (𝓝 0))
    (he : Tendsto (fun n => (q n : ℝ) * rexp 1 - R n) atTop (𝓝 0))
    (hpos : ∃ᶠ n in atTop, 0 < (q n : ℝ) * π - P n ∧ 0 < (q n : ℝ) * rexp 1 - R n) :
    Irrational (π + rexp 1) :=
  irrational_add_of_same_sign π (rexp 1) q P R hπ he hpos

/-- Consecutive-coprimality criterion: replaces the divisibility hypothesis of
`irrational_pi_add_e_of_simultaneous` by a property that integer recurrences with unit
trailing coefficient have automatically. -/
theorem irrational_add_of_coprime_consecutive (x y : ℝ) (q P R : ℕ → ℤ)
    (hx : Tendsto (fun n => (q n : ℝ) * x - P n) atTop (𝓝 0))
    (hy : Tendsto (fun n => (q n : ℝ) * y - R n) atTop (𝓝 0))
    (hcop : ∀ᶠ n in atTop, IsCoprime (q n) (q (n + 1)))
    (hnotint : ∀ m : ℤ, x + y ≠ m) :
    Irrational (x + y) := by
  rintro ⟨r, hr⟩
  have hxy : (r.den : ℝ) * (x + y) = r.num := by
    rw [← hr, Rat.cast_def]; field_simp
  have hint : ∀ n, (r.den : ℝ) * (((q n : ℝ) * x - P n) + ((q n : ℝ) * y - R n)) =
      ((q n * r.num - r.den * (P n + R n) : ℤ) : ℝ) := by
    intro n; push_cast; linear_combination (q n : ℝ) * hxy
  have hlim : Tendsto (fun n => (r.den : ℝ) * (((q n : ℝ) * x - P n) + ((q n : ℝ) * y - R n)))
      atTop (𝓝 0) := by simpa using (hx.add hy).const_mul (r.den : ℝ)
  have hev : ∀ᶠ n in atTop,
      |(r.den : ℝ) * (((q n : ℝ) * x - P n) + ((q n : ℝ) * y - R n))| < 1 := by
    have := (Metric.tendsto_nhds.mp hlim) 1 one_pos
    filter_upwards [this] with n hn
    simpa [Real.dist_eq] using hn
  have hcopnd : IsCoprime (r.den : ℤ) r.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := r.reduced
    simpa [Int.gcd, Nat.coprime_comm, Nat.Coprime] using this
  -- eventually den ∣ q n
  have hdvd : ∀ᶠ n in atTop, (r.den : ℤ) ∣ q n := by
    filter_upwards [hev] with n hn
    rw [hint n] at hn
    have hz : (q n * r.num - r.den * (P n + R n) : ℤ) = 0 := by
      have : |(q n * r.num - r.den * (P n + R n) : ℤ)| < 1 := by exact_mod_cast hn
      have := abs_lt.mp this
      omega
    exact hcopnd.dvd_of_dvd_mul_right ⟨P n + R n, by linarith⟩
  obtain ⟨n, h1, h2, h3⟩ := (hdvd.and ((tendsto_add_atTop_nat 1).eventually hdvd |>.and hcop)).exists
  have hu : IsUnit (r.den : ℤ) := by
    obtain ⟨a, b, hab⟩ := h3
    obtain ⟨c, hc⟩ := h1
    obtain ⟨d, hd⟩ := h2
    refine isUnit_of_dvd_one ⟨a * c + b * d, ?_⟩
    rw [← hab, hc, hd]; ring
  have hd1 : r.den = 1 := by
    have := Int.isUnit_iff.mp hu
    omega
  apply hnotint r.num
  rw [← hr, Rat.cast_def, hd1]; simp

/-- π + e is not an integer (5 < π + e < 6). -/
theorem pi_add_e_not_int : ∀ m : ℤ, π + rexp 1 ≠ m := by
  intro m hm
  have a1 := Real.pi_gt_three
  have a2 := Real.pi_lt_d2
  have a3 := Real.exp_one_gt_d9
  have a4 := Real.exp_one_lt_d9
  have lo : ((5 : ℤ) : ℝ) < (m : ℝ) := by push_cast; rw [← hm]; linarith
  have hi : (m : ℝ) < ((6 : ℤ) : ℝ) := by push_cast; rw [← hm]; linarith
  have lo' : 5 < m := by exact_mod_cast lo
  have hi' : m < 6 := by exact_mod_cast hi
  omega

theorem irrational_pi_add_e_of_coprime_consecutive (q P R : ℕ → ℤ)
    (hπ : Tendsto (fun n => (q n : ℝ) * π - P n) atTop (𝓝 0))
    (he : Tendsto (fun n => (q n : ℝ) * rexp 1 - R n) atTop (𝓝 0))
    (hcop : ∀ᶠ n in atTop, IsCoprime (q n) (q (n + 1))) :
    Irrational (π + rexp 1) :=
  irrational_add_of_coprime_consecutive π (rexp 1) q P R hπ he hcop pi_add_e_not_int

#print axioms irrational_pi_add_e_of_same_sign
#print axioms irrational_pi_add_e_of_coprime_consecutive

end R4
