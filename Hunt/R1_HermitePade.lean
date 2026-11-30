/-
Route r1 (simultaneous Hermite–Padé, shared denominator): the arithmetic side of the landing pad.

* `den_dvd_eventually_of_rational`: if π + e = r ∈ ℚ, then EVERY simultaneous-approximation
  sequence q_n (q_n π → ℤ, q_n e → ℤ) is eventually divisible by r.den.  So the `hdiv` hypothesis
  of `irrational_pi_add_e_of_simultaneous` is never free: it is where the whole problem lives.
* `not_hdiv_of_eventually_dvd`: integrality mechanisms that make q_n divisible by every fixed b
  eventually (q_n = n!·…, lcm(1..n)·…, the standard E- and G-function denominators) can never
  satisfy `hdiv`; one must pass to primitive triples and control residues.
* `irrational_pi_add_e_of_rough`: a sufficient condition with no divisibility quantifier over b:
  a simultaneous approximation sequence whose q_n have no prime factor ≤ f n, f → ∞.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Irrational

open Real Filter Topology

namespace R1

/-- Necessity: a rational value of π + e forces its denominator to divide q_n eventually. -/
theorem den_dvd_eventually_of_rational (q P R : ℕ → ℤ)
    (hπ : Tendsto (fun n => (q n : ℝ) * π - P n) atTop (𝓝 0))
    (he : Tendsto (fun n => (q n : ℝ) * rexp 1 - R n) atTop (𝓝 0))
    (r : ℚ) (hr : (r : ℝ) = π + rexp 1) :
    ∀ᶠ n in atTop, (r.den : ℤ) ∣ q n := by
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hxy : (r.den : ℝ) * (π + rexp 1) = r.num := by
    rw [← hr, Rat.cast_def]; field_simp
  have hint : ∀ n, (r.den : ℝ) * (((q n : ℝ) * π - P n) + ((q n : ℝ) * rexp 1 - R n)) =
      ((q n * r.num - r.den * (P n + R n) : ℤ) : ℝ) := by
    intro n; push_cast; linear_combination (q n : ℝ) * hxy
  have hlim : Tendsto (fun n => (r.den : ℝ) * (((q n : ℝ) * π - P n) + ((q n : ℝ) * rexp 1 - R n)))
      atTop (𝓝 0) := by simpa using (hπ.add he).const_mul (r.den : ℝ)
  have hev : ∀ᶠ n in atTop,
      |(r.den : ℝ) * (((q n : ℝ) * π - P n) + ((q n : ℝ) * rexp 1 - R n))| < 1 := by
    have := (Metric.tendsto_nhds.mp hlim) 1 one_pos
    filter_upwards [this] with n hn
    simpa [Real.dist_eq] using hn
  filter_upwards [hev] with n hn
  rw [hint n] at hn
  have hz : (q n * r.num - r.den * (P n + R n) : ℤ) = 0 := by
    have : |(q n * r.num - r.den * (P n + R n) : ℤ)| < 1 := by exact_mod_cast hn
    have := abs_lt.mp this
    omega
  have hdvd : (r.den : ℤ) ∣ q n * r.num := ⟨P n + R n, by linarith⟩
  have hcop : IsCoprime (r.den : ℤ) r.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := r.reduced
    simpa [Int.gcd, Nat.coprime_comm, Nat.Coprime] using this
  exact hcop.dvd_of_dvd_mul_right hdvd

/-- Denominators that are eventually divisible by every fixed b (e.g. multiples of n! or of
lcm(1,…,n)) can never satisfy the divisibility hypothesis of the landing pad. -/
theorem not_hdiv_of_eventually_dvd (q : ℕ → ℤ) (h : ∀ b : ℕ, 2 ≤ b → ∀ᶠ n in atTop, (b : ℤ) ∣ q n) :
    ¬ (∀ b : ℕ, 2 ≤ b → ∃ᶠ n in atTop, ¬ (b : ℤ) ∣ q n) := by
  intro hd
  have := hd 2 le_rfl
  exact this ((h 2 le_rfl).mono fun n hn => by simpa using hn)

/-- Example of the previous lemma: factorial-divisible denominators. -/
theorem not_hdiv_of_factorial_dvd (q : ℕ → ℤ) (h : ∀ n, ((n.factorial : ℕ) : ℤ) ∣ q n) :
    ¬ (∀ b : ℕ, 2 ≤ b → ∃ᶠ n in atTop, ¬ (b : ℤ) ∣ q n) := by
  apply not_hdiv_of_eventually_dvd
  intro b _
  filter_upwards [eventually_ge_atTop b] with n hn
  exact dvd_trans (by exact_mod_cast Nat.dvd_factorial (by omega) hn) (h n)

/-- Rough-denominator criterion: simultaneous approximations whose denominators have only
large prime factors prove the target.  (Hypothesis: open; implied by nothing known.) -/
theorem irrational_pi_add_e_of_rough (q P R : ℕ → ℤ) (f : ℕ → ℕ)
    (hπ : Tendsto (fun n => (q n : ℝ) * π - P n) atTop (𝓝 0))
    (he : Tendsto (fun n => (q n : ℝ) * rexp 1 - R n) atTop (𝓝 0))
    (hf : Tendsto f atTop atTop)
    (hrough : ∀ (n p : ℕ), p.Prime → (p : ℤ) ∣ q n → f n < p) :
    Irrational (π + rexp 1) := by
  rintro ⟨r, hr⟩
  have hd := den_dvd_eventually_of_rational q P R hπ he r hr
  -- r.den ≥ 2 because 5 < π + e < 6
  have h2 : 2 ≤ r.den := by
    have hxy : (r.den : ℝ) * (π + rexp 1) = r.num := by
      rw [← hr, Rat.cast_def]; field_simp
    by_contra hlt
    have h1 : r.den = 1 := by have := r.pos; omega
    rw [h1] at hxy
    have a1 := Real.pi_gt_three
    have a2 := Real.pi_lt_d2
    have a3 := Real.exp_one_gt_d9
    have a4 := Real.exp_one_lt_d9
    have lo : ((5 : ℤ) : ℝ) < (r.num : ℝ) := by push_cast; rw [← hxy]; norm_num; linarith
    have hi : (r.num : ℝ) < ((6 : ℤ) : ℝ) := by push_cast; rw [← hxy]; norm_num; linarith
    have lo' : 5 < r.num := by exact_mod_cast lo
    have hi' : r.num < 6 := by exact_mod_cast hi
    omega
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show r.den ≠ 1 by omega)
  have hple : p ≤ r.den := Nat.le_of_dvd r.pos hpd
  obtain ⟨n, hn1, hn2⟩ := (hd.and (hf.eventually (eventually_ge_atTop r.den))).exists
  have hpq : (p : ℤ) ∣ q n := dvd_trans (by exact_mod_cast hpd) hn1
  have := hrough n p hp hpq
  omega

end R1

#print axioms R1.den_dvd_eventually_of_rational
#print axioms R1.not_hdiv_of_factorial_dvd
#print axioms R1.irrational_pi_add_e_of_rough
