/-
Round 8 landing pads (all category (c): equivalent-strength restatements, NOT a proof of the target).

* `irrational_of_tendsto_irrational`: if integer multiples q_n θ, taken mod 1, converge to an
  irrational number, then θ is irrational.  (A rational θ = a/b has q_n θ mod 1 in the finite set (1/b)ℤ/ℤ.)
* `irrational_pi_add_e_of_shift`: if N_k + 1 are good denominators for e and N_k are good
  denominators for π (errors → 0), then π + e is irrational.  No divisibility side condition and no
  quantifier over the hypothetical denominator b (compare `irrational_pi_add_e_of_simultaneous`).
* `irrational_pi_add_e_of_factorial_sharp`: b-free factorial criterion: it suffices that
  dist(m!·π, ℤ) > (m+2)/(m+1)² for infinitely many m.  (The repo's `irrational_pi_add_e_of_factorial`
  asks this for every multiple b·m!, with a fixed ε; b = 1 and ε ~ 1/m already suffice.)
-/
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds

open Real Filter Topology

namespace R8

theorem irrational_of_tendsto_irrational (θ s : ℝ) (q P : ℕ → ℤ)
    (h : Tendsto (fun n => (q n : ℝ) * θ - P n) atTop (𝓝 s)) (hs : Irrational s) :
    Irrational θ := by
  rintro ⟨r, rfl⟩
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hr : (r.den : ℝ) * (r : ℝ) = r.num := by
    rw [Rat.cast_def]; field_simp
  have hint : ∀ n, (r.den : ℝ) * ((q n : ℝ) * (r : ℝ) - P n) =
      ((q n * r.num - r.den * P n : ℤ) : ℝ) := by
    intro n; push_cast; linear_combination (q n : ℝ) * hr
  have hlim : Tendsto (fun n => ((q n * r.num - r.den * P n : ℤ) : ℝ)) atTop
      (𝓝 ((r.den : ℝ) * s)) := by
    have := h.const_mul (r.den : ℝ)
    refine this.congr fun n => hint n
  have hcl : IsClosed (Set.range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  obtain ⟨k, hk⟩ := hcl.mem_of_tendsto hlim (Eventually.of_forall fun n => Set.mem_range_self _)
  apply hs
  refine ⟨(k : ℚ) / r.den, ?_⟩
  push_cast
  rw [hk]; field_simp

/-- "N good for π, N+1 good for e": if (N_k+1)·e and N_k·π both tend to integers, π + e is irrational. -/
theorem irrational_pi_add_e_of_shift (N P R : ℕ → ℤ)
    (hπ : Tendsto (fun k => (N k : ℝ) * π - P k) atTop (𝓝 0))
    (he : Tendsto (fun k => ((N k : ℝ) + 1) * rexp 1 - R k) atTop (𝓝 0)) :
    Irrational (π + rexp 1) := by
  have hlim : Tendsto (fun k => (((N k + 1 : ℤ) : ℝ)) * (π + rexp 1) - ((P k + R k : ℤ) : ℝ))
      atTop (𝓝 π) := by
    have := (hπ.add he).const_add π
    simp only [add_zero] at this
    refine this.congr fun k => ?_
    push_cast; ring
  exact irrational_of_tendsto_irrational _ π (fun k => N k + 1) (fun k => P k + R k) hlim
    irrational_pi

theorem factorial_mul_exp_one_near_int (m : ℕ) :
    ∃ N : ℤ, |(m.factorial : ℝ) * rexp 1 - N| ≤ (m + 2) / ((m + 1) * (m + 1)) := by
  have hb := Real.exp_bound (x := 1) (by simp) (n := m + 1) (by omega)
  simp only [one_pow, abs_one, one_mul] at hb
  refine ⟨((∑ k ∈ Finset.range (m + 1), m.factorial / k.factorial : ℕ) : ℤ), ?_⟩
  have hsum : (((∑ k ∈ Finset.range (m + 1), m.factorial / k.factorial : ℕ) : ℤ) : ℝ) =
      (m.factorial : ℝ) * ∑ k ∈ Finset.range (m + 1), 1 / (k.factorial : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
    rw [Nat.cast_div (Nat.factorial_dvd_factorial hk') (by positivity)]
    field_simp
  rw [hsum, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  calc (m.factorial : ℝ) * |rexp 1 - ∑ k ∈ Finset.range (m + 1), 1 / (k.factorial : ℝ)|
      ≤ (m.factorial : ℝ) * (((m + 1).succ : ℝ) / ((m + 1).factorial * (m + 1 : ℕ))) := by
        gcongr
    _ = (m + 2) / ((m + 1) * (m + 1)) := by
        rw [Nat.factorial_succ]; push_cast; field_simp; ring

/-- b-free factorial criterion. -/
theorem irrational_pi_add_e_of_factorial_sharp
    (h : ∃ᶠ (m : ℕ) in atTop, ∀ N : ℤ,
      ((m : ℝ) + 2) / ((m + 1) * (m + 1)) < |(m.factorial : ℝ) * π - N|) :
    Irrational (π + rexp 1) := by
  rintro ⟨r, hr⟩
  obtain ⟨m, hm, hge⟩ := (h.and_eventually (eventually_ge_atTop r.den)).exists
  obtain ⟨k, hk⟩ := Nat.dvd_factorial r.pos hge
  obtain ⟨N0, hN0⟩ := factorial_mul_exp_one_near_int m
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hsum : (m.factorial : ℝ) * (π + rexp 1) = ((k * r.num : ℤ) : ℝ) := by
    rw [← hr, Rat.cast_def, hk]; push_cast; field_simp
  have key : (m.factorial : ℝ) * π - ((k * r.num - N0 : ℤ) : ℝ)
      = -((m.factorial : ℝ) * rexp 1 - N0) := by
    push_cast at hsum ⊢; linear_combination hsum
  have := hm (k * r.num - N0)
  rw [key, abs_neg] at this
  exact absurd hN0 (not_le.mpr this)

end R8

#print axioms R8.irrational_of_tendsto_irrational
#print axioms R8.irrational_pi_add_e_of_shift
#print axioms R8.irrational_pi_add_e_of_factorial_sharp
