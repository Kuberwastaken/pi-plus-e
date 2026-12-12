/-
# Round 26: the space of rational relations between π and ℚ[e] has dimension at most one (unconditional)

`Transcendental ℚ e` is proved in Round23/Hermite.lean from Mathlib's analytic part of Lindemann–Weierstrass;
here it is taken as a hypothesis `he` so that this file stands alone.

* `relation_unique` : if β₁·π + f(e) and β₂·π + g(e) are both rational (β's rational, f, g ∈ ℚ[X]),
  then β₂·f − β₁·g is a constant polynomial.
* `at_most_one_power` : at most one pair (β, m), β ∈ ℚ nonzero, m ≥ 1, makes β·π + e^m rational.
  So among π + e, π − e, 2π + e, π + e², 3π − e⁵, … at most one number is rational.

No `sorry`, no `native_decide`.
-/
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Algebraic.Integral

open Real Polynomial

namespace OneDim

theorem relation_unique (he : Transcendental ℚ (rexp 1)) (β₁ β₂ : ℚ) (f g : ℚ[X])
    (hf : ¬ Irrational ((β₁:ℝ) * π + aeval (rexp 1) f))
    (hg : ¬ Irrational ((β₂:ℝ) * π + aeval (rexp 1) g)) :
    ∃ c : ℚ, C β₂ * f - C β₁ * g = C c := by
  rw [Irrational, not_not] at hf hg
  obtain ⟨r, hr⟩ := hf
  obtain ⟨s, hs⟩ := hg
  refine ⟨β₂ * r - β₁ * s, ?_⟩
  have h0 : aeval (rexp 1) (C β₂ * f - C β₁ * g - C (β₂ * r - β₁ * s)) = 0 := by
    simp only [map_sub, map_mul, aeval_C, eq_ratCast]
    have e1 : aeval (rexp 1) f = (r:ℝ) - β₁ * π := by linarith
    have e2 : aeval (rexp 1) g = (s:ℝ) - β₂ * π := by linarith
    rw [e1, e2]; ring
  have := (transcendental_iff.1 he) _ h0
  linear_combination this

theorem at_most_one_power (he : Transcendental ℚ (rexp 1)) (β₁ β₂ : ℚ) (m n : ℕ)
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (h₁ : ¬ Irrational ((β₁:ℝ) * π + rexp 1 ^ m)) (h₂ : ¬ Irrational ((β₂:ℝ) * π + rexp 1 ^ n)) :
    β₁ = β₂ ∧ m = n := by
  have h₁' : ¬ Irrational ((β₁:ℝ) * π + aeval (rexp 1) (X ^ m : ℚ[X])) := by simpa using h₁
  have h₂' : ¬ Irrational ((β₂:ℝ) * π + aeval (rexp 1) (X ^ n : ℚ[X])) := by simpa using h₂
  obtain ⟨c, hc⟩ := relation_unique he β₁ β₂ (X ^ m) (X ^ n) h₁' h₂'
  have hmn : m = n := by
    by_contra hne
    have := congrArg (fun p : ℚ[X] => p.coeff m) hc
    simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C] at this
    simp [hne, hm.ne'] at this
    exact hβ₂ this
  refine ⟨?_, hmn⟩
  subst hmn
  have := congrArg (fun p : ℚ[X] => p.coeff m) hc
  simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C] at this
  simp [hm.ne'] at this
  linarith

end OneDim
#print axioms OneDim.relation_unique
#print axioms OneDim.at_most_one_power
