/-
Bridge: the target of this repository, `Irrational (π + e)`, as a corollary of the statement
`AlgebraicIndependent ℚ ![e, π]`.

That statement is the Lean theorem `OAI.NumberTheory.Transcendence.Exponential.algebraicIndependent_e_pi`
in OpenAI's December 2026 release (github.com/openai/math). It is taken here as a HYPOTHESIS: nothing in
this file proves it, and this repository does not build or re-verify OpenAI's proof.
Checked against Lean 4.33.1 + Mathlib 0df444a; axioms: propext, Classical.choice, Quot.sound.
-/
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds

open MvPolynomial

namespace Bridge

/-- A polynomial in two algebraically independent reals takes a rational value only if it is constant. -/
theorem irrational_aeval_of_not_const {x : Fin 2 → ℝ} (h : AlgebraicIndependent ℚ x)
    (p : MvPolynomial (Fin 2) ℚ) (hp : ∀ c : ℚ, p ≠ C c) : Irrational (aeval x p) := by
  rintro ⟨q, hq⟩
  have h0 : aeval x (p - C q) = 0 := by
    rw [map_sub, aeval_C, ← hq]; simp
  have h1 : p - C q = 0 := by
    have hinj := h
    rw [AlgebraicIndependent, injective_iff_map_eq_zero] at hinj
    exact hinj _ h0
  exact hp q (sub_eq_zero.mp h1)

private theorem X_add_X_ne_C (c : ℚ) : (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ≠ C c := by
  intro h
  have h1 := congrArg (eval (![1, 0] : Fin 2 → ℚ)) h
  have h2 := congrArg (eval (![0, 0] : Fin 2 → ℚ)) h
  simp at h1 h2
  linarith

private theorem X_mul_X_ne_C (c : ℚ) : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ≠ C c := by
  intro h
  have h1 := congrArg (eval (![1, 1] : Fin 2 → ℚ)) h
  have h2 := congrArg (eval (![0, 0] : Fin 2 → ℚ)) h
  simp at h1 h2
  linarith

private theorem X_sub_X_ne_C (c : ℚ) : (X 1 - X 0 : MvPolynomial (Fin 2) ℚ) ≠ C c := by
  intro h
  have h1 := congrArg (eval (![0, 1] : Fin 2 → ℚ)) h
  have h2 := congrArg (eval (![0, 0] : Fin 2 → ℚ)) h
  simp at h1 h2
  linarith

/-- The target of this repository, given algebraic independence of `e` and `π`. -/
theorem irrational_pi_add_e (h : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]) :
    Irrational (Real.pi + Real.exp 1) := by
  have := irrational_aeval_of_not_const h (X 0 + X 1) X_add_X_ne_C
  simpa [add_comm] using this

theorem irrational_pi_mul_e (h : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]) :
    Irrational (Real.pi * Real.exp 1) := by
  have := irrational_aeval_of_not_const h (X 0 * X 1) X_mul_X_ne_C
  simpa [mul_comm] using this

theorem irrational_pi_sub_e (h : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]) :
    Irrational (Real.pi - Real.exp 1) := by
  have := irrational_aeval_of_not_const h (X 1 - X 0) X_sub_X_ne_C
  simpa using this

end Bridge

#print axioms Bridge.irrational_pi_add_e
#print axioms Bridge.irrational_pi_mul_e
#print axioms Bridge.irrational_pi_sub_e
