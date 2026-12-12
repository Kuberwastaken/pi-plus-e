/-
# Round 14: what the free-family / positive-kernel hypothesis really asserts

`FreeFamily.irrational_combo_of_free`: the hypothesis of `irrational_pi_add_e_of_free` (Round 13) implies
that `A·e + B·π` is irrational for EVERY integer pair with `0 < A + 4B` and `0 < A·e + 2B`
(e.g. e+π, e+2π, 3e+π, 5e−π, −e+2π, ...).  So that hypothesis is strictly stronger than the target; this
is the Lean-checked half of ChatGPT's Round-14 classification (the cone 1/4 < u/v < e/2).

`Trivial.*`: ChatGPT's operator  T Q = (1+t²)[(t+1)Q'' + (t+5)Q' + Q]  integrates to boundary terms against
both weights, hence to 0 when Q and Q' vanish at 0 and 1.

No `sorry`, no `native_decide`.  This does NOT prove π + e irrational.
-/
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

open Real intervalIntegral Finset

namespace PosKernel
theorem irrational_of_pos_small_forms (θ : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ q n : ℤ, 0 < (q:ℝ) * θ + n ∧ (q:ℝ) * θ + n ≤ ε) : Irrational θ := by
  rintro ⟨r, rfl⟩
  have hb : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  obtain ⟨q, n, hpos, hle⟩ := h (1 / (2 * r.den)) (by positivity)
  have hr : (r.den : ℝ) * (r : ℝ) = r.num := by
    rw [Rat.cast_def]; field_simp
  have hint : (r.den : ℝ) * ((q:ℝ) * (r:ℝ) + n) = ((q * r.num + n * r.den : ℤ) : ℝ) := by
    push_cast; linear_combination (q:ℝ) * hr
  have h1 : (0:ℝ) < ((q * r.num + n * r.den : ℤ) : ℝ) := by rw [← hint]; positivity
  have h2 : ((q * r.num + n * r.den : ℤ) : ℝ) < 1 := by
    rw [← hint]
    calc (r.den : ℝ) * ((q:ℝ) * (r:ℝ) + n) ≤ (r.den : ℝ) * (1 / (2 * r.den)) :=
          mul_le_mul_of_nonneg_left hle hb.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have h1' : (0:ℤ) < q * r.num + n * r.den := by exact_mod_cast h1
  have h2' : q * r.num + n * r.den < 1 := by exact_mod_cast h2
  omega
end PosKernel

namespace FreeFamily
open Polynomial

noncomputable def Lp (U : ℝ[X]) : ℝ[X] := (5 * X - 1) * U + (X ^ 2 - 1) * derivative U
noncomputable def S1 (U : ℝ[X]) : ℝ[X] := (X - 1) * Lp U
noncomputable def Mp (U : ℝ[X]) : ℝ[X] := (1 + X) ^ 3 * (X - 1) ^ 2 * U
noncomputable def Sp (U : ℝ[X]) : ℝ[X] := (1 + X ^ 2) * S1 U
noncomputable def Gp (U : ℝ[X]) : ℝ[X] := (1 + X ^ 2) * Sp U
noncomputable def Pp (q : ℝ) (U : ℝ[X]) : ℝ[X] := C q + Gp U + derivative (Gp U)

lemma key1 (U : ℝ[X]) : derivative (Mp U) = (1 + X) ^ 2 * S1 U := by
  have h3 : (C (3:ℝ) : ℝ[X]) = 3 := map_ofNat C 3
  have h2 : (C (2:ℝ) : ℝ[X]) = 2 := map_ofNat C 2
  simp only [Mp, S1, Lp, derivative_mul, derivative_pow, derivative_add, derivative_sub,
    derivative_one, derivative_X, Nat.cast_ofNat, h3, h2]
  ring

lemma key2 (U : ℝ[X]) :
    Gp U + derivative (Gp U) = (1 + X ^ 2) * ((1 + X) ^ 2 * S1 U + derivative (Sp U)) := by
  have hd : derivative (1 + X ^ 2 : ℝ[X]) = 2 * X := by
    have h2 : (C (2:ℝ) : ℝ[X]) = 2 := map_ofNat C 2
    simp only [derivative_add, derivative_one, derivative_pow, derivative_X, Nat.cast_ofNat, h2]
    ring
  rw [Gp, derivative_mul, hd]
  generalize derivative (Sp U) = D
  simp only [Sp]
  ring

/-- The two coordinates separately, with arbitrary real multipliers `A`, `B`:
`∫ P·(A e^t + B·4/(1+t²)) = A·(q e − (q + U(0) + U'(0))) + B·(q π − (8U(0) + 4U'(0)))`. -/
theorem integral_free_AB (A B q : ℝ) (U : ℝ[X]) :
    (∫ t in (0:ℝ)..1, (Pp q U).eval t * (A * rexp t + B * (4 / (1 + t ^ 2))))
      = A * (q * rexp 1 - (q + U.eval 0 + (derivative U).eval 0))
        + B * (q * π - (8 * U.eval 0 + 4 * (derivative U).eval 0)) := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun t : ℝ => A * ((q + (Gp U).eval t) * rexp t)
        + B * (4 * q * Real.arctan t + 4 * ((Mp U).eval t + (Sp U).eval t)))
      ((Pp q U).eval t * (A * rexp t + B * (4 / (1 + t ^ 2)))) t := by
    intro t _
    have h1 := (((hasDerivAt_const t q).fun_add ((Gp U).hasDerivAt t)).fun_mul
      (Real.hasDerivAt_exp t)).const_mul A
    have h2 := (((Real.hasDerivAt_arctan t).const_mul (4 * q)).fun_add
      ((((Mp U).hasDerivAt t).fun_add ((Sp U).hasDerivAt t)).const_mul 4)).const_mul B
    have e1 : (derivative (Mp U)).eval t = (1 + t) ^ 2 * (S1 U).eval t := by
      rw [key1]; simp
    have e2 : (Gp U).eval t + (derivative (Gp U)).eval t
        = (1 + t ^ 2) * ((1 + t) ^ 2 * (S1 U).eval t + (derivative (Sp U)).eval t) := by
      have := congrArg (Polynomial.eval t) (key2 U)
      simpa using this
    have e3 : (Pp q U).eval t = q + (Gp U).eval t + (derivative (Gp U)).eval t := by
      simp [Pp]
    have e4 : (derivative (Gp U)).eval t
        = (1 + t ^ 2) * ((1 + t) ^ 2 * (S1 U).eval t + (derivative (Sp U)).eval t) - (Gp U).eval t := by
      linarith
    refine (h1.fun_add h2).congr_deriv ?_
    rw [e3, e1, e4]
    have hne : (1 + t ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  have hcont : Continuous fun t : ℝ => (Pp q U).eval t * (A * rexp t + B * (4 / (1 + t ^ 2))) :=
    (Pp q U).continuous.mul
      ((continuous_const.mul Real.continuous_exp).add
        (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity))))
  rw [integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  simp [Gp, Sp, S1, Lp, Mp, Real.arctan_one, Real.arctan_zero]
  ring

/-- The weight `A e^t + 4B/(1+t²)` is positive on [0,1] exactly on the dual of the cone. -/
lemma weight_pos (A B : ℝ) (h1 : 0 < A + 4 * B) (h2 : 0 < A * rexp 1 + 2 * B)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < A * rexp t + B * (4 / (1 + t ^ 2)) := by
  have hpos : (0:ℝ) < 1 + t ^ 2 := by positivity
  have hE1 : 1 ≤ rexp t := Real.one_le_exp ht.1
  have hE2 : rexp t ≤ rexp 1 := Real.exp_le_exp.mpr ht.2
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  -- r = e^t (1+t²) lies in [1, 2e]
  have hr1 : 1 ≤ rexp t * (1 + t ^ 2) := by nlinarith [sq_nonneg t]
  have hr2 : rexp t * (1 + t ^ 2) ≤ 2 * rexp 1 := by
    have he : 0 < rexp 1 := Real.exp_pos 1
    nlinarith [sq_nonneg t]
  have key : 0 < A * (rexp t * (1 + t ^ 2)) + 4 * B := by
    rcases le_or_gt 0 A with hA | hA
    · nlinarith
    · nlinarith
  have : A * rexp t + B * (4 / (1 + t ^ 2)) = (A * (rexp t * (1 + t ^ 2)) + 4 * B) / (1 + t ^ 2) := by
    field_simp
  rw [this]; positivity

lemma weight_le (A B : ℝ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    A * rexp t + B * (4 / (1 + t ^ 2)) ≤ 3 * |A| + 4 * |B| := by
  have hE0 : 0 < rexp t := Real.exp_pos t
  have hE2 : rexp t ≤ 3 := le_trans (Real.exp_le_exp.mpr ht.2) (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
  have h3 : (0:ℝ) < 4 / (1 + t ^ 2) := by positivity
  have h4 : (4:ℝ) / (1 + t ^ 2) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg t]
  have a1 : A * rexp t ≤ |A| * 3 := by
    calc A * rexp t ≤ |A| * rexp t := mul_le_mul_of_nonneg_right (le_abs_self A) hE0.le
      _ ≤ |A| * 3 := mul_le_mul_of_nonneg_left hE2 (abs_nonneg A)
  have a2 : B * (4 / (1 + t ^ 2)) ≤ |B| * 4 := by
    calc B * (4 / (1 + t ^ 2)) ≤ |B| * (4 / (1 + t ^ 2)) := mul_le_mul_of_nonneg_right (le_abs_self B) h3.le
      _ ≤ |B| * 4 := mul_le_mul_of_nonneg_left h4 (abs_nonneg B)
  linarith

/-- **The free-family hypothesis proves much more than the target.**  If integer `(q, U)` with
`0 < P_{q,U} ≤ ε` on (0,1) exist for every ε, then `A·e + B·π` is irrational for every integer pair in the
open dual cone `0 < A + 4B`, `0 < A·e + 2B`. -/
theorem irrational_combo_of_free
    (h : ∀ ε : ℝ, 0 < ε → ∃ (q : ℤ) (U : ℤ[X]),
      (∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < (Pp q (U.map (Int.castRingHom ℝ))).eval t) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, (Pp q (U.map (Int.castRingHom ℝ))).eval t ≤ ε))
    (A B : ℤ) (h1 : 0 < A + 4 * B) (h2 : 0 < (A:ℝ) * rexp 1 + 2 * B) :
    Irrational ((A:ℝ) * rexp 1 + B * π) := by
  apply PosKernel.irrational_of_pos_small_forms
  intro ε hε
  have h1' : (0:ℝ) < (A:ℝ) + 4 * B := by exact_mod_cast h1
  have hC : 0 < 3 * |(A:ℝ)| + 4 * |(B:ℝ)| := by
    rcases eq_or_ne (A:ℝ) 0 with hA | hA
    · have : (0:ℝ) < B := by rw [hA] at h1'; linarith
      have := abs_pos.mpr this.ne'
      positivity
    · have := abs_pos.mpr hA
      positivity
  obtain ⟨q, U, hpos, hle⟩ := h (ε / (3 * |(A:ℝ)| + 4 * |(B:ℝ)|)) (by positivity)
  set P : ℝ[X] := Pp q (U.map (Int.castRingHom ℝ)) with hP
  have hwc : Continuous fun t : ℝ => (A:ℝ) * rexp t + B * (4 / (1 + t ^ 2)) :=
    (continuous_const.mul Real.continuous_exp).add
      (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)))
  have hfc : Continuous fun t : ℝ => P.eval t * ((A:ℝ) * rexp t + B * (4 / (1 + t ^ 2))) :=
    P.continuous.mul hwc
  have hIpos : 0 < ∫ t in (0:ℝ)..1, P.eval t * ((A:ℝ) * rexp t + B * (4 / (1 + t ^ 2))) :=
    intervalIntegral_pos_of_pos_on (hfc.intervalIntegrable _ _)
      (fun t ht => mul_pos (hpos t ht) (weight_pos A B h1' h2 t ⟨ht.1.le, ht.2.le⟩)) one_pos
  have hIle : (∫ t in (0:ℝ)..1, P.eval t * ((A:ℝ) * rexp t + B * (4 / (1 + t ^ 2)))) ≤ ε := by
    have hmono := integral_mono_on (a := (0:ℝ)) (b := 1) zero_le_one (hfc.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (fun t ht => by
        have hp := hle t ht
        have hw := weight_le A B t ht
        have hw0 := (weight_pos A B h1' h2 t ht).le
        calc P.eval t * ((A:ℝ) * rexp t + B * (4 / (1 + t ^ 2)))
            ≤ ε / (3 * |(A:ℝ)| + 4 * |(B:ℝ)|) * ((A:ℝ) * rexp t + B * (4 / (1 + t ^ 2))) :=
              mul_le_mul_of_nonneg_right hp hw0
          _ ≤ ε / (3 * |(A:ℝ)| + 4 * |(B:ℝ)|) * (3 * |(A:ℝ)| + 4 * |(B:ℝ)|) :=
              mul_le_mul_of_nonneg_left hw (by positivity)
          _ = ε := by field_simp)
    simpa using hmono
  have hval := integral_free_AB (A:ℝ) (B:ℝ) (q : ℝ) (U.map (Int.castRingHom ℝ))
  have h0 : (U.map (Int.castRingHom ℝ)).eval 0 = ((U.eval 0 : ℤ) : ℝ) := by
    simp
  have h1d : (derivative (U.map (Int.castRingHom ℝ))).eval 0 = (((derivative U).eval 0 : ℤ) : ℝ) := by
    rw [derivative_map]; simp
  refine ⟨q, -(A * (q + U.eval 0 + (derivative U).eval 0)
      + B * (8 * U.eval 0 + 4 * (derivative U).eval 0)), ?_⟩
  have hform : (q:ℝ) * ((A:ℝ) * rexp 1 + B * π)
      + ((-(A * (q + U.eval 0 + (derivative U).eval 0)
          + B * (8 * U.eval 0 + 4 * (derivative U).eval 0)) : ℤ) : ℝ)
      = ∫ t in (0:ℝ)..1, P.eval t * ((A:ℝ) * rexp t + B * (4 / (1 + t ^ 2))) := by
    rw [hP, hval, h0, h1d]; push_cast; ring
  rw [hform]
  exact ⟨hIpos, hIle⟩

/-- Sanity instances: the hypothesis would prove all of these at once. -/
theorem consequences
    (h : ∀ ε : ℝ, 0 < ε → ∃ (q : ℤ) (U : ℤ[X]),
      (∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < (Pp q (U.map (Int.castRingHom ℝ))).eval t) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, (Pp q (U.map (Int.castRingHom ℝ))).eval t ≤ ε)) :
    Irrational (rexp 1 + π) ∧ Irrational (rexp 1 + 2 * π) ∧ Irrational (3 * rexp 1 + π)
      ∧ Irrational (5 * rexp 1 - π) ∧ Irrational (-rexp 1 + 2 * π) := by
  have he : (2.7:ℝ) < rexp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he' : rexp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := irrational_combo_of_free h 1 1 (by norm_num) (by push_cast; linarith)
    simpa using this
  · have := irrational_combo_of_free h 1 2 (by norm_num) (by push_cast; linarith)
    simpa using this
  · have := irrational_combo_of_free h 3 1 (by norm_num) (by push_cast; linarith)
    simpa using this
  · have := irrational_combo_of_free h 5 (-1) (by norm_num) (by push_cast; linarith)
    simpa [sub_eq_add_neg] using this
  · have := irrational_combo_of_free h (-1) 2 (by norm_num) (by push_cast; linarith)
    simpa using this

end FreeFamily

namespace Trivial
open Polynomial

noncomputable def Tp (Q : ℝ[X]) : ℝ[X] :=
  (1 + X ^ 2) * ((X + 1) * derivative (derivative Q) + (X + 5) * derivative Q + Q)
noncomputable def Ap (Q : ℝ[X]) : ℝ[X] :=
  (X + 1) * (1 + X ^ 2) * derivative Q + (X ^ 2 - 2 * X + 3) * Q
noncomputable def Bp (Q : ℝ[X]) : ℝ[X] := (X + 1) * derivative Q + (X + 4) * Q

lemma T_eq_A (Q : ℝ[X]) : Tp Q = derivative (Ap Q) + Ap Q := by
  have h2 : (C (2:ℝ) : ℝ[X]) = 2 := map_ofNat C 2
  simp only [Tp, Ap, derivative_mul, derivative_pow, derivative_add, derivative_sub,
    derivative_one, derivative_X, Nat.cast_ofNat, h2, derivative_ofNat]
  ring

lemma T_eq_B (Q : ℝ[X]) : Tp Q = (1 + X ^ 2) * derivative (Bp Q) := by
  simp only [Tp, Bp, derivative_mul, derivative_add, derivative_one, derivative_X,
    derivative_ofNat]
  ring

theorem integral_T_exp (Q : ℝ[X]) :
    (∫ t in (0:ℝ)..1, (Tp Q).eval t * rexp t) = (Ap Q).eval 1 * rexp 1 - (Ap Q).eval 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => (Ap Q).eval t * rexp t)
      ((Tp Q).eval t * rexp t) t := by
    intro t _
    have h1 := ((Ap Q).hasDerivAt t).fun_mul (Real.hasDerivAt_exp t)
    refine h1.congr_deriv ?_
    rw [T_eq_A]; simp; ring
  have hcont : Continuous fun t : ℝ => (Tp Q).eval t * rexp t :=
    (Tp Q).continuous.mul Real.continuous_exp
  rw [integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  simp

theorem integral_T_rat (Q : ℝ[X]) :
    (∫ t in (0:ℝ)..1, (Tp Q).eval t * (4 / (1 + t ^ 2))) = 4 * ((Bp Q).eval 1 - (Bp Q).eval 0) := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => 4 * (Bp Q).eval t)
      ((Tp Q).eval t * (4 / (1 + t ^ 2))) t := by
    intro t _
    have h1 := ((Bp Q).hasDerivAt t).const_mul 4
    refine h1.congr_deriv ?_
    rw [T_eq_B]
    have hne : (1 + t ^ 2) ≠ 0 := by positivity
    simp only [eval_mul, eval_add, eval_one, eval_pow, eval_X]
    field_simp
  have hcont : Continuous fun t : ℝ => (Tp Q).eval t * (4 / (1 + t ^ 2)) :=
    (Tp Q).continuous.mul (Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity))
  rw [integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  ring

/-- ChatGPT's trivial certificates: both moments vanish when `Q`, `Q'` vanish at 0 and 1. -/
theorem trivial_moments (Q : ℝ[X]) (h0 : Q.eval 0 = 0) (h1 : Q.eval 1 = 0)
    (h0' : (derivative Q).eval 0 = 0) (h1' : (derivative Q).eval 1 = 0) :
    (∫ t in (0:ℝ)..1, (Tp Q).eval t * rexp t) = 0 ∧
    (∫ t in (0:ℝ)..1, (Tp Q).eval t * (4 / (1 + t ^ 2))) = 0 := by
  rw [integral_T_exp, integral_T_rat]
  simp [Ap, Bp, h0, h1, h0', h1']

end Trivial

namespace EndState

/-- **Where the positive-kernel programme ends.**  Every certificate of Rounds 11–13 produces a `q` with
both fractional parts small (and, by ChatGPT's Round-14 lift, conversely when their ratio is in the cone).
The polynomial layer therefore reduces to this one-line statement about simultaneous approximation. -/
theorem irrational_pi_add_e_of_fract
    (h : ∀ ε : ℝ, 0 < ε → ∃ q : ℤ,
      0 < Int.fract ((q:ℝ) * rexp 1) + Int.fract ((q:ℝ) * π) ∧
      Int.fract ((q:ℝ) * rexp 1) + Int.fract ((q:ℝ) * π) ≤ ε) :
    Irrational (π + rexp 1) := by
  apply PosKernel.irrational_of_pos_small_forms
  intro ε hε
  obtain ⟨q, hpos, hle⟩ := h ε hε
  refine ⟨q, -(⌊(q:ℝ) * rexp 1⌋ + ⌊(q:ℝ) * π⌋), ?_⟩
  have : (q:ℝ) * (π + rexp 1) + ((-(⌊(q:ℝ) * rexp 1⌋ + ⌊(q:ℝ) * π⌋) : ℤ) : ℝ)
      = Int.fract ((q:ℝ) * rexp 1) + Int.fract ((q:ℝ) * π) := by
    rw [← Int.self_sub_floor, ← Int.self_sub_floor]; push_cast; ring
  rw [this]; exact ⟨hpos, hle⟩

end EndState

#print axioms FreeFamily.integral_free_AB
#print axioms FreeFamily.irrational_combo_of_free
#print axioms FreeFamily.consequences
#print axioms Trivial.trivial_moments
#print axioms EndState.irrational_pi_add_e_of_fract
