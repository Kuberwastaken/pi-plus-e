/-
# Round 15: ChatGPT's two-kernel family, easy direction, machine-checked

For any real `q` and real polynomial `H`:
  W(t) = e^t·(q + H(t) + H'(t)) + 2q·t(1−t)²/(1+t²)   is the derivative of
  F(t) = e^t·(q + H(t)) + q·(t² − 4t + 4·arctan t),
so  ∫₀¹ W = q·(π + e − 4) + e·H(1) − H(0).
If `q ∈ ℤ`, `H ∈ ℤ[X]`, `H(1) = 0`, the integral is `q·(π+e) + integer`.  (Divisibility of `q` by 4 is not needed.)

`irrational_pi_add_e_of_two_kernel`: small positive members for every ε ⇒ π + e irrational.
The converse also holds (ChatGPT Round 15), so this hypothesis is EQUIVALENT to the target and carries no
arithmetic information: `W > 0` only certifies the numerical inequality `q(π+e−4) > H(0)`.

No `sorry`, no `native_decide`.  This does NOT prove π + e irrational.
-/
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

open Real intervalIntegral Polynomial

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

namespace TwoKernel

/-- The two-kernel integrand. -/
noncomputable def W (q : ℝ) (H : ℝ[X]) (t : ℝ) : ℝ :=
  rexp t * (q + H.eval t + (derivative H).eval t) + 2 * q * t * (1 - t) ^ 2 / (1 + t ^ 2)

theorem continuous_W (q : ℝ) (H : ℝ[X]) : Continuous (W q H) := by
  unfold W
  refine (Real.continuous_exp.mul ((continuous_const.add H.continuous).add
    (derivative H).continuous)).add ?_
  exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)

/-- Universal identity: no condition on `q`, `H`. -/
theorem integral_W (q : ℝ) (H : ℝ[X]) :
    (∫ t in (0:ℝ)..1, W q H t) = q * (π + rexp 1 - 4) + rexp 1 * H.eval 1 - H.eval 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun t : ℝ => rexp t * (q + H.eval t) + q * (t ^ 2 - 4 * t + 4 * Real.arctan t))
      (W q H t) t := by
    intro t _
    have h1 := (Real.hasDerivAt_exp t).fun_mul ((hasDerivAt_const t q).fun_add (H.hasDerivAt t))
    have h2 := ((((hasDerivAt_id t).fun_pow 2).fun_sub ((hasDerivAt_id t).const_mul 4)).fun_add
      ((Real.hasDerivAt_arctan t).const_mul 4)).const_mul q
    refine (h1.fun_add h2).congr_deriv ?_
    have hne : (1 + t ^ 2) ≠ 0 := by positivity
    simp only [W, id]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hd ((continuous_W q H).intervalIntegrable _ _)]
  simp [Real.arctan_one, Real.arctan_zero]
  ring

/-- **Two-kernel criterion** (the easy direction of ChatGPT's Round-15 equivalence). -/
theorem irrational_pi_add_e_of_two_kernel
    (h : ∀ ε : ℝ, 0 < ε → ∃ (q : ℤ) (H : ℤ[X]), H.eval 1 = 0 ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < W q (H.map (Int.castRingHom ℝ)) t) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, W q (H.map (Int.castRingHom ℝ)) t ≤ ε)) :
    Irrational (π + rexp 1) := by
  apply PosKernel.irrational_of_pos_small_forms
  intro ε hε
  obtain ⟨q, H, hH1, hpos, hle⟩ := h ε hε
  set Hr : ℝ[X] := H.map (Int.castRingHom ℝ) with hHr
  have hc := continuous_W (q:ℝ) Hr
  have hIpos : 0 < ∫ t in (0:ℝ)..1, W q Hr t :=
    intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _) hpos one_pos
  have hIle : (∫ t in (0:ℝ)..1, W q Hr t) ≤ ε := by
    have hmono := integral_mono_on (a := (0:ℝ)) (b := 1) zero_le_one (hc.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := MeasureTheory.volume)) (fun t ht => hle t ht)
    simpa using hmono
  have e1 : Hr.eval 1 = 0 := by
    have := Polynomial.eval_one_map (Int.castRingHom ℝ) H
    rw [hHr, this, hH1]; simp
  have e0 : Hr.eval 0 = ((H.eval 0 : ℤ) : ℝ) := by
    rw [hHr, Polynomial.eval_zero_map]; simp
  refine ⟨q, -(4 * q + H.eval 0), ?_⟩
  have hform : (q:ℝ) * (π + rexp 1) + ((-(4 * q + H.eval 0) : ℤ) : ℝ)
      = ∫ t in (0:ℝ)..1, W q Hr t := by
    rw [integral_W, e1, e0]; push_cast; ring
  rw [hform]
  exact ⟨hIpos, hIle⟩

end TwoKernel

#print axioms TwoKernel.integral_W
#print axioms TwoKernel.irrational_pi_add_e_of_two_kernel
