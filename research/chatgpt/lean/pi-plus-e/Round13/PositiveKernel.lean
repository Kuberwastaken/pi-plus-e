/-
# Positive-kernel criterion for the irrationality of π + e   (Round 12)

All analysis is discharged here.  What remains of the problem is an arithmetic statement about integer
coefficient vectors together with a sign/size condition on one real polynomial on [0,1].

Weight on [0,1]:  w(t) = e^t + 4/(1+t²).   For an integer polynomial P(t) = Σ_k p_k t^k:
  ∫₀¹ t^k e^t dt       = α_k · e + β_k                      (α, β integer sequences; α_k = (-1)^k · k-th derangement number)
  ∫₀¹ 4 t^k/(1+t²) dt  = σ_k · π + τ_k · 2 ln 2 + ρ_k       (σ, τ ∈ {0, ±1}; ρ_k rational, Leibniz / harmonic-type sums)
If  Σ p_k τ_k = 0,  Σ p_k α_k = Σ p_k σ_k (=: q)  and  Σ p_k ρ_k ∈ ℤ,  then  ∫₀¹ P·w = q·(π+e) + integer,
and  P > 0 on (0,1),  P ≤ ε/7 on [0,1]  give  0 < q·(π+e) + integer ≤ ε.

`irrational_pi_add_e_of_bernstein` replaces the two real-variable conditions by an arithmetic one:
P = Σ_j λ_j t^j (1-t)^(N-j) with natural numbers λ_j, not all zero, and Σ λ_j / 4^min(j, N-j) ≤ ε/7.

No `sorry`, no `native_decide`.  This does NOT prove π + e irrational: the family of polynomials is missing.
-/
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

open Real intervalIntegral Finset

namespace PosKernel

/-- e-coefficient of ∫₀¹ t^k e^t dt. -/
def α : ℕ → ℤ
  | 0 => 1
  | k + 1 => 1 - (k + 1) * α k

/-- constant term of ∫₀¹ t^k e^t dt. -/
def β : ℕ → ℤ
  | 0 => -1
  | k + 1 => -((k + 1) * β k)

/-- π-coefficient of ∫₀¹ 4 t^k/(1+t²) dt. -/
def σ : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | k + 2 => -σ k

/-- (2 ln 2)-coefficient of ∫₀¹ 4 t^k/(1+t²) dt. -/
def τ : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => -τ k

/-- rational part of ∫₀¹ 4 t^k/(1+t²) dt. -/
def ρ : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | k + 2 => 4 / (k + 1) - ρ k

noncomputable def E (k : ℕ) : ℝ := ∫ t in (0:ℝ)..1, t ^ k * rexp t
noncomputable def G (k : ℕ) : ℝ := ∫ t in (0:ℝ)..1, 4 * t ^ k / (1 + t ^ 2)

lemma cont_E (k : ℕ) : Continuous fun t : ℝ => t ^ k * rexp t := by fun_prop
lemma cont_G (k : ℕ) : Continuous fun t : ℝ => 4 * t ^ k / (1 + t ^ 2) :=
  Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)

lemma E_zero : E 0 = rexp 1 - 1 := by
  simp [E, integral_exp]

lemma E_succ (k : ℕ) : E (k + 1) = rexp 1 - (k + 1) * E k := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => t ^ (k + 1) * rexp t)
      (((k + 1 : ℕ) : ℝ) * x ^ k * rexp x + x ^ (k + 1) * rexp x) x := by
    intro x _
    have := (hasDerivAt_pow (k + 1) x).fun_mul (Real.hasDerivAt_exp x)
    simpa using this
  have hint : IntervalIntegrable
      (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x ^ k * rexp x + x ^ (k + 1) * rexp x) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x ^ k * rexp x + x ^ (k + 1) * rexp x).intervalIntegrable _ _
  have hFTC := integral_eq_sub_of_hasDerivAt hd hint
  have i1 : IntervalIntegrable (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x ^ k * rexp x) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x ^ k * rexp x).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x : ℝ => x ^ (k + 1) * rexp x) MeasureTheory.volume 0 1 :=
    (cont_E (k + 1)).intervalIntegrable _ _
  rw [integral_add i1 i2] at hFTC
  have h3 : (∫ x in (0:ℝ)..1, ((k + 1 : ℕ) : ℝ) * x ^ k * rexp x) = ((k:ℝ) + 1) * E k := by
    have : (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x ^ k * rexp x) = fun x => ((k:ℝ) + 1) * (x ^ k * rexp x) := by
      funext x; push_cast; ring
    rw [this, integral_const_mul]; rfl
  rw [h3] at hFTC
  have h4 : (∫ x in (0:ℝ)..1, x ^ (k + 1) * rexp x) = E (k + 1) := rfl
  rw [h4] at hFTC
  simp at hFTC
  linarith

lemma E_closed (k : ℕ) : E k = (α k : ℝ) * rexp 1 + β k := by
  induction k with
  | zero => simp [E_zero, α, β]; ring
  | succ k ih =>
    rw [E_succ, ih]; simp only [α, β]; push_cast; ring

lemma G_zero : G 0 = π := by
  have : (fun t : ℝ => 4 * t ^ 0 / (1 + t ^ 2)) = fun t => 4 * (1 + t ^ 2)⁻¹ := by
    funext t; simp [div_eq_mul_inv]
  rw [G, this, integral_const_mul, integral_inv_one_add_sq, Real.arctan_one, Real.arctan_zero]
  ring

lemma G_one : G 1 = 2 * Real.log 2 := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => 2 * Real.log (1 + t ^ 2))
      (4 * x ^ 1 / (1 + x ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
      have := (hasDerivAt_pow 2 x).const_add (1:ℝ)
      simpa using this
    have h2 := (h1.log (by positivity : (1 + x ^ 2) ≠ 0)).const_mul (2:ℝ)
    refine h2.congr_deriv ?_
    field_simp
    ring
  have := integral_eq_sub_of_hasDerivAt hd ((cont_G 1).intervalIntegrable _ _)
  rw [G, this]; norm_num

lemma G_succ (k : ℕ) : G (k + 2) = 4 / (k + 1) - G k := by
  have hsum : G (k + 2) + G k = ∫ t in (0:ℝ)..1, 4 * t ^ k := by
    rw [G, G, ← integral_add ((cont_G (k + 2)).intervalIntegrable _ _) ((cont_G k).intervalIntegrable _ _)]
    congr 1
    funext t
    have h : (1 + t ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  have hpow : (∫ t in (0:ℝ)..1, 4 * t ^ k) = 4 / (k + 1) := by
    rw [integral_const_mul, integral_pow]; simp; ring
  linarith

lemma G_closed : ∀ k : ℕ, G k = (σ k : ℝ) * π + (τ k : ℝ) * (2 * Real.log 2) + (ρ k : ℝ)
  | 0 => by simp [G_zero, σ, τ, ρ]
  | 1 => by simp [G_one, σ, τ, ρ]
  | k + 2 => by
    rw [G_succ, G_closed k]; simp only [σ, τ, ρ]; push_cast; ring

/-- A positive real that is an integer combination `q·θ + n` and can be made arbitrarily small forces
irrationality of θ. -/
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

/-- The integral of an integer polynomial against the weight, in closed form. -/
theorem integral_eq (N : ℕ) (p : ℕ → ℤ) :
    (∫ t in (0:ℝ)..1, (∑ k ∈ range (N + 1), (p k : ℝ) * t ^ k) * (rexp t + 4 / (1 + t ^ 2)))
      = ((∑ k ∈ range (N + 1), p k * α k : ℤ) : ℝ) * rexp 1
        + ((∑ k ∈ range (N + 1), p k * σ k : ℤ) : ℝ) * π
        + ((∑ k ∈ range (N + 1), p k * τ k : ℤ) : ℝ) * (2 * Real.log 2)
        + ((∑ k ∈ range (N + 1), p k * β k : ℤ) : ℝ)
        + ((∑ k ∈ range (N + 1), (p k : ℚ) * ρ k : ℚ) : ℝ) := by
  have hfun : (fun t : ℝ => (∑ k ∈ range (N + 1), (p k : ℝ) * t ^ k) * (rexp t + 4 / (1 + t ^ 2)))
      = fun t => ∑ k ∈ range (N + 1), ((p k : ℝ) * (t ^ k * rexp t) + (p k : ℝ) * (4 * t ^ k / (1 + t ^ 2))) := by
    funext t
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hfun, integral_finsetSum]
  · have hterm : ∀ k ∈ range (N + 1),
        (∫ t in (0:ℝ)..1, ((p k : ℝ) * (t ^ k * rexp t) + (p k : ℝ) * (4 * t ^ k / (1 + t ^ 2))))
          = (p k : ℝ) * ((α k : ℝ) * rexp 1 + β k)
            + (p k : ℝ) * ((σ k : ℝ) * π + (τ k : ℝ) * (2 * Real.log 2) + (ρ k : ℝ)) := by
      intro k _
      rw [integral_add (((cont_E k).const_mul _).intervalIntegrable _ _)
        (((cont_G k).const_mul _).intervalIntegrable _ _), integral_const_mul, integral_const_mul]
      have e1 : (∫ t in (0:ℝ)..1, t ^ k * rexp t) = E k := rfl
      have e2 : (∫ t in (0:ℝ)..1, 4 * t ^ k / (1 + t ^ 2)) = G k := rfl
      rw [e1, e2, E_closed, G_closed]
    rw [Finset.sum_congr rfl hterm]
    push_cast
    simp only [Finset.sum_add_distrib, Finset.sum_mul, mul_add]
    have s1 : ∀ k, (p k : ℝ) * ((α k : ℝ) * rexp 1) = (p k : ℝ) * (α k : ℝ) * rexp 1 := fun k => by ring
    have s2 : ∀ k, (p k : ℝ) * ((σ k : ℝ) * π) = (p k : ℝ) * (σ k : ℝ) * π := fun k => by ring
    have s3 : ∀ k, (p k : ℝ) * ((τ k : ℝ) * (2 * Real.log 2)) = (p k : ℝ) * (τ k : ℝ) * (2 * Real.log 2) := fun k => by ring
    simp only [s1, s2, s3]
    ring
  · intro k _
    exact (((cont_E k).const_mul _).add ((cont_G k).const_mul _)).intervalIntegrable _ _

/-- **Positive-kernel criterion.**  If for every ε > 0 there is an integer polynomial
`P(t) = Σ_{k ≤ N} p_k t^k` with `P > 0` on (0,1), `P ≤ ε` on [0,1], with no `ln 2` term (`Σ p_k τ_k = 0`),
whose e-coefficient equals its π-coefficient (`Σ p_k α_k = Σ p_k σ_k`) and whose rational part
`Σ p_k ρ_k` is an integer, then π + e is irrational. -/
theorem irrational_pi_add_e_of_kernels
    (h : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (p : ℕ → ℤ) (m : ℤ),
      (∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < ∑ k ∈ range (N + 1), (p k : ℝ) * t ^ k) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, ∑ k ∈ range (N + 1), (p k : ℝ) * t ^ k ≤ ε) ∧
      (∑ k ∈ range (N + 1), p k * τ k = 0) ∧
      (∑ k ∈ range (N + 1), p k * α k = ∑ k ∈ range (N + 1), p k * σ k) ∧
      (∑ k ∈ range (N + 1), (p k : ℚ) * ρ k = m)) :
    Irrational (π + rexp 1) := by
  apply irrational_of_pos_small_forms
  intro ε hε
  obtain ⟨N, p, m, hpos, hle, hlog, hmatch, hint⟩ := h (ε / 7) (by positivity)
  set P : ℝ → ℝ := fun t => ∑ k ∈ range (N + 1), (p k : ℝ) * t ^ k with hP
  have hPc : Continuous P := by
    rw [hP]; exact continuous_finsetSum _ fun k _ => by fun_prop
  have hwc : Continuous fun t : ℝ => rexp t + 4 / (1 + t ^ 2) :=
    Real.continuous_exp.add (Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity))
  have hfc : Continuous fun t : ℝ => P t * (rexp t + 4 / (1 + t ^ 2)) := hPc.mul hwc
  have hwpos : ∀ t : ℝ, 0 < rexp t + 4 / (1 + t ^ 2) := fun t => by positivity
  have hw7 : ∀ t ∈ Set.Icc (0:ℝ) 1, rexp t + 4 / (1 + t ^ 2) ≤ 7 := by
    intro t ht
    have h1 : rexp t ≤ rexp 1 := Real.exp_le_exp.mpr ht.2
    have h2 : rexp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : (4:ℝ) / (1 + t ^ 2) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg t]
    linarith
  have hIpos : 0 < ∫ t in (0:ℝ)..1, P t * (rexp t + 4 / (1 + t ^ 2)) :=
    intervalIntegral_pos_of_pos_on (hfc.intervalIntegrable _ _)
      (fun t ht => mul_pos (hpos t ht) (hwpos t)) one_pos
  have hIle : (∫ t in (0:ℝ)..1, P t * (rexp t + 4 / (1 + t ^ 2))) ≤ ε := by
    have hmono := integral_mono_on (a := (0:ℝ)) (b := 1) zero_le_one (hfc.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (fun t ht => by
        have hp := hle t ht
        have hw := hw7 t ht
        have hw0 := (hwpos t).le
        calc P t * (rexp t + 4 / (1 + t ^ 2)) ≤ ε / 7 * (rexp t + 4 / (1 + t ^ 2)) :=
              mul_le_mul_of_nonneg_right hp hw0
          _ ≤ ε / 7 * 7 := mul_le_mul_of_nonneg_left hw (by positivity)
          _ = ε := by ring)
    simpa using hmono
  have hEq := integral_eq N p
  refine ⟨∑ k ∈ range (N + 1), p k * σ k, (∑ k ∈ range (N + 1), p k * β k) + m, ?_⟩
  have hval : ((∑ k ∈ range (N + 1), p k * σ k : ℤ) : ℝ) * (π + rexp 1)
      + (((∑ k ∈ range (N + 1), p k * β k) + m : ℤ) : ℝ)
      = ∫ t in (0:ℝ)..1, P t * (rexp t + 4 / (1 + t ^ 2)) := by
    rw [hEq, hmatch, hlog, hint]; push_cast; ring
  rw [hval]
  exact ⟨hIpos, hIle⟩

lemma bern_le (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) (j k : ℕ) :
    u ^ j * (1 - u) ^ k ≤ (1 / 4 : ℝ) ^ (min j k) := by
  have hq : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hq0 : 0 ≤ u * (1 - u) := mul_nonneg h0 (by linarith)
  have h1u0 : 0 ≤ 1 - u := by linarith
  have h1u1 : 1 - u ≤ 1 := by linarith
  rcases le_total j k with hjk | hkj
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    rw [min_eq_left hjk]
    calc u ^ j * (1 - u) ^ (j + d) = (u * (1 - u)) ^ j * (1 - u) ^ d := by rw [pow_add, mul_pow]; ring
      _ ≤ (1 / 4) ^ j * 1 :=
          mul_le_mul (pow_le_pow_left₀ hq0 hq j) (pow_le_one₀ h1u0 h1u1) (pow_nonneg h1u0 d) (by positivity)
      _ = (1 / 4) ^ j := by ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    rw [min_eq_right hkj]
    calc u ^ (k + d) * (1 - u) ^ k = (u * (1 - u)) ^ k * u ^ d := by rw [pow_add, mul_pow]; ring
      _ ≤ (1 / 4) ^ k * 1 :=
          mul_le_mul (pow_le_pow_left₀ hq0 hq k) (pow_le_one₀ h0 h1) (pow_nonneg h0 d) (by positivity)
      _ = (1 / 4) ^ k := by ring

/-- **Arithmetic form.**  The real-variable conditions are replaced by a Bernstein-type certificate:
`P(t) = Σ_j λ_j t^j (1-t)^(N-j)` with natural numbers `λ_j`, not all zero, and `Σ λ_j / 4^min(j,N-j) ≤ ε`.
What remains is a statement about integer vectors only. -/
theorem irrational_pi_add_e_of_bernstein
    (h : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (lam : ℕ → ℕ) (p : ℕ → ℤ) (m : ℤ),
      (∃ j ∈ range (N + 1), 0 < lam j) ∧
      (∀ t : ℝ, ∑ k ∈ range (N + 1), (p k : ℝ) * t ^ k
          = ∑ j ∈ range (N + 1), (lam j : ℝ) * (t ^ j * (1 - t) ^ (N - j))) ∧
      (∑ j ∈ range (N + 1), (lam j : ℝ) * (1 / 4 : ℝ) ^ (min j (N - j)) ≤ ε) ∧
      (∑ k ∈ range (N + 1), p k * τ k = 0) ∧
      (∑ k ∈ range (N + 1), p k * α k = ∑ k ∈ range (N + 1), p k * σ k) ∧
      (∑ k ∈ range (N + 1), (p k : ℚ) * ρ k = m)) :
    Irrational (π + rexp 1) := by
  apply irrational_pi_add_e_of_kernels
  intro ε hε
  obtain ⟨N, lam, p, m, ⟨j0, hj0, hlam0⟩, hid, hsmall, hlog, hmatch, hint⟩ := h ε hε
  refine ⟨N, p, m, ?_, ?_, hlog, hmatch, hint⟩
  · intro t ht
    rw [hid t]
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    refine Finset.sum_pos' (fun j _ => by positivity) ⟨j0, hj0, ?_⟩
    have : (0:ℝ) < lam j0 := by exact_mod_cast hlam0
    positivity
  · intro t ht
    rw [hid t]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hsmall
    exact mul_le_mul_of_nonneg_left (bern_le t ht.1 ht.2 j (N - j)) (by positivity)


/-- ∫₀¹ of an integer polynomial, from its coefficients. -/
lemma integral_poly (N : ℕ) (p : ℕ → ℤ) :
    (∫ t in (0:ℝ)..1, ∑ k ∈ range (N + 1), (p k : ℝ) * t ^ k) = ∑ k ∈ range (N + 1), (p k : ℝ) / (k + 1) := by
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_pow]; simp; ring
  · intro k _
    exact (by fun_prop : Continuous fun t : ℝ => (p k : ℝ) * t ^ k).intervalIntegrable _ _

/-- **Certificate ⇒ certified positive integer form.**  From natural numbers `λ_j` (not all zero) with
`P = Σ λ_j t^j(1-t)^(N-j) = Σ p_k t^k` and the three arithmetic conditions, the integers
`q = Σ p_k σ_k`, `n = Σ p_k β_k + m` satisfy `0 < q(π+e) + n ≤ 7·Σ p_k/(k+1)`. -/
theorem form_of_certificate (N : ℕ) (lam : ℕ → ℕ) (p : ℕ → ℤ) (m : ℤ)
    (hlam : ∃ j ∈ range (N + 1), 0 < lam j)
    (hid : ∀ t : ℝ, ∑ k ∈ range (N + 1), (p k : ℝ) * t ^ k
        = ∑ j ∈ range (N + 1), (lam j : ℝ) * (t ^ j * (1 - t) ^ (N - j)))
    (hlog : ∑ k ∈ range (N + 1), p k * τ k = 0)
    (hmatch : ∑ k ∈ range (N + 1), p k * α k = ∑ k ∈ range (N + 1), p k * σ k)
    (hint : ∑ k ∈ range (N + 1), (p k : ℚ) * ρ k = m) :
    0 < ((∑ k ∈ range (N + 1), p k * σ k : ℤ) : ℝ) * (π + rexp 1)
          + (((∑ k ∈ range (N + 1), p k * β k) + m : ℤ) : ℝ) ∧
    ((∑ k ∈ range (N + 1), p k * σ k : ℤ) : ℝ) * (π + rexp 1)
          + (((∑ k ∈ range (N + 1), p k * β k) + m : ℤ) : ℝ)
      ≤ 7 * ∑ k ∈ range (N + 1), (p k : ℝ) / (k + 1) := by
  obtain ⟨j0, hj0, hlam0⟩ := hlam
  set P : ℝ → ℝ := fun t => ∑ k ∈ range (N + 1), (p k : ℝ) * t ^ k with hP
  have hPc : Continuous P := by
    rw [hP]; exact continuous_finsetSum _ fun k _ => by fun_prop
  have hwc : Continuous fun t : ℝ => rexp t + 4 / (1 + t ^ 2) :=
    Real.continuous_exp.add (Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity))
  have hfc : Continuous fun t : ℝ => P t * (rexp t + 4 / (1 + t ^ 2)) := hPc.mul hwc
  have hwpos : ∀ t : ℝ, 0 < rexp t + 4 / (1 + t ^ 2) := fun t => by positivity
  have hw7 : ∀ t ∈ Set.Icc (0:ℝ) 1, rexp t + 4 / (1 + t ^ 2) ≤ 7 := by
    intro t ht
    have h1 : rexp t ≤ rexp 1 := Real.exp_le_exp.mpr ht.2
    have h2 : rexp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : (4:ℝ) / (1 + t ^ 2) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg t]
    linarith
  have hPpos : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P t := by
    intro t ht
    show 0 < ∑ k ∈ range (N + 1), (p k : ℝ) * t ^ k
    rw [hid t]
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    refine Finset.sum_pos' (fun j _ => by positivity) ⟨j0, hj0, ?_⟩
    have : (0:ℝ) < lam j0 := by exact_mod_cast hlam0
    positivity
  have hPnn : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ P t := by
    intro t ht
    show 0 ≤ ∑ k ∈ range (N + 1), (p k : ℝ) * t ^ k
    rw [hid t]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    exact Finset.sum_nonneg fun j _ => by positivity
  have hIpos : 0 < ∫ t in (0:ℝ)..1, P t * (rexp t + 4 / (1 + t ^ 2)) :=
    intervalIntegral_pos_of_pos_on (hfc.intervalIntegrable _ _)
      (fun t ht => mul_pos (hPpos t ht) (hwpos t)) one_pos
  have hIle : (∫ t in (0:ℝ)..1, P t * (rexp t + 4 / (1 + t ^ 2)))
      ≤ 7 * ∑ k ∈ range (N + 1), (p k : ℝ) / (k + 1) := by
    have hmono := integral_mono_on (a := (0:ℝ)) (b := 1) zero_le_one (hfc.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (hPc.const_mul 7) _ _)
      (fun t ht => by
        have := mul_le_mul_of_nonneg_left (hw7 t ht) (hPnn t ht)
        linarith)
    rw [integral_const_mul] at hmono
    have := integral_poly N p
    rw [← this]
    exact hmono
  have hval : ((∑ k ∈ range (N + 1), p k * σ k : ℤ) : ℝ) * (π + rexp 1)
      + (((∑ k ∈ range (N + 1), p k * β k) + m : ℤ) : ℝ)
      = ∫ t in (0:ℝ)..1, P t * (rexp t + 4 / (1 + t ^ 2)) := by
    rw [integral_eq N p, hmatch, hlog, hint]; push_cast; ring
  rw [hval]
  exact ⟨hIpos, hIle⟩

/-- **Certificate criterion (sharpest form).**  π + e is irrational as soon as certificates exist with
`7·Σ p_k/(k+1)` arbitrarily small.  The hypothesis involves integers and one polynomial identity only. -/
theorem irrational_pi_add_e_of_certificates
    (h : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (lam : ℕ → ℕ) (p : ℕ → ℤ) (m : ℤ),
      (∃ j ∈ range (N + 1), 0 < lam j) ∧
      (∀ t : ℝ, ∑ k ∈ range (N + 1), (p k : ℝ) * t ^ k
          = ∑ j ∈ range (N + 1), (lam j : ℝ) * (t ^ j * (1 - t) ^ (N - j))) ∧
      (∑ k ∈ range (N + 1), p k * τ k = 0) ∧
      (∑ k ∈ range (N + 1), p k * α k = ∑ k ∈ range (N + 1), p k * σ k) ∧
      (∑ k ∈ range (N + 1), (p k : ℚ) * ρ k = m) ∧
      (7 * ∑ k ∈ range (N + 1), (p k : ℝ) / (k + 1) ≤ ε)) :
    Irrational (π + rexp 1) := by
  apply irrational_of_pos_small_forms
  intro ε hε
  obtain ⟨N, lam, p, m, hlam, hid, hlog, hmatch, hint, hsmall⟩ := h ε hε
  obtain ⟨h1, h2⟩ := form_of_certificate N lam p m hlam hid hlog hmatch hint
  exact ⟨_, _, h1, h2.trans hsmall⟩

/-! ### A machine-checked instance (degree 14) -/

def lam14 : ℕ → ℕ
  | 3 => 23 | 4 => 95 | 5 => 140 | 6 => 55 | 7 => 102 | 8 => 116 | 9 => 18 | 10 => 42 | 11 => 12
  | _ => 0

def p14 : ℕ → ℤ
  | 3 => 23 | 4 => -158 | 5 => 455 | 6 => -725 | 7 => 892 | 8 => -1494 | 9 => 2710 | 10 => -3308
  | 11 => 2349 | 12 => -856 | 13 => 99 | 14 => 13
  | _ => 0

/-- The degree-14 certificate found by lattice search, checked by the kernel:
`0 < 1512·(π + e) − 8860 ≤ 133/715`. -/
theorem certified_form_14 :
    0 < (1512:ℝ) * (π + rexp 1) - 8860 ∧ (1512:ℝ) * (π + rexp 1) - 8860 ≤ 133 / 715 := by
  have hlam : ∃ j ∈ range (14 + 1), 0 < lam14 j := ⟨5, by simp, by decide⟩
  have hid : ∀ t : ℝ, ∑ k ∈ range (14 + 1), (p14 k : ℝ) * t ^ k
      = ∑ j ∈ range (14 + 1), (lam14 j : ℝ) * (t ^ j * (1 - t) ^ (14 - j)) := by
    intro t
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, p14, lam14]
    norm_num
    ring
  have hlog : ∑ k ∈ range (14 + 1), p14 k * τ k = 0 := by decide
  have hmatch : ∑ k ∈ range (14 + 1), p14 k * α k = ∑ k ∈ range (14 + 1), p14 k * σ k := by decide
  have hint : ∑ k ∈ range (14 + 1), (p14 k : ℚ) * ρ k = ((-4750 : ℤ) : ℚ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, p14, ρ]
    norm_num
  have hq : ∑ k ∈ range (14 + 1), p14 k * σ k = 1512 := by decide
  have hn : (∑ k ∈ range (14 + 1), p14 k * β k) + (-4750) = -8860 := by decide
  have hb : (7:ℝ) * ∑ k ∈ range (14 + 1), (p14 k : ℝ) / (k + 1) = 133 / 715 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, p14]
    norm_num
  have := form_of_certificate 14 lam14 p14 (-4750) hlam hid hlog hmatch hint
  rw [hq, hn, hb] at this
  have e1 : ((1512 : ℤ) : ℝ) * (π + rexp 1) + ((-8860 : ℤ) : ℝ) = (1512:ℝ) * (π + rexp 1) - 8860 := by
    push_cast; ring
  rw [e1] at this
  exact this

end PosKernel


/-! ## Round 13: a free family — the three arithmetic conditions solved in closed form

For EVERY real `q` and EVERY real polynomial `U` put
  `L = (5X-1)U + (X²-1)U'`,  `S₁ = (X-1)L`,  `S = (1+X²)S₁`,  `G = (1+X²)S`,  `P = q + G + G'`.
Then  `∫₀¹ P(t)(e^t + 4/(1+t²)) dt = q(π+e) − (q + 9U(0) + 5U'(0))`  (`integral_free`).
With integer `q`, `U` the right-hand side is an integer form in π+e, so no arithmetic side condition is left:
π + e is irrational as soon as integer `(q, U)` exist with `0 < P ≤ ε` on (0,1) for every ε
(`irrational_pi_add_e_of_free`). -/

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

/-- The universal identity: no condition on `q`, `U`. -/
theorem integral_free (q : ℝ) (U : ℝ[X]) :
    (∫ t in (0:ℝ)..1, (Pp q U).eval t * (rexp t + 4 / (1 + t ^ 2)))
      = q * (π + rexp 1) - (q + 9 * U.eval 0 + 5 * (derivative U).eval 0) := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun t : ℝ => (q + (Gp U).eval t) * rexp t + 4 * q * Real.arctan t
        + 4 * ((Mp U).eval t + (Sp U).eval t))
      ((Pp q U).eval t * (rexp t + 4 / (1 + t ^ 2))) t := by
    intro t _
    have h1 := ((hasDerivAt_const t q).fun_add ((Gp U).hasDerivAt t)).fun_mul (Real.hasDerivAt_exp t)
    have h2 := (Real.hasDerivAt_arctan t).const_mul (4 * q)
    have h3 := (((Mp U).hasDerivAt t).fun_add ((Sp U).hasDerivAt t)).const_mul 4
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
    refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
    rw [e3, e1, e4]
    have hne : (1 + t ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  have hcont : Continuous fun t : ℝ => (Pp q U).eval t * (rexp t + 4 / (1 + t ^ 2)) :=
    (Pp q U).continuous.mul
      (Real.continuous_exp.add (Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)))
  rw [integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  simp [Gp, Sp, S1, Lp, Mp, Real.arctan_one, Real.arctan_zero]
  ring

/-- **Free-family criterion.**  No arithmetic hypothesis: integer `q`, integer polynomial `U`,
and `0 < P_{q,U} ≤ ε` on (0,1) for every ε. -/
theorem irrational_pi_add_e_of_free
    (h : ∀ ε : ℝ, 0 < ε → ∃ (q : ℤ) (U : ℤ[X]),
      (∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < (Pp q (U.map (Int.castRingHom ℝ))).eval t) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, (Pp q (U.map (Int.castRingHom ℝ))).eval t ≤ ε)) :
    Irrational (π + rexp 1) := by
  apply PosKernel.irrational_of_pos_small_forms
  intro ε hε
  obtain ⟨q, U, hpos, hle⟩ := h (ε / 7) (by positivity)
  set P : ℝ[X] := Pp q (U.map (Int.castRingHom ℝ)) with hP
  have hwc : Continuous fun t : ℝ => rexp t + 4 / (1 + t ^ 2) :=
    Real.continuous_exp.add (Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity))
  have hfc : Continuous fun t : ℝ => P.eval t * (rexp t + 4 / (1 + t ^ 2)) := P.continuous.mul hwc
  have hwpos : ∀ t : ℝ, 0 < rexp t + 4 / (1 + t ^ 2) := fun t => by positivity
  have hw7 : ∀ t ∈ Set.Icc (0:ℝ) 1, rexp t + 4 / (1 + t ^ 2) ≤ 7 := by
    intro t ht
    have h1 : rexp t ≤ rexp 1 := Real.exp_le_exp.mpr ht.2
    have h2 : rexp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : (4:ℝ) / (1 + t ^ 2) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg t]
    linarith
  have hIpos : 0 < ∫ t in (0:ℝ)..1, P.eval t * (rexp t + 4 / (1 + t ^ 2)) :=
    intervalIntegral_pos_of_pos_on (hfc.intervalIntegrable _ _)
      (fun t ht => mul_pos (hpos t ht) (hwpos t)) one_pos
  have hIle : (∫ t in (0:ℝ)..1, P.eval t * (rexp t + 4 / (1 + t ^ 2))) ≤ ε := by
    have hmono := integral_mono_on (a := (0:ℝ)) (b := 1) zero_le_one (hfc.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (fun t ht => by
        have hp := hle t ht
        have hw := hw7 t ht
        have hw0 := (hwpos t).le
        calc P.eval t * (rexp t + 4 / (1 + t ^ 2)) ≤ ε / 7 * (rexp t + 4 / (1 + t ^ 2)) :=
              mul_le_mul_of_nonneg_right hp hw0
          _ ≤ ε / 7 * 7 := mul_le_mul_of_nonneg_left hw (by positivity)
          _ = ε := by ring)
    simpa using hmono
  have hval := integral_free (q : ℝ) (U.map (Int.castRingHom ℝ))
  have h0 : (U.map (Int.castRingHom ℝ)).eval 0 = ((U.eval 0 : ℤ) : ℝ) := by
    simpa using Polynomial.eval_zero_map (Int.castRingHom ℝ) U
  have h1 : (derivative (U.map (Int.castRingHom ℝ))).eval 0 = (((derivative U).eval 0 : ℤ) : ℝ) := by
    rw [derivative_map]; simpa using Polynomial.eval_zero_map (Int.castRingHom ℝ) (derivative U)
  refine ⟨q, -(q + 9 * U.eval 0 + 5 * (derivative U).eval 0), ?_⟩
  have hform : (q:ℝ) * (π + rexp 1) + ((-(q + 9 * U.eval 0 + 5 * (derivative U).eval 0) : ℤ) : ℝ)
      = ∫ t in (0:ℝ)..1, P.eval t * (rexp t + 4 / (1 + t ^ 2)) := by
    rw [hP, hval, h0, h1]; push_cast; ring
  rw [hform]
  exact ⟨hIpos, hIle⟩

end FreeFamily

#print axioms PosKernel.irrational_of_pos_small_forms
#print axioms PosKernel.integral_eq
#print axioms PosKernel.irrational_pi_add_e_of_kernels
#print axioms PosKernel.irrational_pi_add_e_of_bernstein
#print axioms PosKernel.form_of_certificate
#print axioms PosKernel.irrational_pi_add_e_of_certificates
#print axioms PosKernel.certified_form_14
#print axioms FreeFamily.integral_free
#print axioms FreeFamily.irrational_pi_add_e_of_free
