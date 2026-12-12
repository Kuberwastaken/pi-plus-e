/-
# Round 22: a zero–one law for the Padé denominators of e

`Q n`, `P n` : Padé (Hermite) denominators and numerators of e (as in Round 21).

* `Pade.rec_Q`, `Pade.rec_P` : Q_{m+2} = (4m+6)·Q_{m+1} + Q_m, and the same for P.
* `Pade.irrational_exp_one` : e is irrational (from the Padé forms; not in Mathlib at this revision).
* `Pade.rigidity` : **zero–one law.**  Let x be real and B an integer. If for all n ≥ m the number B·Q_n·x is
  within 1/(8n+8) of an integer, then 4·B·x ∈ ℤ + ℤ·e.
  So B·Q_n·x either stays 1/(8n+8) away from ℤ infinitely often, or x is a rational combination of 1 and e;
  nothing in between is possible.
* `Pade.irrational_pi_add_e_of_far` : if for every B ≥ 1 the numbers B·Q_n·π are at distance ≥ 1/(8n+8) from ℤ
  for infinitely many n, then π + e is irrational (indeed 1, e, π are ℚ-linearly independent).

No `sorry`, no `native_decide`.  This does NOT prove π + e irrational.
-/
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.SumIteratedDerivative

open Real intervalIntegral Polynomial
open scoped Nat

namespace Pade

noncomputable def f (n : ℕ) : ℤ[X] := X ^ n * (X - 1) ^ n
noncomputable def S (n : ℕ) : ℤ[X] := sumIDeriv (f n)
/-- Padé denominator of e (up to sign). -/
noncomputable def Q (n : ℕ) : ℤ := (S n).eval 0 / (n ! : ℤ)
/-- Padé numerator of e (up to sign). -/
noncomputable def P (n : ℕ) : ℤ := (S n).eval 1 / (n ! : ℤ)

lemma S_eval_zero (n : ℕ) : (S n).eval 0 = (n ! : ℤ) * Q n := by
  obtain ⟨gp, -, h⟩ := aeval_sumIDeriv ℤ (f n) n
  have h0 := h 0 (by simp [f])
  have hd : ((n ! : ℤ)) ∣ (S n).eval 0 := by
    refine ⟨aeval 0 gp, ?_⟩
    have : (S n).eval 0 = aeval (0:ℤ) (sumIDeriv (f n)) := by simp [S, aeval_def, eval₂_eq_eval_map]
    rw [this, h0]; simp
  rw [Q, Int.mul_ediv_cancel' hd]

lemma S_eval_one (n : ℕ) : (S n).eval 1 = (n ! : ℤ) * P n := by
  obtain ⟨gp, -, h⟩ := aeval_sumIDeriv ℤ (f n) n
  have h1 := h 1 (by simp [f])
  have hd : ((n ! : ℤ)) ∣ (S n).eval 1 := by
    refine ⟨aeval 1 gp, ?_⟩
    have : (S n).eval 1 = aeval (1:ℤ) (sumIDeriv (f n)) := by simp [S, aeval_def, eval₂_eq_eval_map]
    rw [this, h1]; simp
  rw [P, Int.mul_ediv_cancel' hd]

/-- real versions -/
noncomputable def fr (n : ℕ) : ℝ[X] := (f n).map (Int.castRingHom ℝ)
noncomputable def Sr (n : ℕ) : ℝ[X] := sumIDeriv (fr n)

lemma Sr_eq (n : ℕ) : Sr n = (S n).map (Int.castRingHom ℝ) := by
  rw [Sr, fr, S, sumIDeriv_map]

lemma fr_eval (n : ℕ) (t : ℝ) : (fr n).eval t = t ^ n * (t - 1) ^ n := by
  simp [fr, f]

lemma Sr_eval_zero (n : ℕ) : (Sr n).eval 0 = (n ! : ℝ) * Q n := by
  rw [Sr_eq]
  have := Polynomial.eval_zero_map (Int.castRingHom ℝ) (S n)
  rw [this, S_eval_zero]; simp

lemma Sr_eval_one (n : ℕ) : (Sr n).eval 1 = (n ! : ℝ) * P n := by
  rw [Sr_eq]
  have := Polynomial.eval_one_map (Int.castRingHom ℝ) (S n)
  rw [this, S_eval_one]; simp

/-- Hermite's identity. -/
theorem integral_identity (n : ℕ) :
    (∫ t in (0:ℝ)..1, rexp (-t) * (fr n).eval t) = (Sr n).eval 0 - rexp (-1) * (Sr n).eval 1 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => -(rexp (-t) * (Sr n).eval t))
      (rexp (-t) * (fr n).eval t) t := by
    intro t _
    have h0 : HasDerivAt (fun t : ℝ => -t) (-1) t := (hasDerivAt_id' t).fun_neg
    have h1 := h0.exp
    have h2 := (h1.fun_mul ((Sr n).hasDerivAt t)).fun_neg
    refine h2.congr_deriv ?_
    have key : (Sr n).eval t = (fr n).eval t + (derivative (Sr n)).eval t := by
      have := congrArg (Polynomial.eval t) (sumIDeriv_eq_self_add (fr n))
      simpa [Sr] using this
    rw [key]; ring
  have hcont : Continuous fun t : ℝ => rexp (-t) * (fr n).eval t :=
    (Real.continuous_exp.comp continuous_neg).mul (fr n).continuous
  rw [integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  simp
  ring

theorem integral_bound (n : ℕ) :
    |∫ t in (0:ℝ)..1, rexp (-t) * (fr n).eval t| ≤ (1 / 4 : ℝ) ^ n := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun t : ℝ => rexp (-t) * (fr n).eval t) (C := (1 / 4 : ℝ) ^ n) (by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2
      rw [Real.norm_eq_abs, abs_mul, fr_eval, abs_of_pos (Real.exp_pos _)]
      have he : rexp (-t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith
      have hprod : |t ^ n * (t - 1) ^ n| ≤ (1 / 4 : ℝ) ^ n := by
        rw [← mul_pow, abs_pow]
        have habs : |t * (t - 1)| ≤ 1 / 4 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (t - 1 / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs n
      calc rexp (-t) * |t ^ n * (t - 1) ^ n| ≤ 1 * (1 / 4 : ℝ) ^ n :=
            mul_le_mul he hprod (abs_nonneg _) zero_le_one
        _ = (1 / 4 : ℝ) ^ n := one_mul _)
  simpa using h

/-- **Padé approximation of e**, with integer `Q n`, `P n`. -/
theorem exp_one_approx (n : ℕ) : |(Q n : ℝ) * rexp 1 - P n| ≤ 3 / (4 ^ n * (n ! : ℝ)) := by
  have hid := integral_identity n
  rw [Sr_eval_zero, Sr_eval_one] at hid
  have hfac : (0:ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have he : rexp 1 * rexp (-1) = 1 := by rw [← Real.exp_add]; simp
  have hkey : (Q n : ℝ) * rexp 1 - P n
      = rexp 1 * (∫ t in (0:ℝ)..1, rexp (-t) * (fr n).eval t) / (n ! : ℝ) := by
    rw [eq_div_iff hfac.ne', hid]; linear_combination ((n ! : ℝ) * P n) * he
  rw [hkey, abs_div, abs_mul, abs_of_pos (Real.exp_pos 1), abs_of_pos hfac, div_le_div_iff₀ hfac (by positivity)]
  have hb := integral_bound n
  have he3 : rexp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h4 : (0:ℝ) < 4 ^ n := by positivity
  have hJ : |∫ t in (0:ℝ)..1, rexp (-t) * (fr n).eval t| * 4 ^ n ≤ 1 := by
    have : (1 / 4 : ℝ) ^ n * 4 ^ n = 1 := by rw [← mul_pow]; norm_num
    calc _ ≤ (1 / 4 : ℝ) ^ n * 4 ^ n := mul_le_mul_of_nonneg_right hb h4.le
      _ = 1 := this
  have hJ0 := abs_nonneg (∫ t in (0:ℝ)..1, rexp (-t) * (fr n).eval t)
  nlinarith [mul_le_mul he3 hJ (by positivity) (by norm_num : (0:ℝ) ≤ 3), hfac]

/-- **Inheritance.**  If π + e = a/b, then b·Q n·π is within 3b/(4^n n!) of an integer, for every n. -/
theorem pi_inherits (a b : ℤ) (hb : 0 < b) (h : π + rexp 1 = (a:ℝ) / b) (n : ℕ) :
    ∃ p : ℤ, |(b:ℝ) * Q n * π - p| ≤ 3 * b / (4 ^ n * (n ! : ℝ)) := by
  refine ⟨a * Q n - b * P n, ?_⟩
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have hpi : π = (a:ℝ) / b - rexp 1 := by linarith
  have hrw : (b:ℝ) * Q n * π - ((a * Q n - b * P n : ℤ) : ℝ) = -(b * ((Q n : ℝ) * rexp 1 - P n)) := by
    rw [hpi]; push_cast; field_simp; ring
  rw [hrw, abs_neg, abs_mul, abs_of_pos hbr]
  have := mul_le_mul_of_nonneg_left (exp_one_approx n) hbr.le
  calc (b:ℝ) * |(Q n : ℝ) * rexp 1 - P n| ≤ b * (3 / (4 ^ n * (n ! : ℝ))) := this
    _ = 3 * b / (4 ^ n * (n ! : ℝ)) := by ring

/-- **Padé criterion.**  One good index per candidate denominator suffices. -/
theorem irrational_pi_add_e_of_pade
    (h : ∀ B : ℕ, 0 < B → ∃ n : ℕ, ∀ p : ℤ,
      3 * (B:ℝ) / (4 ^ n * (n ! : ℝ)) < |(B:ℝ) * Q n * π - p|) :
    Irrational (π + rexp 1) := by
  rintro ⟨r, hr⟩
  obtain ⟨n, hn⟩ := h r.den r.den_pos
  have hrd : (r:ℝ) = (r.num:ℝ) / (r.den:ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
  obtain ⟨p, hp⟩ := pi_inherits r.num r.den (by exact_mod_cast r.den_pos)
    (by rw [← hr, hrd]; push_cast; ring) n
  have := hn p
  push_cast at hp
  linarith


/-! ### The three-term recurrence -/

lemma fr_eq (n : ℕ) : fr n = X ^ n * (X - 1) ^ n := by
  simp [fr, f]

/-- J n = ∫₀¹ e^{-t} t^n (t-1)^n dt -/
noncomputable def J (n : ℕ) : ℝ := ∫ t in (0:ℝ)..1, rexp (-t) * (fr n).eval t

lemma exp_mul_J (n : ℕ) : rexp 1 * J n = (n ! : ℝ) * ((Q n : ℝ) * rexp 1 - P n) := by
  have hid := integral_identity n
  rw [Sr_eval_zero, Sr_eval_one] at hid
  have he : rexp 1 * rexp (-1) = 1 := by rw [← Real.exp_add]; simp
  rw [J, hid]; linear_combination (-(n ! : ℝ) * P n) * he

/-- second derivative identity for the kernel -/
lemma fr_second (m : ℕ) :
    derivative (derivative (fr (m + 2)))
      = (((m + 2) * (4 * m + 6) : ℕ) : ℝ[X]) * fr (m + 1) + (((m + 2) * (m + 1) : ℕ) : ℝ[X]) * fr m := by
  have h1 : derivative (fr (m + 2))
      = ((m + 2 : ℕ) : ℝ[X]) * X ^ (m + 1) * (X - 1) ^ (m + 1) * (2 * X - 1) := by
    simp only [fr_eq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_one,
      sub_zero, mul_one, Nat.add_succ_sub_one, C_eq_natCast]
    ring
  rw [h1]
  simp only [fr_eq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_one,
    sub_zero, mul_one, Nat.add_succ_sub_one, C_eq_natCast, derivative_natCast, zero_mul, zero_add,
    derivative_ofNat, add_zero]
  push_cast
  ring

/-- integration by parts twice, in one step -/
lemma integral_second (p : ℝ[X]) (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0)
    (h0' : (derivative p).eval 0 = 0) (h1' : (derivative p).eval 1 = 0) :
    (∫ t in (0:ℝ)..1, rexp (-t) * (derivative (derivative p)).eval t)
      = ∫ t in (0:ℝ)..1, rexp (-t) * p.eval t := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun t : ℝ => rexp (-t) * ((derivative p).eval t + p.eval t))
      (rexp (-t) * (derivative (derivative p)).eval t - rexp (-t) * p.eval t) t := by
    intro t _
    have h0 : HasDerivAt (fun t : ℝ => -t) (-1) t := (hasDerivAt_id' t).fun_neg
    have h1 := h0.exp
    have h2 := h1.fun_mul (((derivative p).hasDerivAt t).fun_add (p.hasDerivAt t))
    refine h2.congr_deriv ?_
    ring
  have c1 : Continuous fun t : ℝ => rexp (-t) * (derivative (derivative p)).eval t :=
    (Real.continuous_exp.comp continuous_neg).mul (derivative (derivative p)).continuous
  have c2 : Continuous fun t : ℝ => rexp (-t) * p.eval t :=
    (Real.continuous_exp.comp continuous_neg).mul p.continuous
  have key := integral_eq_sub_of_hasDerivAt hd ((c1.sub c2).intervalIntegrable _ _)
  rw [integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)] at key
  simp [h0, h1, h0', h1'] at key
  linarith

lemma rec_J (m : ℕ) :
    J (m + 2) = ((m + 2) * (4 * m + 6) : ℕ) * J (m + 1) + ((m + 2) * (m + 1) : ℕ) * J m := by
  have h := integral_second (fr (m + 2)) (by simp [fr_eq]) (by simp [fr_eq])
    (by simp [fr_eq, derivative_mul, derivative_pow]) (by simp [fr_eq, derivative_mul, derivative_pow])
  rw [fr_second] at h
  have cJ : ∀ n, IntervalIntegrable (fun t : ℝ => rexp (-t) * (fr n).eval t) MeasureTheory.volume 0 1 :=
    fun n => ((Real.continuous_exp.comp continuous_neg).mul (fr n).continuous).intervalIntegrable _ _
  have hlin : (∫ t in (0:ℝ)..1, rexp (-t) * ((((m + 2) * (4 * m + 6) : ℕ) : ℝ[X]) * fr (m + 1)
        + (((m + 2) * (m + 1) : ℕ) : ℝ[X]) * fr m).eval t)
      = ((m + 2) * (4 * m + 6) : ℕ) * J (m + 1) + ((m + 2) * (m + 1) : ℕ) * J m := by
    have : (fun t : ℝ => rexp (-t) * ((((m + 2) * (4 * m + 6) : ℕ) : ℝ[X]) * fr (m + 1)
        + (((m + 2) * (m + 1) : ℕ) : ℝ[X]) * fr m).eval t)
        = fun t => (((m + 2) * (4 * m + 6) : ℕ) : ℝ) * (rexp (-t) * (fr (m + 1)).eval t)
          + (((m + 2) * (m + 1) : ℕ) : ℝ) * (rexp (-t) * (fr m).eval t) := by
      funext t; simp only [eval_add, eval_mul, eval_natCast]; ring
    rw [this, integral_add ((cJ _).const_mul _) ((cJ _).const_mul _), integral_const_mul,
      integral_const_mul, J, J]
  rw [J, ← h, hlin]

/-- L n = Q n · e − P n -/
noncomputable def L (n : ℕ) : ℝ := (Q n : ℝ) * rexp 1 - P n

lemma rec_L (m : ℕ) : L (m + 2) = (4 * m + 6 : ℕ) * L (m + 1) + L m := by
  have h := rec_J m
  have e2 := exp_mul_J (m + 2)
  have e1 := exp_mul_J (m + 1)
  have e0 := exp_mul_J m
  have hf2 : ((m + 2) ! : ℝ) = (m + 2) * (m + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hf1 : ((m + 1) ! : ℝ) = (m + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hm : (0:ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hpos : (0:ℝ) < (m + 2) * (m + 1) * (m ! : ℝ) := by positivity
  have key : (m + 2) * (m + 1) * (m ! : ℝ) * L (m + 2)
      = (m + 2) * (m + 1) * (m ! : ℝ) * ((4 * m + 6 : ℕ) * L (m + 1) + L m) := by
    have e2' : rexp 1 * J (m + 2) = (m + 2) * (m + 1) * (m ! : ℝ) * L (m + 2) := by rw [e2, hf2, L]
    have e1' : rexp 1 * J (m + 1) = (m + 1) * (m ! : ℝ) * L (m + 1) := by rw [e1, hf1, L]
    have e0' : rexp 1 * J m = (m ! : ℝ) * L m := by rw [e0, L]
    rw [← e2', h]; push_cast
    linear_combination ((m:ℝ) + 2) * (4 * m + 6) * e1' + ((m:ℝ) + 2) * (m + 1) * e0'
  exact mul_left_cancel₀ hpos.ne' key

/-! ### Non-vanishing, irrationality of e -/

lemma J_ne_zero (n : ℕ) : J n ≠ 0 := by
  have hc : Continuous fun t : ℝ => rexp (-t) * (t ^ n * (1 - t) ^ n) := by fun_prop
  have hpos : 0 < ∫ t in (0:ℝ)..1, rexp (-t) * (t ^ n * (1 - t) ^ n) :=
    intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
      (fun t ht => mul_pos (Real.exp_pos _) (mul_pos (pow_pos ht.1 n) (pow_pos (by linarith [ht.2]) n)))
      one_pos
  have hrel : (∫ t in (0:ℝ)..1, rexp (-t) * (t ^ n * (1 - t) ^ n)) = (-1) ^ n * J n := by
    rw [J, ← integral_const_mul]
    congr 1; funext t
    rw [fr_eval, show (1 - t) = -(t - 1) by ring, neg_pow]; ring
  intro h0
  rw [hrel, h0, mul_zero] at hpos
  exact lt_irrefl _ hpos

lemma L_ne_zero (n : ℕ) : L n ≠ 0 := by
  intro h
  have := exp_mul_J n
  rw [← L, h, mul_zero] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact (Real.exp_pos 1).ne' h1
  · exact J_ne_zero n h1

lemma L_bound (n : ℕ) : |L n| ≤ 3 / (4 ^ n * (n ! : ℝ)) := exp_one_approx n

lemma L_small (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hc : 0 ≤ c) (hcn : c ≤ n) : c * |L n| ≤ 3 / 4 := by
  have hfac : (n:ℝ) ≤ (n ! : ℝ) := by exact_mod_cast Nat.self_le_factorial n
  have h4 : (4:ℝ) ≤ 4 ^ n := by
    calc (4:ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hden : (0:ℝ) < 4 ^ n * (n ! : ℝ) := by positivity
  calc c * |L n| ≤ n * (3 / (4 ^ n * (n ! : ℝ))) :=
        mul_le_mul hcn (L_bound n) (abs_nonneg _) hn0.le
    _ ≤ 3 / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]
        nlinarith [mul_le_mul h4 hfac hn0.le (by positivity : (0:ℝ) ≤ 4 ^ n)]

/-- e is irrational. -/
theorem irrational_exp_one : Irrational (rexp 1) := by
  rintro ⟨r, hr⟩
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hrd : (r:ℝ) = (r.num:ℝ) / (r.den:ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
  have hint : (r.den:ℝ) * L r.den = ((Q r.den * r.num - P r.den * r.den : ℤ) : ℝ) := by
    rw [L, ← hr, hrd]; push_cast; field_simp
  have hsm : |(r.den:ℝ) * L r.den| ≤ 3 / 4 := by
    rw [abs_mul, abs_of_pos hd]
    exact L_small r.den r.den_pos _ hd.le le_rfl
  have hne : (r.den:ℝ) * L r.den ≠ 0 := mul_ne_zero hd.ne' (L_ne_zero _)
  rw [hint] at hsm hne
  have h1 : |(Q r.den * r.num - P r.den * r.den : ℤ)| < 1 := by
    have : |((Q r.den * r.num - P r.den * r.den : ℤ) : ℝ)| < 1 := lt_of_le_of_lt hsm (by norm_num)
    exact_mod_cast this
  have h2 := Int.abs_lt_one_iff.mp h1
  exact hne (by exact_mod_cast h2)

theorem rec_Q (m : ℕ) : Q (m + 2) = (4 * m + 6 : ℕ) * Q (m + 1) + Q m := by
  have h := rec_L m
  simp only [L] at h
  by_contra hne
  have hz : (Q (m + 2) - (4 * m + 6 : ℕ) * Q (m + 1) - Q m : ℤ) ≠ 0 := by
    intro h0; apply hne; linarith
  apply irrational_exp_one
  refine ⟨((P (m + 2) - (4 * m + 6 : ℕ) * P (m + 1) - P m : ℤ) : ℚ)
    / (Q (m + 2) - (4 * m + 6 : ℕ) * Q (m + 1) - Q m : ℤ), ?_⟩
  have hzr : ((Q (m + 2) - (4 * m + 6 : ℕ) * Q (m + 1) - Q m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hz
  push_cast at hzr h ⊢
  rw [div_eq_iff hzr]
  linear_combination -h

theorem rec_P (m : ℕ) : P (m + 2) = (4 * m + 6 : ℕ) * P (m + 1) + P m := by
  have h := rec_L m
  have hq := rec_Q m
  simp only [L] at h
  have : ((P (m + 2) : ℤ) : ℝ) = (((4 * m + 6 : ℕ) * P (m + 1) + P m : ℤ) : ℝ) := by
    have hq' : ((Q (m + 2) : ℤ) : ℝ) = (4 * m + 6 : ℕ) * (Q (m + 1) : ℝ) + Q m := by exact_mod_cast hq
    push_cast at h hq' ⊢
    rw [hq'] at h; linarith
  exact_mod_cast this


/-! ### Initial values and the Casoratian -/

lemma S_zero : S 0 = 1 := by
  have : f 0 = C 1 := by simp [f]
  rw [S, this, sumIDeriv_C]; simp

lemma S_one : S 1 = X ^ 2 + X + 1 := by
  have e1 : f 1 = X ^ 2 - X := by simp [f]; ring
  have d1 : derivative (X ^ 2 - X : ℤ[X]) = C 2 * X - C 1 := by
    simp [derivative_pow]
  have d2 : derivative (C 2 * X - C 1 : ℤ[X]) = C 2 := by simp
  rw [S, e1, sumIDeriv_eq_self_add, ← sumIDeriv_derivative, d1, sumIDeriv_eq_self_add,
    ← sumIDeriv_derivative, d2, sumIDeriv_C]
  simp only [map_ofNat, map_one]; ring

lemma Q_zero : Q 0 = 1 := by simp [Q, S_zero]
lemma P_zero : P 0 = 1 := by simp [P, S_zero]
lemma Q_one : Q 1 = 1 := by simp [Q, S_one]
lemma P_one : P 1 = 3 := by simp [P, S_one]

/-- Casoratian -/
noncomputable def W (n : ℕ) : ℤ := Q (n + 1) * P n - Q n * P (n + 1)

lemma W_succ (n : ℕ) : W (n + 1) = -W n := by
  simp only [W, rec_Q n, rec_P n]; ring

lemma W_sq (n : ℕ) : W n ^ 2 = 4 := by
  induction n with
  | zero => simp [W, Q_zero, P_zero, Q_one, P_one]
  | succ k ih => rw [W_succ, neg_sq, ih]

lemma Q_ne_zero (n : ℕ) (hn : 1 ≤ n) : Q n ≠ 0 := by
  intro h0
  have hL : L n = -(P n : ℝ) := by simp [L, h0]
  have hs := L_small n hn 1 zero_le_one (by exact_mod_cast hn)
  rw [one_mul, hL, abs_neg] at hs
  have h1 : |P n| < 1 := by
    have : |((P n : ℤ) : ℝ)| < 1 := lt_of_le_of_lt hs (by norm_num)
    exact_mod_cast this
  have h2 := Int.abs_lt_one_iff.mp h1
  apply L_ne_zero n
  rw [hL, h2]; simp

/-! ### The zero–one law -/

/-- **Rigidity.**  If `B·Q n·x` is within `1/(8n+8)` of an integer for every `n ≥ m`, then
`4·B·x ∈ ℤ + ℤ·e`. -/
theorem rigidity (B : ℤ) (x : ℝ) (m : ℕ)
    (h : ∀ n, m ≤ n → ∃ p : ℤ, |(B:ℝ) * Q n * x - p| < 1 / (8 * n + 8)) :
    ∃ a b : ℤ, 4 * (B:ℝ) * x = a + b * rexp 1 := by
  classical
  -- choose the nearest integers
  have h' : ∀ n, ∃ p : ℤ, m ≤ n → |(B:ℝ) * Q n * x - p| < 1 / (8 * n + 8) := by
    intro n
    by_cases hn : m ≤ n
    · obtain ⟨p, hp⟩ := h n hn; exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose p hp using h'
  -- step 1: p satisfies the recurrence from m on
  have hrec : ∀ n, m ≤ n → p (n + 2) = (4 * n + 6 : ℕ) * p (n + 1) + p n := by
    intro n hn
    have d0 := hp n hn
    have d1 := hp (n + 1) (by omega)
    have d2 := hp (n + 2) (by omega)
    have hq : ((Q (n + 2) : ℤ) : ℝ) = (4 * n + 6 : ℕ) * (Q (n + 1) : ℝ) + Q n := by
      exact_mod_cast rec_Q n
    have hreal : ((p (n + 2) - (4 * n + 6 : ℕ) * p (n + 1) - p n : ℤ) : ℝ)
        = -(((B:ℝ) * Q (n + 2) * x - p (n + 2))
            - (4 * n + 6 : ℕ) * ((B:ℝ) * Q (n + 1) * x - p (n + 1))
            - ((B:ℝ) * Q n * x - p n)) := by
      push_cast at hq ⊢; rw [hq]; ring
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have b0 : (1:ℝ) / (8 * n + 8) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have b2 : (1:ℝ) / (8 * (n + 2 : ℕ) + 8) ≤ 1 / 24 := by
      push_cast; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have b1 : ((4 * n + 6 : ℕ) : ℝ) * (1 / (8 * (n + 1 : ℕ) + 8)) ≤ 1 / 2 := by
      push_cast; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have habs : |((p (n + 2) - (4 * n + 6 : ℕ) * p (n + 1) - p n : ℤ) : ℝ)| < 1 := by
      rw [hreal, abs_neg]
      have t1 := abs_sub (((B:ℝ) * Q (n + 2) * x - p (n + 2))
            - (4 * n + 6 : ℕ) * ((B:ℝ) * Q (n + 1) * x - p (n + 1))) ((B:ℝ) * Q n * x - p n)
      have t2 := abs_sub ((B:ℝ) * Q (n + 2) * x - p (n + 2))
            ((4 * n + 6 : ℕ) * ((B:ℝ) * Q (n + 1) * x - p (n + 1)))
      have t3 : |((4 * n + 6 : ℕ) : ℝ) * ((B:ℝ) * Q (n + 1) * x - p (n + 1))|
          ≤ ((4 * n + 6 : ℕ) : ℝ) * (1 / (8 * (n + 1 : ℕ) + 8)) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left d1.le (Nat.cast_nonneg _)
      linarith
    have hz : |p (n + 2) - (4 * n + 6 : ℕ) * p (n + 1) - p n| < 1 := by exact_mod_cast habs
    have := Int.abs_lt_one_iff.mp hz
    linarith
  -- step 2: Cramer with the Casoratian
  set A : ℕ → ℤ := fun n => p (n + 1) * P n - p n * P (n + 1) with hA
  set Bn : ℕ → ℤ := fun n => Q (n + 1) * p n - Q n * p (n + 1) with hBn
  have hAs : ∀ n, m ≤ n → A (n + 1) = -A n := by
    intro n hn; simp only [hA, hrec n hn, rec_P n]; ring
  have hBs : ∀ n, m ≤ n → Bn (n + 1) = -Bn n := by
    intro n hn; simp only [hBn, hrec n hn, rec_Q n]; ring
  have hAW : ∀ n, m ≤ n → A n * W n = A m * W m := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hAs k hk, W_succ, neg_mul_neg, ih]
  have hBW : ∀ n, m ≤ n → Bn n * W n = Bn m * W m := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hBs k hk, W_succ, neg_mul_neg, ih]
  have hcram : ∀ n, m ≤ n → 4 * p n = (A m * W m) * Q n + (Bn m * W m) * P n := by
    intro n hn
    have e : W n * p n = A n * Q n + Bn n * P n := by simp only [hA, hBn, W]; ring
    calc 4 * p n = W n ^ 2 * p n := by rw [W_sq]
      _ = W n * (W n * p n) := by ring
      _ = W n * (A n * Q n + Bn n * P n) := by rw [e]
      _ = (A n * W n) * Q n + (Bn n * W n) * P n := by ring
      _ = (A m * W m) * Q n + (Bn m * W m) * P n := by rw [hAW n hn, hBW n hn]
  refine ⟨A m * W m, Bn m * W m, ?_⟩
  set a : ℤ := A m * W m
  set b : ℤ := Bn m * W m
  set c : ℝ := 4 * (B:ℝ) * x - a - b * rexp 1 with hc
  -- step 3: Q n · c is small, |Q n| ≥ 1
  have hbound : ∀ n : ℕ, m ≤ n → 1 ≤ n → |c| ≤ (1 / 2 + 3 * |(b:ℝ)|) / n := by
    intro n hn hn1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have hQ : (1:ℝ) ≤ |(Q n : ℝ)| := by
      have : (1:ℤ) ≤ |Q n| := Int.one_le_abs (Q_ne_zero n hn1)
      exact_mod_cast this
    have hcr : ((4 * p n : ℤ) : ℝ) = a * (Q n : ℝ) + b * P n := by exact_mod_cast hcram n hn
    have hid : (Q n : ℝ) * c = 4 * ((B:ℝ) * Q n * x - p n) - b * L n := by
      push_cast at hcr; simp only [hc, L]; linear_combination hcr
    have hd := hp n hn
    have hL : |L n| ≤ 3 / n := by
      have h4 : (1:ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
      have hfac : (n:ℝ) ≤ (n ! : ℝ) := by exact_mod_cast Nat.self_le_factorial n
      refine le_trans (L_bound n) ?_
      rw [div_le_div_iff₀ (by positivity) hn0]
      nlinarith [mul_le_mul h4 hfac hn0.le (by positivity : (0:ℝ) ≤ 4 ^ n)]
    have hsmall : |(Q n : ℝ) * c| ≤ (1 / 2 + 3 * |(b:ℝ)|) / n := by
      rw [hid]
      have t1 := abs_sub (4 * ((B:ℝ) * Q n * x - p n)) ((b:ℝ) * L n)
      have t2 : |4 * ((B:ℝ) * Q n * x - p n)| ≤ 1 / 2 / n := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
        have : (1:ℝ) / (8 * n + 8) ≤ 1 / (8 * n) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have h8 : (1:ℝ) / (8 * n) = 1 / 2 / n / 4 := by field_simp; ring
        linarith
      have t3 : |(b:ℝ) * L n| ≤ 3 * |(b:ℝ)| / n := by
        rw [abs_mul]
        calc |(b:ℝ)| * |L n| ≤ |(b:ℝ)| * (3 / n) := mul_le_mul_of_nonneg_left hL (abs_nonneg _)
          _ = 3 * |(b:ℝ)| / n := by ring
      have : (1 / 2 + 3 * |(b:ℝ)|) / n = 1 / 2 / n + 3 * |(b:ℝ)| / n := by ring
      linarith
    calc |c| = 1 * |c| := (one_mul _).symm
      _ ≤ |(Q n : ℝ)| * |c| := mul_le_mul_of_nonneg_right hQ (abs_nonneg _)
      _ = |(Q n : ℝ) * c| := (abs_mul _ _).symm
      _ ≤ _ := hsmall
  have hc0 : c = 0 := by
    by_contra hne
    have hpos : 0 < |c| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 / 2 + 3 * |(b:ℝ)|) / |c| + m + 1)
    have hK : (0:ℝ) ≤ (1 / 2 + 3 * |(b:ℝ)|) / |c| := by positivity
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have hnm : m ≤ n := by
      have : (m:ℝ) < n := by linarith
      exact_mod_cast this.le
    have hn1 : 1 ≤ n := by
      have : (1:ℝ) < n := by linarith
      exact_mod_cast this.le
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have hb := hbound n hnm hn1
    rw [le_div_iff₀ hn0] at hb
    have : (1 / 2 + 3 * |(b:ℝ)|) / |c| < n := by linarith
    rw [div_lt_iff₀ hpos] at this
    nlinarith
  rw [hc] at hc0
  linarith

lemma four_pow_gt (n : ℕ) (hn : 3 ≤ n) : 8 * n + 8 < 4 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- If some integer relation `A·e + B·π + C = 0` with `B ≠ 0` holds, the numbers `|B|·Q n·π` are eventually
within `1/(8n+8)` of integers. -/
theorem near_of_relation (A B C : ℤ) (hB : B ≠ 0) (hrel : (A:ℝ) * rexp 1 + B * π + C = 0) :
    ∀ n : ℕ, 3 * A.natAbs + 3 ≤ n → ∃ p : ℤ, |((B.natAbs : ℕ) : ℝ) * Q n * π - p| < 1 / (8 * n + 8) := by
  intro n hn
  have hn3 : 3 ≤ n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- |B|·π = -s·(C + A e), s = sign B
  obtain ⟨s, hs, hsB⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ((B.natAbs : ℕ) : ℤ) = s * B := by
    rcases le_or_gt 0 B with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact Int.natAbs_of_nonneg h⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; exact Int.ofNat_natAbs_of_nonpos h.le⟩
  have hsr : ((B.natAbs : ℕ) : ℝ) = (s:ℝ) * B := by
    have h := congrArg (Int.cast : ℤ → ℝ) hsB
    push_cast at h
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h
  refine ⟨-(s * (C * Q n + A * P n)), ?_⟩
  have hid : ((B.natAbs : ℕ) : ℝ) * Q n * π - ((-(s * (C * Q n + A * P n)) : ℤ) : ℝ)
      = -((s:ℝ) * A * L n) := by
    rw [hsr]; push_cast; simp only [L]; linear_combination (s:ℝ) * Q n * hrel
  rw [hid, abs_neg, abs_mul, abs_mul]
  have hs1 : |(s:ℝ)| = 1 := by rcases hs with h | h <;> simp [h]
  rw [hs1, one_mul]
  have hA : |(A:ℝ)| = (A.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hAn : |(A:ℝ)| ≤ n / 3 := by
    rw [hA, le_div_iff₀ (by norm_num)]
    have : (A.natAbs : ℝ) * 3 + 3 ≤ n := by exact_mod_cast (by omega : A.natAbs * 3 + 3 ≤ n)
    linarith
  have hfac : (n:ℝ) ≤ (n ! : ℝ) := by exact_mod_cast Nat.self_le_factorial n
  have h4 : (8 * (n:ℝ) + 8) < 4 ^ n := by
    exact_mod_cast four_pow_gt n hn3
  have hden : (0:ℝ) < 4 ^ n * (n ! : ℝ) := by positivity
  calc |(A:ℝ)| * |L n| ≤ n / 3 * (3 / (4 ^ n * (n ! : ℝ))) :=
        mul_le_mul hAn (L_bound n) (abs_nonneg _) (by positivity)
    _ = n / (4 ^ n * (n ! : ℝ)) := by field_simp
    _ < 1 / (8 * n + 8) := by
        rw [div_lt_div_iff₀ hden (by positivity)]
        nlinarith [mul_le_mul h4.le hfac hn0.le (by positivity : (0:ℝ) ≤ 4 ^ n), hn0]

/-- **Zero–one law, as an equivalence.**  `1, e, π` are ℚ-linearly independent if and only if, for every
`B ≥ 1`, the numbers `B·Q n·π` stay at distance at least `1/(8n+8)` from the integers for infinitely many `n`. -/
theorem linIndep_iff_far :
    (∀ A B C : ℤ, (A:ℝ) * rexp 1 + B * π + C = 0 → A = 0 ∧ B = 0 ∧ C = 0) ↔
    (∀ B : ℕ, 0 < B → ∀ m : ℕ, ∃ n, m ≤ n ∧ ∀ p : ℤ, 1 / (8 * (n:ℝ) + 8) ≤ |(B:ℝ) * Q n * π - p|) := by
  constructor
  · intro hind B hB m
    by_contra hcon
    push Not at hcon
    obtain ⟨a, b, hab⟩ := rigidity (B:ℤ) π m (fun n hn => by
      obtain ⟨p, hp⟩ := hcon n hn; exact ⟨p, by exact_mod_cast hp⟩)
    have := hind (-b) (4 * B) (-a) (by push_cast at hab ⊢; linarith)
    omega
  · intro hfar A B C hrel
    by_cases hB : B = 0
    · subst hB
      have hA : A = 0 := by
        by_contra hA
        apply irrational_exp_one
        refine ⟨(-C : ℚ) / A, ?_⟩
        have hAr : (A:ℝ) ≠ 0 := by exact_mod_cast hA
        push_cast; rw [div_eq_iff hAr]; push_cast at hrel; linarith
      subst hA
      refine ⟨rfl, rfl, ?_⟩
      have : (C:ℝ) = 0 := by simpa using hrel
      exact_mod_cast this
    · exfalso
      obtain ⟨n, hn, hp⟩ := hfar B.natAbs (Int.natAbs_pos.mpr hB) (3 * A.natAbs + 3)
      obtain ⟨p, hlt⟩ := near_of_relation A B C hB hrel n hn
      exact absurd (hp p) (not_le.mpr hlt)

/-- Consequence for the target. -/
theorem irrational_pi_add_e_of_far
    (hfar : ∀ B : ℕ, 0 < B → ∀ m : ℕ, ∃ n, m ≤ n ∧
      ∀ p : ℤ, 1 / (8 * (n:ℝ) + 8) ≤ |(B:ℝ) * Q n * π - p|) :
    Irrational (π + rexp 1) := by
  have hind := linIndep_iff_far.mpr hfar
  rintro ⟨r, hr⟩
  have hd : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hrd : (r:ℝ) = (r.num:ℝ) / (r.den:ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
  have := hind r.den r.den (-r.num) (by
    have : (r.den:ℝ) * (π + rexp 1) = r.num := by rw [← hr, hrd]; field_simp
    push_cast; linarith)
  exact r.den_ne_zero (by exact_mod_cast this.1)

end Pade

#print axioms Pade.rec_Q
#print axioms Pade.rec_P
#print axioms Pade.irrational_exp_one
#print axioms Pade.rigidity
#print axioms Pade.linIndep_iff_far
#print axioms Pade.irrational_pi_add_e_of_far
