/-
# Round 21: π would inherit the Padé approximations of e

`Pade.Q n`, `Pade.P n` are the integer Padé (Hermite) denominators and numerators of e, defined from the sum of
iterated derivatives of X^n (X-1)^n divided by n!.

* `Pade.exp_one_approx`      : |Q n · e − P n| ≤ 3 / (4^n · n!)            (unconditional)
* `Pade.pi_inherits`         : if π + e = a/b then for every n some integer p has
                               |b·Q n·π − p| ≤ 3b / (4^n · n!)
* `Pade.irrational_pi_add_e_of_pade` : if for every B ≥ 1 SOME n has dist(B·Q n·π, ℤ) > 3B/(4^n n!),
                               then π + e is irrational.

`pi_inherits` is the formal core of the "divergence on average" and "logarithmic Flint Hills" consequences
(ChatGPT Rounds 19–20).  No `sorry`, no `native_decide`.  This does NOT prove π + e irrational.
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

end Pade

#print axioms Pade.exp_one_approx
#print axioms Pade.pi_inherits
#print axioms Pade.irrational_pi_add_e_of_pade
