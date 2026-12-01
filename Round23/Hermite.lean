/-
# Round 23: Hermite's theorem (e is transcendental) and the classical unconditional facts about π + e

Mathlib (at the pinned revision) contains only the analytic half of Lindemann–Weierstrass.  This file finishes
the special case `Transcendental ℚ e` from it and derives, with no hypotheses:

* `transcendental_exp_one`        : e is transcendental.
* `irrational_add_or_mul`         : π + e or π·e is irrational.
* `transcendental_add_or_mul`     : π + e or π·e is transcendental.
* `unique_exceptional`            : if π + f(e) and π + g(e) are both rational (f, g ∈ ℚ[X]) then f − g is constant.

None of this proves `Irrational (π + e)`.  No `sorry`, no `native_decide`.
-/
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Data.Nat.Prime.Infinite

open Real Polynomial
open scoped Nat

namespace Hermite

/-- An algebraic `e` would be a root of an integer polynomial with nonzero constant term. -/
lemma exists_int_poly (h : IsAlgebraic ℚ (rexp 1)) :
    ∃ q : ℤ[X], q.eval 0 ≠ 0 ∧ aeval (rexp 1) q = 0 := by
  have hZ : IsAlgebraic ℤ (rexp 1) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 h
  obtain ⟨q0, hq0, hq0e⟩ := hZ
  have key : ∀ n : ℕ, ∀ q : ℤ[X], q.natDegree = n → q ≠ 0 → aeval (rexp 1) q = 0 →
      ∃ q : ℤ[X], q.eval 0 ≠ 0 ∧ aeval (rexp 1) q = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro q hn hq hqe
      by_cases h0 : q.eval 0 = 0
      · have hc0 : q.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact h0
        have hdiv : q = divX q * X := by
          have := divX_mul_X_add q
          rw [hc0] at this; simpa using this.symm
        have hd : divX q ≠ 0 := by
          intro hz; rw [hz, zero_mul] at hdiv; exact hq hdiv
        have he : aeval (rexp 1) (divX q) = 0 := by
          rw [hdiv, map_mul, aeval_X] at hqe
          exact (mul_eq_zero.1 hqe).resolve_right (Real.exp_pos 1).ne'
        have hdeg : q.natDegree ≠ 0 := by
          intro h00
          have hC := eq_C_of_natDegree_eq_zero h00
          rw [hc0] at hC
          exact hq (by simpa using hC)
        have hlt : (divX q).natDegree < n := by
          rw [← hn, natDegree_divX_eq_natDegree_tsub_one]; omega
        exact ih _ hlt (divX q) rfl hd he
      · exact ⟨q, h0, hqe⟩
  exact key _ q0 rfl hq0 hq0e

/-- **Hermite (1873): e is transcendental.** -/
theorem transcendental_exp_one : Transcendental ℚ (rexp 1) := by
  intro h
  obtain ⟨q, hq0, hqe⟩ := exists_int_poly h
  set d := q.natDegree with hd
  set f : ℤ[X] := ∏ k ∈ Finset.range d, (X - C ((k + 1 : ℕ) : ℤ)) with hf
  have hf0 : f.eval 0 ≠ 0 := by
    rw [hf, eval_prod, Finset.prod_ne_zero_iff]
    intro k _
    simp only [eval_sub, eval_X, eval_C]
    push_cast; omega
  have hfne : f ≠ 0 := fun h0 => hf0 (by rw [h0, eval_zero])
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  set S : ℝ := ∑ k ∈ Finset.range d, |(q.coeff (k + 1) : ℝ)| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop |c|).const_mul ((S + 1) * |c|)
  rw [mul_zero] at hlim
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes
    (max (M + 1) (max ((eval 0 f).natAbs + 1) ((eval 0 q).natAbs + 1)))
  have hpM : M ≤ p - 1 := by have := le_max_left (M + 1) (max ((eval 0 f).natAbs + 1) ((eval 0 q).natAbs + 1)); omega
  have hpf : (eval 0 f).natAbs < p := by
    have := le_max_left ((eval 0 f).natAbs + 1) ((eval 0 q).natAbs + 1)
    have := le_max_right (M + 1) (max ((eval 0 f).natAbs + 1) ((eval 0 q).natAbs + 1)); omega
  have hpq : (eval 0 q).natAbs < p := by
    have := le_max_right ((eval 0 f).natAbs + 1) ((eval 0 q).natAbs + 1)
    have := le_max_right (M + 1) (max ((eval 0 f).natAbs + 1) ((eval 0 q).natAbs + 1)); omega
  obtain ⟨n, hpn, gp, -, hgp⟩ := hc p hpf hp
  -- the real bound δ
  set δ : ℝ := |c| ^ p / ((p - 1)! : ℝ) with hδ
  have hfac : (0:ℝ) < ((p - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hδ0 : 0 ≤ δ := div_nonneg (pow_nonneg (abs_nonneg c) p) hfac.le
  have hδ1 : (S + 1) * δ < 1 := by
    have := hM (p - 1) hpM
    have hpp : p = (p - 1) + 1 := by have := hp.pos; omega
    have e1 : δ = |c| * (|c| ^ (p - 1) / ((p - 1)! : ℝ)) := by
      rw [hδ]; conv_lhs => rw [hpp, pow_succ]
      rw [show p - 1 + 1 - 1 = p - 1 by omega]; ring
    rw [e1]; linarith
  set G : ℕ → ℤ := fun k => gp.eval ((k + 1 : ℕ) : ℤ) with hG
  have hroot : ∀ k ∈ Finset.range d,
      |(n:ℝ) * rexp 1 ^ (k + 1) - p * (G k : ℝ)| ≤ δ := by
    intro k hk
    have hmem : ((k + 1 : ℕ) : ℂ) ∈ f.aroots ℂ := by
      rw [mem_aroots]
      refine ⟨hfne, ?_⟩
      rw [hf, map_prod]
      apply Finset.prod_eq_zero hk
      simp
    have h1 := hgp hmem
    have hexp : Complex.exp ((k + 1 : ℕ) : ℂ) = ((rexp 1 ^ (k + 1) : ℝ) : ℂ) := by
      rw [Real.exp_one_pow, Complex.ofReal_exp, Complex.ofReal_natCast]
    have hev : aeval ((k + 1 : ℕ) : ℂ) gp = ((G k : ℤ) : ℂ) := by
      have := aeval_algebraMap_apply ℂ ((k + 1 : ℕ) : ℤ) gp
      simpa [hG] using this
    rw [hexp, hev, zsmul_eq_mul, nsmul_eq_mul] at h1
    have hcast : ((n:ℂ) * ((rexp 1 ^ (k + 1) : ℝ) : ℂ) - (p:ℂ) * ((G k : ℤ) : ℂ))
        = (((n:ℝ) * rexp 1 ^ (k + 1) - p * (G k : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [hδ]
    apply div_le_div_of_nonneg_right _ hfac.le
    calc c ^ p ≤ |c ^ p| := le_abs_self _
      _ = |c| ^ p := abs_pow c p
  -- the algebraic relation, split off the constant term
  have hrel : ∑ k ∈ Finset.range d, (q.coeff (k + 1) : ℝ) * rexp 1 ^ (k + 1) = -(q.coeff 0 : ℝ) := by
    have := hqe
    rw [aeval_eq_sum_range, Finset.sum_range_succ'] at this
    simp only [zsmul_eq_mul, pow_zero, mul_one] at this
    linarith
  set N : ℤ := n * q.coeff 0 + p * ∑ k ∈ Finset.range d, q.coeff (k + 1) * G k with hN
  have hNr : (N:ℝ) = -∑ k ∈ Finset.range d,
      (q.coeff (k + 1) : ℝ) * ((n:ℝ) * rexp 1 ^ (k + 1) - p * (G k : ℝ)) := by
    have e1 : ∑ k ∈ Finset.range d, (q.coeff (k + 1) : ℝ) * ((n:ℝ) * rexp 1 ^ (k + 1) - p * (G k : ℝ))
        = (n:ℝ) * ∑ k ∈ Finset.range d, (q.coeff (k + 1) : ℝ) * rexp 1 ^ (k + 1)
          - p * ∑ k ∈ Finset.range d, (q.coeff (k + 1) : ℝ) * (G k : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intros; ring
    rw [e1, hrel, hN]; push_cast; ring
  have hNabs : |(N:ℝ)| < 1 := by
    rw [hNr, abs_neg]
    calc |∑ k ∈ Finset.range d, (q.coeff (k + 1) : ℝ) * ((n:ℝ) * rexp 1 ^ (k + 1) - p * (G k : ℝ))|
        ≤ ∑ k ∈ Finset.range d, |(q.coeff (k + 1) : ℝ) * ((n:ℝ) * rexp 1 ^ (k + 1) - p * (G k : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range d, |(q.coeff (k + 1) : ℝ)| * δ := by
          apply Finset.sum_le_sum; intro k hk
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hroot k hk) (abs_nonneg _)
      _ = S * δ := by rw [hS, Finset.sum_mul]
      _ < 1 := by nlinarith
  have hN0 : N = 0 := by
    have : |N| < 1 := by exact_mod_cast hNabs
    exact Int.abs_lt_one_iff.1 this
  have hdvd : (p:ℤ) ∣ n * q.coeff 0 := by
    have : n * q.coeff 0 = (p:ℤ) * (-∑ k ∈ Finset.range d, q.coeff (k + 1) * G k) := by
      rw [hN] at hN0; linarith
    exact ⟨_, this⟩
  rcases Int.Prime.dvd_mul' hp hdvd with h1 | h1
  · exact hpn h1
  · have hlt : |q.coeff 0| < (p:ℤ) := by
      rw [coeff_zero_eq_eval_zero, Int.abs_eq_natAbs]; exact_mod_cast hpq
    have := Int.eq_zero_of_abs_lt_dvd h1 hlt
    exact hq0 (by rw [← coeff_zero_eq_eval_zero]; exact this)

/-- π + e and π·e are not both algebraic. -/
theorem transcendental_add_or_mul :
    Transcendental ℚ (π + rexp 1) ∨ Transcendental ℚ (π * rexp 1) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hs, hp⟩ := hcon
  rw [Transcendental, not_not] at hs hp
  apply transcendental_exp_one
  let K := algebraicClosure ℚ ℝ
  have hsK : π + rexp 1 ∈ K := mem_algebraicClosure_iff.2 hs
  have hpK : π * rexp 1 ∈ K := mem_algebraicClosure_iff.2 hp
  let P : K[X] := X ^ 2 - C ⟨π + rexp 1, hsK⟩ * X + C ⟨π * rexp 1, hpK⟩
  have hP : P ≠ 0 := by
    intro h0
    have : P.coeff 2 = 1 := by simp [P]
    rw [h0] at this; simp at this
  have hPe : aeval (rexp 1) P = 0 := by
    simp only [P, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
    change rexp 1 ^ 2 - (π + rexp 1) * rexp 1 + π * rexp 1 = 0
    ring
  have hK : IsAlgebraic K (rexp 1) := ⟨P, hP, hPe⟩
  have : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℝ
  exact hK.restrictScalars ℚ

/-- **π + e or π·e is irrational** (classical; unconditional). -/
theorem irrational_add_or_mul : Irrational (π + rexp 1) ∨ Irrational (π * rexp 1) := by
  rcases transcendental_add_or_mul with h | h
  · exact Or.inl h.irrational
  · exact Or.inr h.irrational

/-- At most one polynomial `f ∈ ℚ[X]`, up to an additive constant, can make `π + f(e)` rational.
In particular at most one rational `t` makes `π + t·e` rational, and at most one `n ≥ 1` makes `π + eⁿ` rational. -/
theorem unique_exceptional (f g : ℚ[X]) (hf : ¬ Irrational (π + aeval (rexp 1) f))
    (hg : ¬ Irrational (π + aeval (rexp 1) g)) : ∃ c : ℚ, f = g + C c := by
  rw [Irrational, not_not] at hf hg
  obtain ⟨r, hr⟩ := hf
  obtain ⟨s, hs⟩ := hg
  refine ⟨r - s, ?_⟩
  have h0 : aeval (rexp 1) (f - g - C (r - s)) = 0 := by
    simp only [map_sub, aeval_C, eq_ratCast]
    linarith
  have := (transcendental_iff.1 transcendental_exp_one) _ h0
  linear_combination this

end Hermite
#print axioms Hermite.transcendental_exp_one
#print axioms Hermite.irrational_add_or_mul
#print axioms Hermite.transcendental_add_or_mul
#print axioms Hermite.unique_exceptional
