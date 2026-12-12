/-
Round 15, direction "limit": replace non-vanishing by convergence to an irrational limit.
NONE of this proves `Irrational (π + e)`; every theorem is a reduction with an unproved hypothesis.

* L1  `irrational_of_tendsto_irrational`, `irrational_pi_add_e_of_limit_point`
* L2  `irrational_pi_add_e_of_forms_fixed_gap`, `irrational_pi_add_e_of_forms_minus_e`
* e   `factorial_mul_exp_one`, `exp_one_measure`, `exp_one_measure'`, `irrational_exp_one`
* L3  `irrational_pi_add_e_of_measure`, `irrational_pi_add_e_of_forms_factorial`,
      `irrational_pi_add_e_of_forms_bounded_gap`
* L4  `irrational_pi_add_e_of_dual`, `irrational_pi_add_e_of_primal`
-/
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds

open Real Filter Topology

namespace R15

/-! ### L1 -/

/-- L1. `ℤθ + ℤ` is discrete when `θ` is rational, so it has no irrational limit point. -/
theorem irrational_of_tendsto_irrational {ι : Type*} {l : Filter ι} [l.NeBot] (θ ξ : ℝ)
    (Y Z : ι → ℤ) (h : Tendsto (fun k => (Y k : ℝ) * θ + Z k) l (𝓝 ξ)) (hξ : Irrational ξ) :
    Irrational θ := by
  rintro ⟨r, rfl⟩
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hr : (r.den : ℝ) * (r : ℝ) = r.num := by
    rw [Rat.cast_def]; field_simp
  have hint : ∀ n, (r.den : ℝ) * ((Y n : ℝ) * (r : ℝ) + Z n) =
      ((Y n * r.num + r.den * Z n : ℤ) : ℝ) := by
    intro n; push_cast; linear_combination (Y n : ℝ) * hr
  have hlim : Tendsto (fun n => ((Y n * r.num + r.den * Z n : ℤ) : ℝ)) l
      (𝓝 ((r.den : ℝ) * ξ)) := (h.const_mul (r.den : ℝ)).congr fun n => hint n
  have hcl : IsClosed (Set.range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  obtain ⟨k, hk⟩ := hcl.mem_of_tendsto hlim (Eventually.of_forall fun n => Set.mem_range_self _)
  apply hξ
  refine ⟨(k : ℚ) / r.den, ?_⟩
  push_cast
  rw [hk]; field_simp

/-- L1 for the target. No sign or non-vanishing hypothesis: only convergence. -/
theorem irrational_pi_add_e_of_limit_point {ι : Type*} {l : Filter ι} [l.NeBot] (ξ : ℝ)
    (Y Z : ι → ℤ) (h : Tendsto (fun k => (Y k : ℝ) * (π + rexp 1) + Z k) l (𝓝 ξ))
    (hξ : Irrational ξ) : Irrational (π + rexp 1) :=
  irrational_of_tendsto_irrational _ ξ Y Z h hξ

/-! ### L2 -/

/-- L2. Linear forms `X e + Y π + Z → 0` with `X - Y = d` fixed and nonzero. -/
theorem irrational_pi_add_e_of_forms_fixed_gap {ι : Type*} {l : Filter ι} [l.NeBot] (d : ℤ)
    (hd : d ≠ 0) (X Y Z : ι → ℤ) (hXY : ∀ k, X k - Y k = d)
    (h : Tendsto (fun k => (X k : ℝ) * rexp 1 + Y k * π + Z k) l (𝓝 0)) :
    Irrational (π + rexp 1) := by
  have hlim : Tendsto (fun k => (X k : ℝ) * (π + rexp 1) + Z k) l (𝓝 ((d : ℝ) * π)) := by
    have := h.const_add ((d : ℝ) * π)
    rw [add_zero] at this
    refine this.congr fun k => ?_
    have hd' : (d : ℝ) = X k - Y k := by rw [← hXY k]; push_cast; ring
    rw [hd']; ring
  exact irrational_of_tendsto_irrational _ _ X Z hlim (irrational_pi.intCast_mul hd)

/-- L2, the special case in the brief: `(Y+1) e + Y π + Z → 0`. -/
theorem irrational_pi_add_e_of_forms_minus_e {ι : Type*} {l : Filter ι} [l.NeBot] (Y Z : ι → ℤ)
    (h : Tendsto (fun k => ((Y k : ℝ) + 1) * rexp 1 + Y k * π + Z k) l (𝓝 0)) :
    Irrational (π + rexp 1) := by
  refine irrational_pi_add_e_of_forms_fixed_gap (l := l) 1 one_ne_zero (fun k => Y k + 1) Y Z
    (fun k => by ring) ?_
  refine h.congr fun k => ?_
  push_cast; ring

/-! ### An effective (factorial) irrationality measure for `e` -/

/-- `N!·e = A + r` with `A` an integer and `1/(N+1) ≤ r ≤ (N+2)/(N+1)²`. -/
theorem factorial_mul_exp_one (N : ℕ) :
    ∃ A : ℤ, 1 / ((N : ℝ) + 1) ≤ (N.factorial : ℝ) * rexp 1 - A ∧
      (N.factorial : ℝ) * rexp 1 - A ≤ (N + 2) / ((N + 1) * (N + 1)) := by
  have hb := Real.exp_bound (x := 1) (by simp) (n := N + 1) (by omega)
  simp only [one_pow, abs_one, one_mul] at hb
  have hl := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one (N + 2)
  simp only [one_pow] at hl
  refine ⟨((∑ k ∈ Finset.range (N + 1), N.factorial / k.factorial : ℕ) : ℤ), ?_, ?_⟩
  all_goals
    have hsum : (((∑ k ∈ Finset.range (N + 1), N.factorial / k.factorial : ℕ) : ℤ) : ℝ) =
        (N.factorial : ℝ) * ∑ k ∈ Finset.range (N + 1), 1 / (k.factorial : ℝ) := by
      rw [Int.cast_natCast, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ N := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
      rw [Nat.cast_div (Nat.factorial_dvd_factorial hk') (by positivity)]
      field_simp
    rw [hsum, ← mul_sub]
  · rw [Finset.sum_range_succ] at hl
    have h1 : (1 : ℝ) / ((N + 1).factorial : ℝ) ≤
        rexp 1 - ∑ k ∈ Finset.range (N + 1), 1 / (k.factorial : ℝ) := by linarith
    calc 1 / ((N : ℝ) + 1) = (N.factorial : ℝ) * (1 / ((N + 1).factorial : ℝ)) := by
          rw [Nat.factorial_succ]; push_cast; field_simp
      _ ≤ _ := by gcongr
  · have h2 := (abs_le.mp hb).2
    calc (N.factorial : ℝ) * (rexp 1 - ∑ k ∈ Finset.range (N + 1), 1 / (k.factorial : ℝ))
        ≤ (N.factorial : ℝ) * (((N + 1).succ : ℝ) / ((N + 1).factorial * (N + 1 : ℕ))) := by
          gcongr
      _ = (N + 2) / ((N + 1) * (N + 1)) := by
          rw [Nat.factorial_succ]; push_cast; field_simp; ring

/-- Effective measure from the series: for `N ≥ 2`, `|N e - M| ≥ 1/((N+1)·(N-1)!)`. -/
theorem exp_one_measure (N : ℕ) (hN : 2 ≤ N) (M : ℤ) :
    1 / (((N : ℝ) + 1) * ((N - 1).factorial : ℝ)) ≤ |(N : ℝ) * rexp 1 - M| := by
  obtain ⟨A, hlo, hhi⟩ := factorial_mul_exp_one N
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hfpos : (0 : ℝ) < ((N - 1).factorial : ℝ) := by positivity
  have hfac : (N.factorial : ℝ) = N * ((N - 1).factorial : ℝ) := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp [Nat.factorial_succ]
  -- (N-1)!·(N e − M) = r + K with K an integer
  have hkey : ((N - 1).factorial : ℝ) * ((N : ℝ) * rexp 1 - M) =
      ((N.factorial : ℝ) * rexp 1 - A) + ((A - (N - 1).factorial * M : ℤ) : ℝ) := by
    push_cast; rw [hfac]; ring
  have hup : (N.factorial : ℝ) * rexp 1 - A ≤ 1 - 1 / ((N : ℝ) + 1) := by
    refine hhi.trans ?_
    have hE : (1 - 1 / ((N : ℝ) + 1)) * (((N : ℝ) + 1) * ((N : ℝ) + 1)) =
        ((N : ℝ) + 1) * ((N : ℝ) + 1) - ((N : ℝ) + 1) := by field_simp
    rw [div_le_iff₀ (by positivity), hE]
    nlinarith
  have hmain : 1 / ((N : ℝ) + 1) ≤ |((N - 1).factorial : ℝ) * ((N : ℝ) * rexp 1 - M)| := by
    rw [hkey]
    rcases le_or_gt 0 (A - (N - 1).factorial * M : ℤ) with hK | hK
    · have : (0 : ℝ) ≤ ((A - (N - 1).factorial * M : ℤ) : ℝ) := by exact_mod_cast hK
      exact le_trans (by linarith) (le_abs_self _)
    · have : ((A - (N - 1).factorial * M : ℤ) : ℝ) ≤ -1 := by
        exact_mod_cast Int.le_sub_one_of_lt hK
      exact le_trans (by linarith) (neg_le_abs _)
  rw [abs_mul, abs_of_pos hfpos] at hmain
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hmain
  nlinarith [abs_nonneg ((N : ℝ) * rexp 1 - M)]

/-- Uniform form valid for all `N ≥ 1`: `|N e - M| ≥ 1/((N+3)·N!)`. -/
theorem exp_one_measure' (N : ℕ) (hN : 0 < N) (M : ℤ) :
    1 / (((N : ℝ) + 3) * (N.factorial : ℝ)) ≤ |(N : ℝ) * rexp 1 - M| := by
  rcases Nat.lt_or_ge N 2 with h1 | h2
  · obtain rfl : N = 1 := by omega
    have h1 := Real.exp_one_gt_d9
    have h2 := Real.exp_one_lt_d9
    norm_num
    rcases le_or_gt M 2 with hM | hM
    · have : (M : ℝ) ≤ 2 := by exact_mod_cast hM
      exact le_trans (by linarith) (le_abs_self _)
    · have : (3 : ℝ) ≤ M := by exact_mod_cast hM
      exact le_trans (by linarith) (neg_le_abs _)
  · refine le_trans ?_ (exp_one_measure N h2 M)
    have hfac : (N.factorial : ℝ) = N * ((N - 1).factorial : ℝ) := by
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      simp [Nat.factorial_succ]
    have hfpos : (0 : ℝ) < ((N - 1).factorial : ℝ) := by positivity
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast h2
    rw [hfac]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith

/-- `e` is irrational (Mathlib has no such statement at this revision). -/
theorem irrational_exp_one : Irrational (rexp 1) := by
  rintro ⟨r, hr⟩
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have h := exp_one_measure' r.den r.pos r.num
  have h0 : (r.den : ℝ) * rexp 1 - r.num = 0 := by
    rw [← hr, Rat.cast_def]; field_simp; ring
  rw [h0, abs_zero] at h
  have : (0 : ℝ) < 1 / (((r.den : ℝ) + 3) * (r.den.factorial : ℝ)) := by positivity
  linarith

/-! ### L3 -/

/-- L3. Let `μ` be any irrationality measure for `e` (`μ N ≤ ‖N e‖` for `N ≥ 1`). If for every
candidate denominator `b` there is a form `Λ = X e + Y π + Z` with `X ≠ Y` and
`b·|Λ| < μ (b·|X−Y|)`, then `π + e` is irrational. `Λ = 0` is allowed. -/
theorem irrational_pi_add_e_of_measure (μ : ℕ → ℝ)
    (hμ : ∀ N : ℕ, 0 < N → ∀ M : ℤ, μ N ≤ |(N : ℝ) * rexp 1 - M|)
    (h : ∀ b : ℕ, 0 < b → ∃ X Y Z : ℤ, X ≠ Y ∧
      (b : ℝ) * |(X : ℝ) * rexp 1 + Y * π + Z| < μ (b * (X - Y).natAbs)) :
    Irrational (π + rexp 1) := by
  rintro ⟨r, hr⟩
  obtain ⟨X, Y, Z, hXY, hlt⟩ := h r.den r.pos
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hbpos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hθ : (r.den : ℝ) * (π + rexp 1) = r.num := by
    rw [← hr, Rat.cast_def]; field_simp
  have hD : 0 < r.den * (X - Y).natAbs :=
    Nat.mul_pos r.pos (Int.natAbs_pos.mpr (sub_ne_zero.mpr hXY))
  -- b·Λ = b(X−Y)·e + (Y·num + b·Z)
  have hkey : (r.den : ℝ) * ((X : ℝ) * rexp 1 + Y * π + Z) =
      ((r.den : ℝ) * ((X : ℝ) - Y)) * rexp 1 + ((Y * r.num + r.den * Z : ℤ) : ℝ) := by
    push_cast; linear_combination (Y : ℝ) * hθ
  have habs : ((r.den * (X - Y).natAbs : ℕ) : ℝ) = (r.den : ℝ) * |(X : ℝ) - Y| := by
    push_cast
    rw [Nat.cast_natAbs]; push_cast; rfl
  have hge : μ (r.den * (X - Y).natAbs) ≤ (r.den : ℝ) * |(X : ℝ) * rexp 1 + Y * π + Z| := by
    have hmul : (r.den : ℝ) * |(X : ℝ) * rexp 1 + Y * π + Z| =
        |(r.den : ℝ) * ((X : ℝ) * rexp 1 + Y * π + Z)| := by
      rw [abs_mul, abs_of_pos hbpos]
    rw [hmul, hkey]
    rcases le_total 0 ((X : ℝ) - Y) with hs | hs
    · have := hμ _ hD (-(Y * r.num + r.den * Z))
      rw [habs, abs_of_nonneg hs] at this
      refine this.trans (le_of_eq ?_)
      push_cast; congr 1; ring
    · have := hμ _ hD (Y * r.num + r.den * Z)
      rw [habs, abs_of_nonpos hs] at this
      refine this.trans (le_of_eq ?_)
      rw [← abs_neg]; push_cast; congr 1; ring
  linarith

/-- L3 with the proved factorial measure: it suffices that for every `b ≥ 1` some form with
`X ≠ Y`, `D = b·|X−Y|`, has `b·|Λ| < 1/((D+3)·D!)`. -/
theorem irrational_pi_add_e_of_forms_factorial
    (h : ∀ b : ℕ, 0 < b → ∃ X Y Z : ℤ, X ≠ Y ∧
      (b : ℝ) * |(X : ℝ) * rexp 1 + Y * π + Z| <
        1 / ((((b * (X - Y).natAbs : ℕ) : ℝ) + 3) * ((b * (X - Y).natAbs).factorial : ℝ))) :
    Irrational (π + rexp 1) :=
  irrational_pi_add_e_of_measure (fun N => 1 / (((N : ℝ) + 3) * (N.factorial : ℝ)))
    exp_one_measure' h

/-- L2 with a bounded (not fixed) gap: forms `X e + Y π + Z → 0` with `0 < |X − Y| ≤ D`. -/
theorem irrational_pi_add_e_of_forms_bounded_gap (D : ℕ) (X Y Z : ℕ → ℤ)
    (hne : ∀ k, X k ≠ Y k) (hD : ∀ k, (X k - Y k).natAbs ≤ D)
    (h : Tendsto (fun k => (X k : ℝ) * rexp 1 + Y k * π + Z k) atTop (𝓝 0)) :
    Irrational (π + rexp 1) := by
  refine irrational_pi_add_e_of_forms_factorial fun b hb => ?_
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  set c : ℝ := 1 / ((((b * D : ℕ) : ℝ) + 3) * ((b * D).factorial : ℝ)) with hc
  have hcpos : 0 < c := by positivity
  have hev : ∀ᶠ k in atTop, |(X k : ℝ) * rexp 1 + Y k * π + Z k| < c / b := by
    have := (tendsto_order.mp h.abs).2 (c / b)
    simp only [abs_zero] at this
    exact this (by positivity)
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨X k, Y k, Z k, hne k, ?_⟩
  have hle : b * (X k - Y k).natAbs ≤ b * D := Nat.mul_le_mul_left b (hD k)
  calc (b : ℝ) * |(X k : ℝ) * rexp 1 + Y k * π + Z k| < b * (c / b) := by gcongr
    _ = c := by field_simp
    _ ≤ _ := by
        rw [hc]
        apply one_div_le_one_div_of_le (by positivity)
        have h1 : ((b * (X k - Y k).natAbs : ℕ) : ℝ) ≤ ((b * D : ℕ) : ℝ) := by exact_mod_cast hle
        have h2 : ((b * (X k - Y k).natAbs).factorial : ℝ) ≤ ((b * D).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le hle
        gcongr

/-! ### L4, dual form -/

/-- L4 (dual). `N π − M = ε` is the π-approximation; under `θ = a/b`, `b N e` is within `b|ε|` of an
integer. So it suffices that for every `b` some π-approximation has `‖b N e‖ > b·|N π − M|`. -/
theorem irrational_pi_add_e_of_dual
    (h : ∀ b : ℕ, 0 < b → ∃ N M : ℤ, ∀ K : ℤ,
      (b : ℝ) * |(N : ℝ) * π - M| < |(b : ℝ) * N * rexp 1 - K|) :
    Irrational (π + rexp 1) := by
  rintro ⟨r, hr⟩
  obtain ⟨N, M, hK⟩ := h r.den r.pos
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hbpos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hθ : (r.den : ℝ) * (π + rexp 1) = r.num := by
    rw [← hr, Rat.cast_def]; field_simp
  have := hK (N * r.num - r.den * M)
  have hkey : (r.den : ℝ) * N * rexp 1 - ((N * r.num - r.den * M : ℤ) : ℝ) =
      -((r.den : ℝ) * ((N : ℝ) * π - M)) := by
    push_cast; linear_combination (N : ℝ) * hθ
  rw [hkey, abs_neg, abs_mul, abs_of_pos hbpos] at this
  exact lt_irrefl _ this

/-- L4 (primal), the mirror image: `N e − M` is the e-approximation (e.g. `N = n!`); it suffices that
for every `b` some e-approximation has `‖b N π‖ > b·|N e − M|`. -/
theorem irrational_pi_add_e_of_primal
    (h : ∀ b : ℕ, 0 < b → ∃ N M : ℤ, ∀ K : ℤ,
      (b : ℝ) * |(N : ℝ) * rexp 1 - M| < |(b : ℝ) * N * π - K|) :
    Irrational (π + rexp 1) := by
  rintro ⟨r, hr⟩
  obtain ⟨N, M, hK⟩ := h r.den r.pos
  have hbpos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hθ : (r.den : ℝ) * (π + rexp 1) = r.num := by
    rw [← hr, Rat.cast_def]; field_simp
  have := hK (N * r.num - r.den * M)
  have hkey : (r.den : ℝ) * N * π - ((N * r.num - r.den * M : ℤ) : ℝ) =
      -((r.den : ℝ) * ((N : ℝ) * rexp 1 - M)) := by
    push_cast; linear_combination (N : ℝ) * hθ
  rw [hkey, abs_neg, abs_mul, abs_of_pos hbpos] at this
  exact lt_irrefl _ this

end R15

#print axioms R15.irrational_pi_add_e_of_limit_point
#print axioms R15.irrational_pi_add_e_of_forms_fixed_gap
#print axioms R15.irrational_pi_add_e_of_forms_minus_e
#print axioms R15.exp_one_measure
#print axioms R15.exp_one_measure'
#print axioms R15.irrational_exp_one
#print axioms R15.irrational_pi_add_e_of_measure
#print axioms R15.irrational_pi_add_e_of_forms_factorial
#print axioms R15.irrational_pi_add_e_of_forms_bounded_gap
#print axioms R15.irrational_pi_add_e_of_dual
#print axioms R15.irrational_pi_add_e_of_primal
