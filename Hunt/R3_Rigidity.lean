import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds

open Real intervalIntegral

noncomputable def J (m : ℕ) : ℝ := ∫ t in (0:ℝ)..1, (t * (1 - t)) ^ m * rexp t

lemma G_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t => rexp t * (t * (1 - t)) ^ (m + 1) * ((m + 2) - (2 * m + 5) * t + t ^ 2))
      (((m:ℝ) + 1) * (m + 2) * ((x * (1 - x)) ^ m * rexp x)
      - (4 * m + 6) * (m + 2) * ((x * (1 - x)) ^ (m + 1) * rexp x)
      - (x * (1 - x)) ^ (m + 2) * rexp x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 * (1 - x) + x * (0 - 1)) x :=
    (hasDerivAt_id' x).mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x))
  have h2 : HasDerivAt (fun t : ℝ => (t * (1 - t)) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (x * (1 - x)) ^ m * (1 * (1 - x) + x * (0 - 1))) x := by
    have := h1.fun_pow (m + 1)
    rwa [Nat.add_sub_cancel] at this
  have h3 : HasDerivAt (fun t : ℝ => ((m:ℝ) + 2) - (2 * m + 5) * t + t ^ 2)
      (0 - (2 * m + 5) * 1 + 2 * x) x := by
    have := ((hasDerivAt_const x ((m:ℝ) + 2)).fun_sub ((hasDerivAt_id' x).const_mul ((2:ℝ) * m + 5))).fun_add
        (hasDerivAt_pow 2 x)
    refine this.congr_deriv ?_
    simp
  have h4 := ((Real.hasDerivAt_exp x).fun_mul h2).fun_mul h3
  refine h4.congr_deriv ?_
  have hp1 : (x * (1 - x)) ^ (m + 1) = (x * (1 - x)) ^ m * (x * (1 - x)) := pow_succ _ _
  have hp2 : (x * (1 - x)) ^ (m + 2) = (x * (1 - x)) ^ m * (x * (1 - x)) ^ 2 := pow_add _ _ _
  rw [hp1, hp2]
  generalize (x * (1 - x)) ^ m = U
  push_cast
  ring

lemma J_rec (m : ℕ) :
    J (m + 2) = ((m:ℝ) + 1) * (m + 2) * J m - (4 * m + 6) * (m + 2) * J (m + 1) := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun t => rexp t * (t * (1 - t)) ^ (m + 1) * ((m + 2) - (2 * m + 5) * t + t ^ 2))
      (((m:ℝ) + 1) * (m + 2) * ((x * (1 - x)) ^ m * rexp x)
      - (4 * m + 6) * (m + 2) * ((x * (1 - x)) ^ (m + 1) * rexp x)
      - (x * (1 - x)) ^ (m + 2) * rexp x) x := fun x _ => G_deriv m x
  have hint : IntervalIntegrable (fun x : ℝ => ((m:ℝ) + 1) * (m + 2) * ((x * (1 - x)) ^ m * rexp x)
      - (4 * m + 6) * (m + 2) * ((x * (1 - x)) ^ (m + 1) * rexp x)
      - (x * (1 - x)) ^ (m + 2) * rexp x) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hFTC := integral_eq_sub_of_hasDerivAt hd hint
  simp only [sub_self, mul_zero, zero_mul, zero_pow (Nat.succ_ne_zero m), sub_zero] at hFTC
  have i0 : IntervalIntegrable (fun t : ℝ => (t * (1 - t)) ^ m * rexp t) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => (t * (1 - t)) ^ m * rexp t)).intervalIntegrable 0 1
  have i1 : IntervalIntegrable (fun t : ℝ => (t * (1 - t)) ^ (m+1) * rexp t) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => (t * (1 - t)) ^ (m+1) * rexp t)).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun t : ℝ => (t * (1 - t)) ^ (m+2) * rexp t) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => (t * (1 - t)) ^ (m+2) * rexp t)).intervalIntegrable 0 1
  rw [integral_sub ((i0.const_mul _).sub (i1.const_mul _)) i2, integral_sub (i0.const_mul _) (i1.const_mul _),
    integral_const_mul, integral_const_mul] at hFTC
  simp only [J]
  linarith

lemma J_zero : J 0 = rexp 1 - 1 := by
  simp [J, integral_exp]

lemma J_one : J 1 = 3 - rexp 1 := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun t => rexp t * (-t ^ 2 + 3 * t - 3)) ((x * (1 - x)) ^ 1 * rexp x) x := by
    intro x _
    have h := (Real.hasDerivAt_exp x).mul
      (((hasDerivAt_pow 2 x).neg.add ((hasDerivAt_id' x).const_mul (3:ℝ))).sub (hasDerivAt_const x (3:ℝ)))
    refine (h.congr_deriv (by simp; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp)
  have hint : IntervalIntegrable (fun t : ℝ => (t * (1 - t)) ^ 1 * rexp t) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => (t * (1 - t)) ^ 1 * rexp t)).intervalIntegrable 0 1
  have := integral_eq_sub_of_hasDerivAt hd hint
  simp only [J]; rw [this]; simp; ring

lemma J_abs_le (m : ℕ) : |J m| ≤ 3 := by
  have h : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖(x * (1 - x)) ^ m * rexp x‖ ≤ 3 := by
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    obtain ⟨h0, h1⟩ := hx
    have hu0 : 0 ≤ x * (1 - x) := mul_nonneg h0.le (by linarith)
    have hu1 : x * (1 - x) ≤ 1 := by nlinarith
    have hp : (x * (1 - x)) ^ m ≤ 1 := pow_le_one₀ hu0 hu1
    have he : rexp x ≤ 3 := by
      have := Real.exp_one_lt_d9
      have : rexp x ≤ rexp 1 := Real.exp_le_exp.mpr h1
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu0 _) (Real.exp_pos x).le)]
    calc (x * (1 - x)) ^ m * rexp x ≤ 1 * 3 :=
          mul_le_mul hp he (Real.exp_pos x).le zero_le_one
      _ = 3 := by ring
  have := norm_integral_le_of_norm_le_const h
  simpa [J] using this

/-! ## The e-type denominators and numerators (Euler convergents of e at indices 3n-2, extended to n=0) -/

def Bs : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | (n + 2) => (4 * n + 6) * Bs (n + 1) + Bs n

def As : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | (n + 2) => (4 * n + 6) * As (n + 1) + As n

lemma Bs_succ_succ (n : ℕ) : Bs (n + 2) = (4 * n + 6) * Bs (n + 1) + Bs n := rfl
lemma As_succ_succ (n : ℕ) : As (n + 2) = (4 * n + 6) * As (n + 1) + As n := rfl

/-- Exact error formula: `B_n e - A_n = (-1)^n / n! * ∫₀¹ (t(1-t))^n e^t dt`. -/
theorem Bs_mul_exp_sub_As (n : ℕ) :
    (Bs n : ℝ) * rexp 1 - As n = (-1) ^ n * J n / n.factorial := by
  have key : ∀ n, ((Bs n : ℝ) * rexp 1 - As n = (-1) ^ n * J n / n.factorial) ∧
      ((Bs (n+1) : ℝ) * rexp 1 - As (n+1) = (-1) ^ (n+1) * J (n+1) / (n+1).factorial) := by
    intro n
    induction n with
    | zero => refine ⟨?_, ?_⟩ <;> simp [Bs, As, J_zero, J_one]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 by ring, Bs_succ_succ, As_succ_succ, J_rec]
      have h1 := ih.1
      have h2 := ih.2
      have hf1 : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hf2 : ((k + 2).factorial : ℝ) = (k + 2) * (k + 1) * k.factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hk : (k.factorial : ℝ) ≠ 0 := by positivity
      rw [hf1] at h2
      rw [hf2]
      push_cast
      have e1 : (Bs (k + 1) : ℝ) * rexp 1 - As (k + 1) = (-1) ^ (k + 1) * J (k + 1) / ((k + 1) * k.factorial) := h2
      have : ((4 * (k:ℝ) + 6) * Bs (k + 1) + Bs k) * rexp 1 - ((4 * k + 6) * As (k + 1) + As k)
          = (4 * k + 6) * ((Bs (k + 1) : ℝ) * rexp 1 - As (k + 1)) + ((Bs k : ℝ) * rexp 1 - As k) := by ring
      rw [this, e1, h1]
      field_simp
      ring
  exact (key n).1

theorem abs_Bs_mul_exp_sub_As_le (n : ℕ) :
    |(Bs n : ℝ) * rexp 1 - As n| ≤ 3 / n.factorial := by
  rw [Bs_mul_exp_sub_As, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast]
  exact div_le_div_of_nonneg_right (J_abs_le n) (by positivity)

/-- FORWARD IMPLICATION (proved): if `π + e = p/q`, then `q B_n π` is within `3q/n!` of the integer
`p B_n - q A_n` for every `n`. -/
theorem forward_rigidity (p q : ℤ) (hq : 0 < q) (h : π + rexp 1 = p / q) (n : ℕ) :
    |(q : ℝ) * Bs n * π - ((p * Bs n - q * As n : ℤ) : ℝ)| ≤ 3 * q / n.factorial := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpi : π = p / q - rexp 1 := by linarith
  have : (q : ℝ) * Bs n * π - ((p * Bs n - q * As n : ℤ) : ℝ) = -(q * ((Bs n : ℝ) * rexp 1 - As n)) := by
    rw [hpi]; push_cast; field_simp; ring
  rw [this, abs_neg, abs_mul, abs_of_pos (by exact_mod_cast hq : (0:ℝ) < q),
    show 3 * (q:ℝ) / n.factorial = q * (3 / n.factorial) by ring]
  exact mul_le_mul_of_nonneg_left (abs_Bs_mul_exp_sub_As_le n) (by exact_mod_cast hq.le : (0:ℝ) ≤ q)

open Filter Topology

lemma Bs_ge_one (n : ℕ) : 1 ≤ Bs n := by
  have : ∀ n, 1 ≤ Bs n ∧ 1 ≤ Bs (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [Bs], by simp [Bs]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 by ring, Bs_succ_succ]
      have : (0:ℤ) ≤ 4 * k + 6 := by positivity
      nlinarith [ih.1, ih.2]
  exact (this n).1

lemma det_AB (n : ℕ) : As (n+1) * Bs n - As n * Bs (n+1) = 2 * (-1) ^ n := by
  induction n with
  | zero => simp [As, Bs]
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 by ring, As_succ_succ, Bs_succ_succ, pow_succ]
    linear_combination (-1:ℤ) * ih

/-- CONVERSE RIGIDITY (proved, unconditional): if `‖B_n x‖ = o(1/n)` along integers `N n`, then
`2x ∈ ℤ e + ℤ`. So the rationality consequence `‖q B_n π‖ ≤ 3q/n!` is *equivalent* (up to the
factor 2 and the choice of q) to `π ∈ ℚ + ℚ e`; no extra rigidity is available from it. -/
theorem rigidity_converse (x : ℝ) (N : ℕ → ℤ)
    (h : Tendsto (fun n : ℕ => (n:ℝ) * ((Bs n : ℝ) * x - N n)) atTop (𝓝 0)) :
    ∃ P Q : ℤ, 2 * x = P * rexp 1 - Q := by
  set ε : ℕ → ℝ := fun n => (Bs n : ℝ) * x - N n with hε
  obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.mp h (1/20) (by norm_num)
  have hb : ∀ k, n0 + 1 ≤ k → (k:ℝ) * |ε k| < 1/20 := by
    intro k hk
    have := hn0 k (by omega)
    rw [Real.dist_eq, sub_zero, abs_mul, Nat.abs_cast] at this
    exact this
  have hb' : ∀ k, n0 + 1 ≤ k → |ε k| < 1/20 := by
    intro k hk
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have := hb k hk
    nlinarith [abs_nonneg (ε k)]
  have hrec : ∀ n, n0 + 1 ≤ n → N (n+2) = (4 * n + 6) * N (n+1) + N n := by
    intro n hn
    have hDr : ((N (n+2) - (4 * n + 6) * N (n+1) - N n : ℤ) : ℝ)
        = -(ε (n+2) - (4 * n + 6) * ε (n+1) - ε n) := by
      simp only [ε, Bs_succ_succ]; push_cast; ring
    have e1 := hb' (n+2) (by omega)
    have e2 := hb (n+1) (by omega)
    have e3 := hb' n hn
    have t1 : |(4 * (n:ℝ) + 6) * ε (n+1)| ≤ 6 * (((n+1 : ℕ) : ℝ) * |ε (n+1)|) := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 * n + 6)]; push_cast
      nlinarith [abs_nonneg (ε (n+1)), (by positivity : (0:ℝ) ≤ n)]
    have habs : |((N (n+2) - (4 * n + 6) * N (n+1) - N n : ℤ) : ℝ)| < 1 := by
      rw [hDr, abs_neg, abs_lt]
      have a1 := le_abs_self (ε (n+2)); have a2 := neg_abs_le (ε (n+2))
      have b1 := le_abs_self ((4 * (n:ℝ) + 6) * ε (n+1)); have b2 := neg_abs_le ((4 * (n:ℝ) + 6) * ε (n+1))
      have c1 := le_abs_self (ε n); have c2 := neg_abs_le (ε n)
      constructor <;> linarith
    have hz : |(N (n+2) - (4 * n + 6) * N (n+1) - N n : ℤ)| < 1 := by exact_mod_cast habs
    have := abs_lt.mp hz
    omega
  set n1 := n0 + 1 with hn1
  set s : ℤ := (-1) ^ n1 with hs
  have hs2 : s ^ 2 = 1 := by rw [hs, ← pow_mul, mul_comm, pow_mul]; norm_num
  set P : ℤ := s * (N (n1+1) * Bs n1 - N n1 * Bs (n1+1)) with hP
  set Q : ℤ := s * (N (n1+1) * As n1 - N n1 * As (n1+1)) with hQ
  have hd := det_AB n1
  rw [← hs] at hd
  have base0 : 2 * N n1 = As n1 * P - Bs n1 * Q := by
    have I : N n1 * (As (n1+1) * Bs n1 - As n1 * Bs (n1+1)) =
        As n1 * (N (n1+1) * Bs n1 - N n1 * Bs (n1+1)) - Bs n1 * (N (n1+1) * As n1 - N n1 * As (n1+1)) := by
      ring
    rw [hd] at I
    rw [hP, hQ]
    linear_combination s * I - 2 * N n1 * hs2
  have base1 : 2 * N (n1+1) = As (n1+1) * P - Bs (n1+1) * Q := by
    have I : N (n1+1) * (As (n1+1) * Bs n1 - As n1 * Bs (n1+1)) =
        As (n1+1) * (N (n1+1) * Bs n1 - N n1 * Bs (n1+1)) - Bs (n1+1) * (N (n1+1) * As n1 - N n1 * As (n1+1)) := by
      ring
    rw [hd] at I
    rw [hP, hQ]
    linear_combination s * I - 2 * N (n1+1) * hs2
  have hN : ∀ k, 2 * N (n1 + k) = As (n1 + k) * P - Bs (n1 + k) * Q ∧
      2 * N (n1 + k + 1) = As (n1 + k + 1) * P - Bs (n1 + k + 1) * Q := by
    intro k
    induction k with
    | zero => exact ⟨base0, base1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hr := hrec (n1 + k) (by omega)
      rw [show n1 + (k + 1) + 1 = n1 + k + 2 by ring, hr, As_succ_succ, Bs_succ_succ]
      linear_combination (4 * ((n1 + k : ℕ) : ℤ) + 6) * ih.2 + ih.1
  -- the constant c must vanish
  set c : ℝ := 2 * x - P * rexp 1 + Q with hc
  have hbound : ∀ m, n1 ≤ m → |c| ≤ 2 * |(m:ℝ) * ε m| + 3 * |(P:ℝ)| * (1 / (m:ℝ)) := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hNk : (2 * N (n1 + k) : ℝ) = As (n1 + k) * P - Bs (n1 + k) * Q := by
      exact_mod_cast (hN k).1
    set m := n1 + k with hmdef
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hB1 : (1:ℝ) ≤ Bs m := by exact_mod_cast Bs_ge_one m
    have key : (Bs m : ℝ) * c = 2 * ε m - P * ((Bs m : ℝ) * rexp 1 - As m) := by
      simp only [hc, ε]; linear_combination hNk
    have hE := abs_Bs_mul_exp_sub_As_le m
    have hfac : (3:ℝ) / m.factorial ≤ 3 * (1 / (m:ℝ)) := by
      rw [div_eq_mul_one_div]
      have : (m:ℝ) ≤ m.factorial := by exact_mod_cast Nat.self_le_factorial m
      have : 1 / (m.factorial:ℝ) ≤ 1 / (m:ℝ) := one_div_le_one_div_of_le (by linarith) this
      linarith
    have hεm : |ε m| ≤ |(m:ℝ) * ε m| := by
      rw [abs_mul, Nat.abs_cast]; nlinarith [abs_nonneg (ε m)]
    calc |c| ≤ (Bs m : ℝ) * |c| := by nlinarith [abs_nonneg c]
      _ = |(Bs m : ℝ) * c| := by rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < Bs m)]
      _ = |2 * ε m - P * ((Bs m : ℝ) * rexp 1 - As m)| := by rw [key]
      _ ≤ |2 * ε m| + |(P:ℝ) * ((Bs m : ℝ) * rexp 1 - As m)| := abs_sub _ _
      _ = 2 * |ε m| + |(P:ℝ)| * |(Bs m : ℝ) * rexp 1 - As m| := by rw [abs_mul, abs_mul]; norm_num
      _ ≤ 2 * |(m:ℝ) * ε m| + |(P:ℝ)| * (3 / m.factorial) := by
          gcongr
      _ ≤ 2 * |(m:ℝ) * ε m| + 3 * |(P:ℝ)| * (1 / (m:ℝ)) := by
          have := mul_le_mul_of_nonneg_left hfac (abs_nonneg (P:ℝ))
          linarith
  have hlim : Tendsto (fun m : ℕ => 2 * |(m:ℝ) * ε m| + 3 * |(P:ℝ)| * (1 / (m:ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => |(m:ℝ) * ε m|) atTop (𝓝 0) := by
      simpa using h.abs
    have h2 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using (h1.const_mul 2).add (h2.const_mul (3 * |(P:ℝ)|))
  have hc0 : |c| ≤ 0 := ge_of_tendsto hlim (eventually_atTop.mpr ⟨n1, hbound⟩)
  have : c = 0 := abs_nonpos_iff.mp hc0
  exact ⟨P, Q, by linarith⟩

lemma odd_AB (n : ℕ) : Odd (As n) ∧ Odd (Bs n) := by
  have : ∀ n, (Odd (As n) ∧ Odd (Bs n)) ∧ (Odd (As (n+1)) ∧ Odd (Bs (n+1))) := by
    intro n
    induction n with
    | zero => exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 by ring, As_succ_succ, Bs_succ_succ]
      have ev : Even (4 * (k:ℤ) + 6) := ⟨2 * k + 3, by ring⟩
      exact ⟨(ev.mul_right _).add_odd ih.1.1, (ev.mul_right _).add_odd ih.1.2⟩
  exact (this n).1

lemma tendsto_E : Tendsto (fun n : ℕ => (Bs n : ℝ) * rexp 1 - As n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_)
    (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 6)
  refine (abs_Bs_mul_exp_sub_As_le n).trans ?_
  have h1 : n + 1 ≤ 2 * n.factorial := by
    have := Nat.self_le_factorial n
    have := Nat.factorial_pos n
    omega
  have h1' : ((n:ℝ) + 1) ≤ 2 * n.factorial := by exact_mod_cast h1
  have hf : (0:ℝ) < n.factorial := by positivity
  have key : (3:ℝ) / n.factorial ≤ 6 / ((n:ℝ) + 1) := by
    rw [div_le_div_iff₀ hf (by positivity)]; nlinarith
  refine key.trans (le_of_eq ?_)
  field_simp

lemma sq_le_two_factorial (n : ℕ) : (n:ℝ) * n ≤ 2 * n.factorial := by
  rcases n with _ | k
  · simp
  · have h1 : k + 1 ≤ 2 * k.factorial := by
      have := Nat.self_le_factorial k
      have := Nat.factorial_pos k
      omega
    have : (k + 1) * (k + 1) ≤ 2 * (k + 1).factorial := by
      rw [Nat.factorial_succ]; nlinarith
    exact_mod_cast this

/-- EXACT CHARACTERISATION (proved): `‖B_n x‖ = o(1/n)` (witnessed by integers `N n`) iff
`x ∈ ℤ + ℤ·(e-1)/2`, i.e. `2x = P e - Q` with `P ≡ Q mod 2`. -/
theorem rigid_iff (x : ℝ) :
    (∃ N : ℕ → ℤ, Tendsto (fun n : ℕ => (n:ℝ) * ((Bs n : ℝ) * x - N n)) atTop (𝓝 0)) ↔
    (∃ P Q : ℤ, Even (P - Q) ∧ 2 * x = P * rexp 1 - Q) := by
  constructor
  · rintro ⟨N, hN⟩
    obtain ⟨P, Q, hPQ⟩ := rigidity_converse x N hN
    refine ⟨P, Q, ?_, hPQ⟩
    -- parity: 2 N_n = P A_n - Q B_n eventually forces P ≡ Q (mod 2); argue via the limit again
    by_contra hodd
    have hodd' : Odd (P - Q) := Int.not_even_iff_odd.mp hodd
    -- for every n, P A_n - Q B_n is odd, so |B_n x - N_n - P(B_n e - A_n)/2| ≥ 1/2
    have hlow : ∀ n, (1:ℝ) / 2 ≤ |(Bs n : ℝ) * x - N n - P * ((Bs n : ℝ) * rexp 1 - As n) / 2| := by
      intro n
      have hodd2 : Odd (P * As n - Q * Bs n) := by
        obtain ⟨hA, hB⟩ := odd_AB n
        have : P * As n - Q * Bs n = (P - Q) * As n + Q * (As n - Bs n) := by ring
        rw [this]
        exact (hodd'.mul hA).add_even ((hA.sub_odd hB).mul_left Q)
      have e1 : (Bs n : ℝ) * x - N n - P * ((Bs n : ℝ) * rexp 1 - As n) / 2
          = (((P * As n - Q * Bs n) - 2 * N n : ℤ) : ℝ) / 2 := by
        push_cast
        linear_combination (Bs n : ℝ) / 2 * hPQ
      rw [e1, abs_div, abs_two]
      have hne : (P * As n - Q * Bs n) - 2 * N n ≠ 0 := by
        intro h0
        have : Odd ((P * As n - Q * Bs n) - 2 * N n) := hodd2.sub_even (even_two_mul _)
        rw [h0] at this; exact absurd this (by decide)
      have : (1:ℝ) ≤ |(((P * As n - Q * Bs n) - 2 * N n : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
      linarith
    -- but the left side tends to 0
    have h1 : Tendsto (fun n : ℕ => (Bs n : ℝ) * x - N n) atTop (𝓝 0) := by
      have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      have := hN.mul hinv
      rw [zero_mul] at this
      refine this.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
      have : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp
    have h2 := tendsto_E
    have h3 : Tendsto (fun n : ℕ => (Bs n : ℝ) * x - N n - P * ((Bs n : ℝ) * rexp 1 - As n) / 2)
        atTop (𝓝 0) := by
      simpa using h1.sub ((h2.const_mul (P:ℝ)).div_const 2)
    obtain ⟨n, hn⟩ := (eventually_atTop.mp ((Metric.tendsto_nhds.mp h3) (1/2) (by norm_num)))
    have := hn n le_rfl
    rw [Real.dist_eq, sub_zero] at this
    linarith [hlow n]
  · rintro ⟨P, Q, hev, hPQ⟩
    have hev2 : ∀ n, Even (P * As n - Q * Bs n) := by
      intro n
      obtain ⟨hA, hB⟩ := odd_AB n
      have : P * As n - Q * Bs n = (P - Q) * As n + Q * (As n - Bs n) := by ring
      rw [this]
      exact (hev.mul_right _).add ((hA.sub_odd hB).mul_left Q)
    refine ⟨fun n => (P * As n - Q * Bs n) / 2, ?_⟩
    have hN2 : ∀ n, (2:ℝ) * (((P * As n - Q * Bs n) / 2 : ℤ) : ℝ) = P * As n - Q * Bs n := by
      intro n
      have := Int.two_mul_ediv_two_of_even (hev2 n)
      exact_mod_cast this
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 * |(P:ℝ)|) |>.congr' (by rfl) |>
        fun h => by simpa using h)
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have e1 : (n:ℝ) * ((Bs n : ℝ) * x - (((P * As n - Q * Bs n) / 2 : ℤ) : ℝ))
        = n * (P * ((Bs n : ℝ) * rexp 1 - As n)) / 2 := by
      linear_combination (n:ℝ) * (Bs n : ℝ) / 2 * hPQ - (n:ℝ) / 2 * hN2 n
    show |(n:ℝ) * ((Bs n : ℝ) * x - (((P * As n - Q * Bs n) / 2 : ℤ) : ℝ))| ≤ _
    rw [e1, abs_div, abs_two, abs_mul, abs_mul, Nat.abs_cast]
    have hE := abs_Bs_mul_exp_sub_As_le n
    have hsq := sq_le_two_factorial n
    have hf : (0:ℝ) < n.factorial := by positivity
    have hP0 := abs_nonneg (P:ℝ)
    have hE0 := abs_nonneg ((Bs n : ℝ) * rexp 1 - As n)
    -- n * |E| ≤ n * 3 / n! ≤ 6 / n
    have hnE : (n:ℝ) * |(Bs n : ℝ) * rexp 1 - As n| ≤ 6 * (1 / (n:ℝ)) := by
      have h1 : (n:ℝ) * |(Bs n : ℝ) * rexp 1 - As n| ≤ n * (3 / n.factorial) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      have h2 : (n:ℝ) * (3 / n.factorial) ≤ 6 * (1 / (n:ℝ)) := by
        rw [mul_div_assoc', div_le_iff₀ hf, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        nlinarith
      linarith
    have := mul_le_mul_of_nonneg_left hnE hP0
    nlinarith

/-- The route's hypothesis, packaged (category (c): its negation is *equivalent* to a ℚ-linear
relation between 1, e, π, see `rigid_pi_iff_dependent`). -/
theorem irrational_pi_add_e_of_no_rigid
    (h : ∀ q : ℕ, 0 < q → ¬ ∃ N : ℕ → ℤ,
      Tendsto (fun n : ℕ => (n:ℝ) * ((Bs n : ℝ) * (q * π) - N n)) atTop (𝓝 0)) :
    Irrational (π + rexp 1) := by
  rintro ⟨r, hr⟩
  apply h r.den r.pos
  apply (rigid_iff _).mpr
  refine ⟨-2 * r.den, -2 * r.num, ⟨r.num - r.den, by ring⟩, ?_⟩
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hxy : (r.den : ℝ) * (π + rexp 1) = r.num := by rw [← hr, Rat.cast_def]; field_simp
  push_cast
  linear_combination 2 * hxy

/-- The route is exactly as hard as ℚ-linear independence of 1, e, π (with π-coefficient ≠ 0):
some multiple `qπ` has `‖B_n qπ‖ = o(1/n)` iff `aπ = b e + c` for integers with `a ≠ 0`. -/
theorem rigid_pi_iff_dependent :
    (∃ q : ℕ, 0 < q ∧ ∃ N : ℕ → ℤ,
      Tendsto (fun n : ℕ => (n:ℝ) * ((Bs n : ℝ) * (q * π) - N n)) atTop (𝓝 0)) ↔
    (∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * π = b * rexp 1 + c) := by
  constructor
  · rintro ⟨q, hq, N, hN⟩
    obtain ⟨P, Q, -, hPQ⟩ := (rigid_iff _).mp ⟨N, hN⟩
    refine ⟨2 * q, P, -Q, by omega, ?_⟩
    push_cast; linear_combination hPQ
  · rintro ⟨a, b, c, ha, habc⟩
    -- reduce to a > 0
    obtain ⟨a', b', c', ha', habc'⟩ : ∃ a' b' c' : ℤ, 0 < a' ∧ (a' : ℝ) * π = b' * rexp 1 + c' := by
      rcases lt_or_gt_of_ne ha with hlt | hgt
      · exact ⟨-a, -b, -c, by omega, by push_cast; linear_combination -habc⟩
      · exact ⟨a, b, c, hgt, habc⟩
    refine ⟨a'.toNat, by omega, (rigid_iff _).mpr ⟨2 * b', -2 * c', ⟨b' + c', by ring⟩, ?_⟩⟩
    have : ((a'.toNat : ℕ) : ℝ) = (a' : ℝ) := by
      have : ((a'.toNat : ℕ) : ℤ) = a' := Int.toNat_of_nonneg ha'.le
      exact_mod_cast this
    rw [this]; push_cast; linear_combination 2 * habc'

#print axioms forward_rigidity
#print axioms rigid_iff
#print axioms irrational_pi_add_e_of_no_rigid
#print axioms rigid_pi_iff_dependent
