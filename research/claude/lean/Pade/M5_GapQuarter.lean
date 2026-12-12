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


/-! ## M5 (new): general "eventual recurrence ⇒ lattice" lemma -/

theorem lattice_of_rec (x : ℝ) (N : ℕ → ℤ) (n1 : ℕ)
    (hrec : ∀ n, n1 ≤ n → N (n+2) = (4 * n + 6) * N (n+1) + N n)
    (hε : Tendsto (fun n : ℕ => (Bs n : ℝ) * x - N n) atTop (𝓝 0)) :
    ∃ P Q : ℤ, 2 * x = P * rexp 1 - Q := by
  set ε : ℕ → ℝ := fun n => (Bs n : ℝ) * x - N n with hεdef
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
  set c : ℝ := 2 * x - P * rexp 1 + Q with hc
  have hbound : ∀ m, n1 ≤ m → |c| ≤ 2 * |ε m| + |(P:ℝ)| * |(Bs m : ℝ) * rexp 1 - As m| := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hNk : (2 * N (n1 + k) : ℝ) = As (n1 + k) * P - Bs (n1 + k) * Q := by
      exact_mod_cast (hN k).1
    set m := n1 + k with hmdef
    have hB1 : (1:ℝ) ≤ Bs m := by exact_mod_cast Bs_ge_one m
    have key : (Bs m : ℝ) * c = 2 * ε m - P * ((Bs m : ℝ) * rexp 1 - As m) := by
      simp only [hc, ε]; linear_combination hNk
    calc |c| ≤ (Bs m : ℝ) * |c| := by nlinarith [abs_nonneg c]
      _ = |(Bs m : ℝ) * c| := by rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < Bs m)]
      _ = |2 * ε m - P * ((Bs m : ℝ) * rexp 1 - As m)| := by rw [key]
      _ ≤ |2 * ε m| + |(P:ℝ) * ((Bs m : ℝ) * rexp 1 - As m)| := abs_sub _ _
      _ = 2 * |ε m| + |(P:ℝ)| * |(Bs m : ℝ) * rexp 1 - As m| := by rw [abs_mul, abs_mul]; norm_num
  have hlim : Tendsto (fun m : ℕ => 2 * |ε m| + |(P:ℝ)| * |(Bs m : ℝ) * rexp 1 - As m|)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => |ε m|) atTop (𝓝 0) := by simpa using hε.abs
    have h2 : Tendsto (fun m : ℕ => |(Bs m : ℝ) * rexp 1 - As m|) atTop (𝓝 0) := by
      simpa using tendsto_E.abs
    simpa using (h1.const_mul 2).add (h2.const_mul |(P:ℝ)|)
  have hc0 : |c| ≤ 0 := ge_of_tendsto hlim (eventually_atTop.mpr ⟨n1, hbound⟩)
  have : c = 0 := abs_nonpos_iff.mp hc0
  exact ⟨P, Q, by linarith⟩

/-! ## M5 (new): the sharp 1/4 gap.  For any real x and any integer sequence N:
if `n·|B_n x − N_n| ≤ c` for all large n with some `c < 1/4`, then `2x ∈ ℤe + ℤ`.
(R3 had the threshold 1/20 and needed o(1/n); 1/4 is optimal, see `xstar` below.) -/

theorem gap_quarter (x : ℝ) (N : ℕ → ℤ) (c : ℝ) (hc : c < 1/4) (n0 : ℕ)
    (h : ∀ n, n0 ≤ n → (n:ℝ) * |(Bs n : ℝ) * x - N n| ≤ c) :
    ∃ P Q : ℤ, 2 * x = P * rexp 1 - Q := by
  set ε : ℕ → ℝ := fun n => (Bs n : ℝ) * x - N n with hεdef
  have hc0 : 0 ≤ c := le_trans (by positivity) (h n0 le_rfl)
  obtain ⟨n2, hn2⟩ := exists_nat_gt (4 * c / (1 - 4 * c))
  have hpos : (0:ℝ) < 1 - 4 * c := by linarith
  have hn2' : 4 * c < (n2:ℝ) * (1 - 4 * c) := by
    rw [div_lt_iff₀ hpos] at hn2; linarith
  set n1 := n0 + n2 + 1 with hn1def
  have hrec : ∀ n, n1 ≤ n → N (n+2) = (4 * n + 6) * N (n+1) + N n := by
    intro n hn
    have hDr : ((N (n+2) - (4 * n + 6) * N (n+1) - N n : ℤ) : ℝ)
        = -(ε (n+2) - (4 * n + 6) * ε (n+1) - ε n) := by
      simp only [ε, Bs_succ_succ]; push_cast; ring
    have a := h (n+2) (by omega)
    have b := h (n+1) (by omega)
    have d := h n (by omega)
    push_cast at a b
    set A := |ε (n+2)| with hA
    set B := |ε (n+1)| with hB
    set D := |ε n| with hD
    have hA0 : 0 ≤ A := abs_nonneg _
    have hB0 : 0 ≤ B := abs_nonneg _
    have hD0 : 0 ≤ D := abs_nonneg _
    have hn : (n2:ℝ) + 1 ≤ n := by exact_mod_cast (by omega : n2 + 1 ≤ n)
    have hn0 : (0:ℝ) < n := by linarith [(Nat.cast_nonneg n2 : (0:ℝ) ≤ n2)]
    have hnA : (n:ℝ) * A ≤ c := by nlinarith
    have hnB : (n:ℝ) * B ≤ c := by nlinarith
    -- n * (A + (4n+6) B + D) ≤ 4 c n + 4 c < n
    have hmain : (n:ℝ) * (A + (4 * n + 6) * B + D) < n := by
      have e1 : (n:ℝ) * ((n + 1) * B) ≤ n * c := mul_le_mul_of_nonneg_left b hn0.le
      have e2 : (n:ℝ) * (1 - 4 * c) > 4 * c := by nlinarith
      nlinarith
    have hsum : A + (4 * n + 6) * B + D < 1 := by
      by_contra hcon; push Not at hcon; nlinarith
    have habs : |((N (n+2) - (4 * n + 6) * N (n+1) - N n : ℤ) : ℝ)| < 1 := by
      rw [hDr, abs_neg]
      calc |ε (n+2) - (4 * n + 6) * ε (n+1) - ε n|
          ≤ |ε (n+2)| + |(4 * (n:ℝ) + 6) * ε (n+1)| + |ε n| := by
            have := abs_sub (ε (n+2) - (4 * n + 6) * ε (n+1)) (ε n)
            have := abs_sub (ε (n+2)) ((4 * n + 6) * ε (n+1))
            linarith
        _ = A + (4 * n + 6) * B + D := by
            rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 * n + 6)]
        _ < 1 := hsum
    have hz : |(N (n+2) - (4 * n + 6) * N (n+1) - N n : ℤ)| < 1 := by exact_mod_cast habs
    have := abs_lt.mp hz
    omega
  refine lattice_of_rec x N n1 hrec ?_
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c |>.congr' (by rfl) |>
      fun h => by simpa using h)
  refine eventually_atTop.mpr ⟨n0 + 1, fun n hn => ?_⟩
  have hn1 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have := h n (by omega)
  show |(Bs n : ℝ) * x - N n| ≤ c * (n:ℝ)⁻¹
  rw [← one_div, mul_one_div, le_div_iff₀ hn1]; linarith [mul_comm (n:ℝ) |(Bs n : ℝ) * x - N n|]

/-! ## M5 (new): sharpness of 1/4, and an explicit x with `B_n x mod 1 → 0` but `1, e, x`
ℚ-linearly independent.  Built from the forced recurrence with residual `r_n ≡ 1`. -/

def ks : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | (n + 2) => (4 * n + 6) * ks (n + 1) + ks n + 1

lemma ks_succ_succ (n : ℕ) : ks (n + 2) = (4 * n + 6) * ks (n + 1) + ks n + 1 := rfl

def Ds (n : ℕ) : ℤ := ks (n+1) * Bs n - ks n * Bs (n+1)

lemma Ds_succ (n : ℕ) : Ds (n+1) = Bs (n+1) - Ds n := by
  simp only [Ds]; rw [ks_succ_succ, Bs_succ_succ]; ring

lemma Bs_mono (n : ℕ) : Bs n ≤ Bs (n+1) := by
  cases n with
  | zero => simp [Bs]
  | succ m =>
    rw [Bs_succ_succ]
    have := Bs_ge_one m; have := Bs_ge_one (m+1)
    have : (0:ℤ) ≤ 4 * m + 5 := by positivity
    nlinarith

lemma Bs_growth (m : ℕ) : (4 * (m:ℤ) + 6) * Bs (m+1) ≤ Bs (m+2) := by
  rw [Bs_succ_succ]; have := Bs_ge_one m; linarith

lemma Ds_bounds (n : ℕ) : 0 ≤ Ds n ∧ Ds n ≤ Bs n := by
  induction n with
  | zero => simp [Ds, ks, Bs]
  | succ k ih =>
    rw [Ds_succ]; have := Bs_mono k; constructor <;> linarith [ih.1, ih.2]

lemma Bs_shift_ge (n j : ℕ) : (2:ℝ) ^ j * Bs (n+1) ≤ Bs (n+1+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have g := Bs_growth (n + j)
    have g' : (4 * ((n + j : ℕ):ℝ) + 6) * Bs (n + j + 1) ≤ Bs (n + j + 2) := by exact_mod_cast g
    rw [show n + 1 + (j+1) = n + j + 2 by ring, pow_succ]
    rw [show n + 1 + j = n + j + 1 by ring] at ih
    have h1 : (1:ℝ) ≤ Bs (n + j + 1) := by exact_mod_cast Bs_ge_one _
    have : (0:ℝ) ≤ ((n + j : ℕ):ℝ) := by positivity
    nlinarith

noncomputable def us (n : ℕ) : ℝ := (ks n : ℝ) / Bs n

lemma us_step (n : ℕ) : us (n+1) - us n = (Ds n : ℝ) / ((Bs n : ℝ) * Bs (n+1)) := by
  have h0 : (0:ℝ) < Bs n := by exact_mod_cast (by linarith [Bs_ge_one n] : (0:ℤ) < Bs n)
  have h1 : (0:ℝ) < Bs (n+1) := by exact_mod_cast (by linarith [Bs_ge_one (n+1)] : (0:ℤ) < Bs (n+1))
  simp only [us, Ds]; push_cast; field_simp

lemma us_step_abs (n : ℕ) : |us (n+1) - us n| ≤ 1 / (Bs (n+1) : ℝ) := by
  have h0 : (0:ℝ) < Bs n := by exact_mod_cast (by linarith [Bs_ge_one n] : (0:ℤ) < Bs n)
  have h1 : (0:ℝ) < Bs (n+1) := by exact_mod_cast (by linarith [Bs_ge_one (n+1)] : (0:ℤ) < Bs (n+1))
  obtain ⟨d0, d1⟩ := Ds_bounds n
  have d0' : (0:ℝ) ≤ Ds n := by exact_mod_cast d0
  have d1' : (Ds n : ℝ) ≤ Bs n := by exact_mod_cast d1
  rw [us_step, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) h1]
  nlinarith

lemma us_cauchy_step (n : ℕ) : dist (us n) (us (n+1)) ≤ 1 * (1/2:ℝ) ^ n := by
  rw [dist_comm, Real.dist_eq]
  refine (us_step_abs n).trans ?_
  have := Bs_shift_ge 0 n
  simp only [zero_add, add_comm 1 n] at this
  have hB : (1:ℝ) ≤ Bs 1 := by exact_mod_cast Bs_ge_one 1
  have hp : (0:ℝ) < 2 ^ n := by positivity
  have hpos : (0:ℝ) < Bs (n+1) := by nlinarith
  rw [one_mul, one_div_pow, one_div_le_one_div hpos hp]
  nlinarith

theorem xstar_spec : ∃ x : ℝ,
    (∀ n : ℕ, 1 ≤ n → (n:ℝ) * |(Bs n : ℝ) * x - ks n| ≤ 1/4) ∧
    (∀ a b c : ℤ, a ≠ 0 → (a:ℝ) * x ≠ b * rexp 1 + c) := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2:ℝ) 1 (by norm_num) us_cauchy_step)
  -- tail bound: |x - us (n+1)| ≤ 2 / Bs (n+2)
  have tail : ∀ n : ℕ, |x - us (n+1)| ≤ 2 / (Bs (n+2) : ℝ) := by
    intro n
    have hB : (0:ℝ) < Bs (n+2) := by exact_mod_cast (by linarith [Bs_ge_one (n+2)] : (0:ℤ) < Bs (n+2))
    have hstep : ∀ j, dist (us (n+1+j)) (us (n+1+j+1)) ≤ (1 / (Bs (n+2) : ℝ)) * (1/2:ℝ) ^ j := by
      intro j
      rw [dist_comm, Real.dist_eq]
      refine (us_step_abs _).trans ?_
      have g := Bs_shift_ge (n+1) j
      rw [show n + 1 + 1 = n + 2 by ring] at g
      rw [show n + 1 + j + 1 = n + 1 + 1 + j by ring, show n + 1 + 1 = n + 2 by ring]
      have hp : (0:ℝ) < 2 ^ j := by positivity
      rw [one_div_pow, div_mul_div_comm, one_mul, one_div_le_one_div (by nlinarith) (by positivity)]
      linarith
    have hlim : Tendsto (fun j => us (n+1+j)) atTop (𝓝 x) :=
      (tendsto_add_atTop_iff_nat (n+1)).mpr hx |>.congr (fun j => by rw [add_comm])
    have := dist_le_of_le_geometric_of_tendsto₀ (1/2:ℝ) _ (by norm_num) hstep hlim
    rw [Real.dist_eq, abs_sub_comm, add_zero] at this
    refine this.trans (le_of_eq ?_)
    field_simp; norm_num
  have bound : ∀ n : ℕ, 1 ≤ n → (n:ℝ) * |(Bs n : ℝ) * x - ks n| ≤ 1/4 := by
    intro n hn
    have b0 : (0:ℝ) < Bs n := by exact_mod_cast (by linarith [Bs_ge_one n] : (0:ℤ) < Bs n)
    have b1 : (0:ℝ) < Bs (n+1) := by exact_mod_cast (by linarith [Bs_ge_one (n+1)] : (0:ℤ) < Bs (n+1))
    have b2 : (0:ℝ) < Bs (n+2) := by exact_mod_cast (by linarith [Bs_ge_one (n+2)] : (0:ℤ) < Bs (n+2))
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have g1 : (4 * ((m:ℕ):ℝ) + 6) * Bs (m+1) ≤ Bs (m+2) := by exact_mod_cast Bs_growth m
    have g2 : (4 * ((m+1:ℕ):ℝ) + 6) * Bs (m+2) ≤ Bs (m+1+2) := by exact_mod_cast Bs_growth (m+1)
    have hsplit : |x - us (m+1)| ≤ 1 / (Bs (m+2) : ℝ) + 2 / (Bs (m+1+2) : ℝ) := by
      have := us_step_abs (m+1)
      have := tail (m+1)
      calc |x - us (m+1)| ≤ |x - us (m+1+1)| + |us (m+1+1) - us (m+1)| := by
              have := abs_sub_le x (us (m+1+1)) (us (m+1)); linarith
        _ ≤ _ := by linarith
    have heq : (Bs (m+1) : ℝ) * x - ks (m+1) = Bs (m+1) * (x - us (m+1)) := by
      simp only [us]; field_simp
    rw [heq, abs_mul, abs_of_pos b0]
    set t := |x - us (m+1)|
    set B0 := (Bs (m+1) : ℝ); set B1 := (Bs (m+2) : ℝ); set B2 := (Bs (m+1+2) : ℝ)
    push_cast at g1 g2 ⊢
    have hm : (0:ℝ) ≤ m := by positivity
    -- (m+1) B0 (1/B1 + 2/B2) ≤ 1/4
    have k1 : ((m:ℝ) + 1) * B0 / B1 ≤ ((m:ℝ) + 1) / (4 * m + 6) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have k2 : ((m:ℝ) + 1) * B0 * 2 / B2 ≤ 2 * ((m:ℝ) + 1) / ((4 * m + 6) * (4 * m + 10)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (4 * (m:ℝ) + 6) * B0 * (4 * m + 10) ≤ B2 := by nlinarith
      nlinarith
    have k3 : ((m:ℝ) + 1) / (4 * m + 6) + 2 * ((m:ℝ) + 1) / ((4 * m + 6) * (4 * m + 10)) ≤ 1/4 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have : ((m:ℝ) + 1) * (B0 * t) ≤ ((m:ℝ) + 1) * B0 / B1 + ((m:ℝ) + 1) * B0 * 2 / B2 := by
      have := mul_le_mul_of_nonneg_left hsplit (by positivity : (0:ℝ) ≤ ((m:ℝ) + 1) * B0)
      calc ((m:ℝ) + 1) * (B0 * t) = ((m:ℝ) + 1) * B0 * t := by ring
        _ ≤ ((m:ℝ) + 1) * B0 * (1 / B1 + 2 / B2) := this
        _ = _ := by ring
    linarith
  refine ⟨x, bound, ?_⟩
  intro a b c ha habc
  -- M_n := a k_n - b A_n - c B_n → 0, so eventually 0; but it satisfies the forced recurrence with forcing a.
  set M : ℕ → ℤ := fun n => a * ks n - b * As n - c * Bs n with hM
  have hMreal : ∀ n, (M n : ℝ) = -(a:ℝ) * ((Bs n : ℝ) * x - ks n) + b * ((Bs n : ℝ) * rexp 1 - As n) := by
    intro n; simp only [hM]; push_cast; linear_combination (Bs n : ℝ) * habc
  have hεx : Tendsto (fun n : ℕ => (Bs n : ℝ) * x - ks n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/4) |>.congr' (by rfl) |>
        fun h => by simpa using h)
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hn1 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have := bound n hn
    show |(Bs n : ℝ) * x - ks n| ≤ 1/4 * (1 / (n:ℝ))
    rw [mul_one_div, le_div_iff₀ hn1]; linarith [mul_comm (n:ℝ) |(Bs n : ℝ) * x - ks n|]
  have hMlim : Tendsto (fun n => (M n : ℝ)) atTop (𝓝 0) := by
    have := (hεx.const_mul (-(a:ℝ))).add (tendsto_E.const_mul (b:ℝ))
    simp only [mul_zero, add_zero] at this
    exact this.congr (fun n => (hMreal n).symm)
  obtain ⟨n3, hn3⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hMlim) 1 (by norm_num))
  have hz : ∀ n, n3 ≤ n → M n = 0 := by
    intro n hn
    have := hn3 n hn
    rw [Real.dist_eq, sub_zero] at this
    have h' : |M n| < 1 := by exact_mod_cast this
    have := abs_lt.mp h'; omega
  have hrecM : M (n3+2) = (4 * n3 + 6) * M (n3+1) + M n3 + a := by
    simp only [hM]; rw [ks_succ_succ, As_succ_succ, Bs_succ_succ]; ring
  rw [hz n3 le_rfl, hz (n3+1) (by omega), hz (n3+2) (by omega)] at hrecM
  apply ha; linarith

/-- Corollary (sharpness): for x* the hypothesis of `gap_quarter` holds with c = 1/4 exactly,
yet x* ∉ ℚ + ℚ e.  So 1/4 cannot be raised, and "B_n x mod 1 has finitely many (even one)
accumulation point(s)" does NOT imply x ∈ ℚ + ℚe. -/
theorem quarter_sharp : ∃ x : ℝ, ∃ N : ℕ → ℤ,
    (∀ n : ℕ, 1 ≤ n → (n:ℝ) * |(Bs n : ℝ) * x - N n| ≤ 1/4) ∧
    ¬ ∃ P Q : ℤ, 2 * x = P * rexp 1 - Q := by
  obtain ⟨x, hb, hind⟩ := xstar_spec
  refine ⟨x, ks, hb, ?_⟩
  rintro ⟨P, Q, h⟩
  exact hind 2 P (-Q) (by norm_num) (by push_cast; linarith)


#print axioms lattice_of_rec
#print axioms gap_quarter
#print axioms xstar_spec
#print axioms quarter_sharp
