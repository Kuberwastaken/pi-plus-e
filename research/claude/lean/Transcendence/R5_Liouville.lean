import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Liouville (1840): `e` is not a quadratic irrational, and consequences for π + e

Unconditional (category (a)) results. None of them proves `Irrational (π + e)`, which is open.
-/

open Real Finset

namespace R5Wild

/-- `Mx x n = n! · ∑_{k ≤ n} x^k / k!`, defined by an integer recursion. -/
def Mx (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => (n + 1) * Mx x n + x ^ (n + 1)

lemma Mx_eq (x : ℤ) (n : ℕ) :
    (Mx x n : ℝ) = (n.factorial : ℝ) * ∑ k ∈ range (n + 1), (x : ℝ) ^ k / (k.factorial : ℝ) := by
  induction n with
  | zero => simp [Mx]
  | succ n ih =>
    rw [sum_range_succ, Nat.factorial_succ]
    simp only [Mx]
    push_cast
    rw [ih]
    have h : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp

lemma err (x : ℤ) (hx : |(x : ℝ)| = 1) (n : ℕ) :
    |(n.factorial : ℝ) * rexp x - Mx x n| ≤ 2 / (n + 1) := by
  have hb := Real.exp_bound (x := (x : ℝ)) hx.le (n := n + 1) (by omega)
  rw [hx, one_pow, one_mul] at hb
  rw [Mx_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  calc (n.factorial : ℝ) * |rexp x - ∑ k ∈ range (n + 1), (x : ℝ) ^ k / (k.factorial : ℝ)|
      ≤ (n.factorial : ℝ) * (((n + 1).succ : ℝ) / ((n + 1).factorial * (n + 1 : ℕ))) := by
        gcongr
    _ = (n + 2) / ((n + 1) * (n + 1)) := by
        rw [Nat.factorial_succ]; push_cast; field_simp; ring
    _ ≤ 2 / (n + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- **Liouville 1840.** `e` satisfies no nontrivial integer quadratic equation. -/
theorem exp_one_not_quadratic (a b c : ℤ)
    (h : (a : ℝ) * rexp 1 ^ 2 + b * rexp 1 + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have he : 0 < rexp 1 := exp_pos 1
  have hinv : rexp (-1) * rexp 1 = 1 := by rw [← Real.exp_add]; simp
  have h' : (a : ℝ) * rexp 1 + b + c * rexp (-1) = 0 := by
    have : ((a : ℝ) * rexp 1 + b + c * rexp (-1)) * rexp 1 = 0 := by
      linear_combination h + (c : ℝ) * hinv
    rcases mul_eq_zero.mp this with h1 | h1
    · exact h1
    · exact absurd h1 he.ne'
  let K : ℕ → ℤ := fun n => -(b * n.factorial + a * Mx 1 n + c * Mx (-1) n)
  have Krec : ∀ n : ℕ, K (n + 1) = (n + 1) * K n - a - c * (-1) ^ (n + 1) := by
    intro n; simp only [K, Mx, Nat.factorial_succ]; push_cast; ring
  have Kreal : ∀ n : ℕ, (K n : ℝ) = a * ((n.factorial : ℝ) * rexp ((1 : ℤ) : ℝ) - Mx 1 n)
      + c * ((n.factorial : ℝ) * rexp (((-1) : ℤ) : ℝ) - Mx (-1) n) := by
    intro n; simp only [K]; push_cast; linear_combination (-(n.factorial : ℝ)) * h'
  have Kzero : ∀ n : ℕ, 2 * (|a| + |c|) < (n : ℤ) + 1 → K n = 0 := by
    intro n hn
    have h1 := err 1 (by simp) n
    have h2 := err (-1) (by simp) n
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have hn' : (2 : ℝ) * (|(a : ℝ)| + |(c : ℝ)|) < n + 1 := by exact_mod_cast hn
    have hbound : |(K n : ℝ)| < 1 := by
      rw [Kreal]
      calc _ ≤ |(a : ℝ)| * (2 / (n + 1)) + |(c : ℝ)| * (2 / (n + 1)) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            gcongr
        _ = 2 * (|(a : ℝ)| + |(c : ℝ)|) / (n + 1) := by ring
        _ < 1 := by rw [div_lt_one hpos]; exact hn'
    have : |K n| < 1 := by exact_mod_cast hbound
    rw [abs_lt] at this; omega
  set n0 := (2 * (|a| + |c|)).toNat with hn0
  have hle : 2 * (|a| + |c|) ≤ (n0 : ℤ) := Int.self_le_toNat _
  have k0 := Kzero n0 (by omega)
  have k1 := Kzero (n0 + 1) (by push_cast; omega)
  have k2 := Kzero (n0 + 2) (by push_cast; omega)
  have r1 := Krec n0
  have r2 := Krec (n0 + 1)
  rw [k0, k1] at r1
  rw [k1, k2] at r2
  have hs2 : (-1 : ℤ) ^ (n0 + 1 + 1) = -(-1) ^ (n0 + 1) := by ring
  rw [hs2] at r2
  have hac : a = 0 ∧ c = 0 := by
    rcases neg_one_pow_eq_or ℤ (n0 + 1) with hs | hs <;> rw [hs] at r1 r2 <;> constructor <;>
      linarith
  obtain ⟨ha, hc⟩ := hac
  refine ⟨ha, ?_, hc⟩
  rw [ha, hc] at h'
  have : (b : ℝ) = 0 := by simpa using h'
  exact_mod_cast this

theorem irrational_exp_one : Irrational (rexp 1) := by
  rintro ⟨q, hq⟩
  have hden : (q.den : ℝ) * (q : ℝ) = q.num := by rw [Rat.cast_def]; field_simp
  have := exp_one_not_quadratic 0 q.den (-q.num) (by rw [← hq]; push_cast; linear_combination hden)
  exact q.den_nz (by omega)

/-- Classical: π + e and π·e are not both rational. -/
theorem irrational_pi_add_e_or_pi_mul_e : Irrational (π + rexp 1) ∨ Irrational (π * rexp 1) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [Irrational, not_not, Set.mem_range] at h1 h2
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  have hs' : (s.den : ℝ) * (s : ℝ) = s.num := by rw [Rat.cast_def]; field_simp
  have ht' : (t.den : ℝ) * (t : ℝ) = t.num := by rw [Rat.cast_def]; field_simp
  have := exp_one_not_quadratic (s.den * t.den) (-(s.num * t.den)) (t.num * s.den) (by
    push_cast
    linear_combination (-((s.den : ℝ) * t.den * rexp 1)) * hs + ((s.den : ℝ) * t.den) * ht
      + ((t.den : ℝ) * rexp 1) * hs' - (s.den : ℝ) * ht')
  have h0 := this.1
  have := s.den_nz
  have := t.den_nz
  simp_all

/-- π + e and π/e are not both rational (needs only irrationality of e). -/
theorem irrational_pi_add_e_or_pi_div_e : Irrational (π + rexp 1) ∨ Irrational (π / rexp 1) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [Irrational, not_not, Set.mem_range] at h1 h2
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  have he : 0 < rexp 1 := exp_pos 1
  have hpi : π = t * rexp 1 := by rw [ht]; field_simp
  have ht1 : (1 + (t : ℝ)) ≠ 0 := by
    have : (0 : ℝ) ≤ t := by rw [ht]; positivity
    linarith
  apply irrational_exp_one
  refine ⟨s / (1 + t), ?_⟩
  push_cast
  rw [div_eq_iff ht1, hs, hpi]; ring

/-- π + e and π + 1/e are not both rational (uses that e is not quadratic). -/
theorem irrational_pi_add_e_or_pi_add_inv_e :
    Irrational (π + rexp 1) ∨ Irrational (π + (rexp 1)⁻¹) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [Irrational, not_not, Set.mem_range] at h1 h2
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  have he : 0 < rexp 1 := exp_pos 1
  -- e - 1/e = s - t =: d, so e² - d e - 1 = 0
  have hd' : ((s - t).den : ℝ) * ((s - t : ℚ) : ℝ) = (s - t).num := by
    rw [Rat.cast_def]; field_simp
  have hd : ((s - t : ℚ) : ℝ) = rexp 1 - (rexp 1)⁻¹ := by push_cast; rw [hs, ht]; ring
  have hq : rexp 1 * rexp 1 - ((s - t : ℚ) : ℝ) * rexp 1 - 1 = 0 := by
    rw [hd]; field_simp; ring
  have := exp_one_not_quadratic (s - t).den (-(s - t).num) (-(s - t).den) (by
    push_cast
    linear_combination ((s - t).den : ℝ) * hq + rexp 1 * hd')
  have := (s - t).den_nz
  omega

/-- π + e and π² + e² are not both rational. -/
theorem irrational_pi_add_e_or_sq_add_sq :
    Irrational (π + rexp 1) ∨ Irrational (π ^ 2 + rexp 1 ^ 2) := by
  rcases irrational_pi_add_e_or_pi_mul_e with h | h
  · exact Or.inl h
  · by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [Irrational, not_not, Set.mem_range] at h1 h2
    obtain ⟨s, hs⟩ := h1
    obtain ⟨u, hu⟩ := h2
    apply h
    refine ⟨(s ^ 2 - u) / 2, ?_⟩
    push_cast
    rw [hs, hu]; ring

end R5Wild
