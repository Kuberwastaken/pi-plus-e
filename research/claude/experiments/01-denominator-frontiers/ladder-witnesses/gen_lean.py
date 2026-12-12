"""Generate PiPlusE.lean: the certified denominator ladder for π + e plus the reduction theorems."""
from fractions import Fraction as Fr
from math import factorial
import re, sys
sys.path.insert(0, ".")
from farey import bracket, ebounds   # noqa  (farey.py prints a table on import; harmless)

def lit(fr):  # Lean real literal for a Fraction
    return f"({fr.numerator} / {fr.denominator} : ℝ)" if fr.denominator != 1 else f"({fr.numerator} : ℝ)"

HEADER = r'''/-
# π + e: a Lean layer

Everything here is proved in Lean 4 + Mathlib with no `sorry` and no `native_decide`.
None of it proves that π + e is irrational, which is open.

* `farey_bound`: a rational strictly between two Farey neighbours p₁/q₁, p₂/q₂ has denominator
  ≥ q₁ + q₂.
* `den_ge_*`: if π + e = p/q with q > 0 then q exceeds a stated bound. This is the climbing ladder:
  every extra certified digit of π and e raises the bound, but no finite-precision numerical certificate can prove irrationality.
* `irrational_of_dominance`: a reduction theorem. If one integer sequence qₙ makes qₙ·x and qₙ·y
  converge to integers, and the two errors fail to cancel infinitely often, then x + y is
  irrational. For x = π, y = e that single sequence is exactly what nobody knows how to construct.
* `irrational_pi_add_e_of_simultaneous`: if qₙπ and qₙe both tend to integers and every b ≥ 2 fails to
  divide qₙ infinitely often, then π + e is irrational.
* `irrational_pi_add_e_of_factorial`: formalised easy direction of the factorial/Cantor criterion
  (full equivalences: Yu, arXiv:2606.17303). π + e is irrational as soon as, for every
  b > 0, the numbers b·m!·π stay a fixed distance from the integers infinitely often.
* `irrational_pi_add_e_or_pi_sub_e`: at least one of π + e and π − e is irrational.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Irrational

open Real Filter Topology

namespace PiPlusE

theorem farey_bound {p₁ q₁ p₂ q₂ p q : ℤ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hq : 0 < q)
    (hdet : p₂ * q₁ - p₁ * q₂ = 1)
    (h₁ : (p₁ : ℝ) / q₁ < p / q) (h₂ : (p : ℝ) / q < p₂ / q₂) : q₁ + q₂ ≤ q := by
  have hq₁' : (0 : ℝ) < q₁ := by exact_mod_cast hq₁
  have hq₂' : (0 : ℝ) < q₂ := by exact_mod_cast hq₂
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_lt_div_iff₀ hq₁' hq'] at h₁
  rw [div_lt_div_iff₀ hq' hq₂'] at h₂
  have a : p₁ * q < p * q₁ := by exact_mod_cast h₁
  have b : p * q₂ < p₂ * q := by exact_mod_cast h₂
  have a' : 1 ≤ p * q₁ - p₁ * q := by omega
  have b' : 1 ≤ p₂ * q - p * q₂ := by omega
  have key : q = q₁ * (p₂ * q - p * q₂) + q₂ * (p * q₁ - p₁ * q) := by
    linear_combination (-q) * hdet
  nlinarith [mul_le_mul_of_nonneg_left b' hq₁.le, mul_le_mul_of_nonneg_left a' hq₂.le]

/-- Reduction: one common integer sequence with non-cancelling errors gives irrationality of x + y. -/
theorem irrational_of_dominance (x y : ℝ) (q P R : ℕ → ℤ)
    (hx : Tendsto (fun n => (q n : ℝ) * x - P n) atTop (𝓝 0))
    (hy : Tendsto (fun n => (q n : ℝ) * y - R n) atTop (𝓝 0))
    (hne : ∃ᶠ n in atTop, ((q n : ℝ) * x - P n) + ((q n : ℝ) * y - R n) ≠ 0) :
    Irrational (x + y) := by
  rintro ⟨r, hr⟩
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  -- integer-valued sequence den·(errors)
  have hint : ∀ n, (r.den : ℝ) * (((q n : ℝ) * x - P n) + ((q n : ℝ) * y - R n)) =
      ((q n * r.num - r.den * (P n + R n) : ℤ) : ℝ) := by
    intro n
    have hxy : x + y = (r.num : ℝ) / r.den := by rw [← hr, Rat.cast_def]
    have : (r.den : ℝ) * (x + y) = r.num := by rw [hxy]; field_simp
    push_cast
    linear_combination (q n : ℝ) * this
  have hlim : Tendsto (fun n => (r.den : ℝ) * (((q n : ℝ) * x - P n) + ((q n : ℝ) * y - R n)))
      atTop (𝓝 0) := by simpa using (hx.add hy).const_mul (r.den : ℝ)
  have hev : ∀ᶠ n in atTop,
      |(r.den : ℝ) * (((q n : ℝ) * x - P n) + ((q n : ℝ) * y - R n))| < 1 := by
    have := (Metric.tendsto_nhds.mp hlim) 1 one_pos
    filter_upwards [this] with n hn
    simpa [Real.dist_eq] using hn
  obtain ⟨n, hn1, hn2⟩ := (hne.and_eventually hev).exists
  rw [hint n] at hn2
  have hz : (q n * r.num - r.den * (P n + R n) : ℤ) = 0 := by
    have : |(q n * r.num - r.den * (P n + R n) : ℤ)| < 1 := by exact_mod_cast hn2
    have := abs_lt.mp this
    omega
  apply hn1
  have h0 : (r.den : ℝ) * (((q n : ℝ) * x - P n) + ((q n : ℝ) * y - R n)) = 0 := by
    rw [hint n, hz]; simp
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h hden.ne'
  · exact h

/-- Specialisation to π and e. Note: `hne` is equivalent to `qₙ(π+e) ∉ ℤ` infinitely often, so this is a
restatement of irrationality, not a reduction; see `irrational_pi_add_e_of_simultaneous` for a cleaner form. -/
theorem irrational_pi_add_e_of_dominance (q P R : ℕ → ℤ)
    (hπ : Tendsto (fun n => (q n : ℝ) * π - P n) atTop (𝓝 0))
    (he : Tendsto (fun n => (q n : ℝ) * rexp 1 - R n) atTop (𝓝 0))
    (hne : ∃ᶠ n in atTop, ((q n : ℝ) * π - P n) + ((q n : ℝ) * rexp 1 - R n) ≠ 0) :
    Irrational (π + rexp 1) :=
  irrational_of_dominance π (rexp 1) q P R hπ he hne

/-- Simultaneous-approximation criterion (contributed by an independent reviewer): the hypotheses
mention π and e only separately, plus a divisibility condition on `q`. Unlike
`irrational_pi_add_e_of_dominance`, nothing here presupposes anything about π + e. -/
theorem irrational_pi_add_e_of_simultaneous (q P R : ℕ → ℤ)
    (hπ : Tendsto (fun n => (q n : ℝ) * π - P n) atTop (𝓝 0))
    (he : Tendsto (fun n => (q n : ℝ) * rexp 1 - R n) atTop (𝓝 0))
    (hdiv : ∀ b : ℕ, 2 ≤ b → ∃ᶠ n in atTop, ¬ (b : ℤ) ∣ q n) :
    Irrational (π + rexp 1) := by
  rintro ⟨r, hr⟩
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hxy : (r.den : ℝ) * (π + rexp 1) = r.num := by
    rw [← hr, Rat.cast_def]; field_simp
  -- den ≥ 2 since 5 < π + e < 6
  have h2 : 2 ≤ r.den := by
    by_contra hlt
    have h1 : r.den = 1 := by have := r.pos; omega
    rw [h1] at hxy
    have a1 := Real.pi_gt_three
    have a2 := Real.pi_lt_d2
    have a3 := Real.exp_one_gt_d9
    have a4 := Real.exp_one_lt_d9
    have lo : ((5 : ℤ) : ℝ) < (r.num : ℝ) := by push_cast; rw [← hxy]; norm_num; linarith
    have hi : (r.num : ℝ) < ((6 : ℤ) : ℝ) := by push_cast; rw [← hxy]; norm_num; linarith
    have lo' : 5 < r.num := by exact_mod_cast lo
    have hi' : r.num < 6 := by exact_mod_cast hi
    omega
  have hint : ∀ n, (r.den : ℝ) * (((q n : ℝ) * π - P n) + ((q n : ℝ) * rexp 1 - R n)) =
      ((q n * r.num - r.den * (P n + R n) : ℤ) : ℝ) := by
    intro n; push_cast; linear_combination (q n : ℝ) * hxy
  have hlim : Tendsto (fun n => (r.den : ℝ) * (((q n : ℝ) * π - P n) + ((q n : ℝ) * rexp 1 - R n)))
      atTop (𝓝 0) := by simpa using (hπ.add he).const_mul (r.den : ℝ)
  have hev : ∀ᶠ n in atTop,
      |(r.den : ℝ) * (((q n : ℝ) * π - P n) + ((q n : ℝ) * rexp 1 - R n))| < 1 := by
    have := (Metric.tendsto_nhds.mp hlim) 1 one_pos
    filter_upwards [this] with n hn
    simpa [Real.dist_eq] using hn
  obtain ⟨n, hn1, hn2⟩ := ((hdiv r.den h2).and_eventually hev).exists
  rw [hint n] at hn2
  have hz : (q n * r.num - r.den * (P n + R n) : ℤ) = 0 := by
    have : |(q n * r.num - r.den * (P n + R n) : ℤ)| < 1 := by exact_mod_cast hn2
    have := abs_lt.mp this
    omega
  apply hn1
  have hdvd : (r.den : ℤ) ∣ q n * r.num := ⟨P n + R n, by linarith⟩
  have hcop : IsCoprime (r.den : ℤ) r.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := r.reduced
    simpa [Int.gcd, Nat.coprime_comm, Nat.Coprime] using this
  exact hcop.dvd_of_dvd_mul_right hdvd

/-- `m! · e` is within `(m+2)/(m+1)²` of an integer (e's factorial structure). -/
theorem factorial_mul_exp_one_near_int (m : ℕ) :
    ∃ N : ℤ, |(m.factorial : ℝ) * rexp 1 - N| ≤ (m + 2) / ((m + 1) * (m + 1)) := by
  have hb := Real.exp_bound (x := 1) (by simp) (n := m + 1) (by omega)
  simp only [one_pow, abs_one, one_mul] at hb
  refine ⟨((∑ k ∈ Finset.range (m + 1), m.factorial / k.factorial : ℕ) : ℤ), ?_⟩
  have hsum : (((∑ k ∈ Finset.range (m + 1), m.factorial / k.factorial : ℕ) : ℤ) : ℝ) =
      (m.factorial : ℝ) * ∑ k ∈ Finset.range (m + 1), 1 / (k.factorial : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
    rw [Nat.cast_div (Nat.factorial_dvd_factorial hk') (by positivity)]
    field_simp
  rw [hsum, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  calc (m.factorial : ℝ) * |rexp 1 - ∑ k ∈ Finset.range (m + 1), 1 / (k.factorial : ℝ)|
      ≤ (m.factorial : ℝ) * (((m + 1).succ : ℝ) / ((m + 1).factorial * (m + 1 : ℕ))) := by
        gcongr
    _ = (m + 2) / ((m + 1) * (m + 1)) := by
        rw [Nat.factorial_succ]; push_cast; field_simp; ring

/-- Factorial criterion: if for every `b > 0` the numbers `b·m!·π` stay a fixed distance from the
integers infinitely often, then π + e is irrational. (Rationality a/b of π + e would force
`b·m!·π` to approach the integers at rate ~ b/m, mirroring `m!·e`.) -/
theorem irrational_pi_add_e_of_factorial
    (h : ∀ b : ℕ, 0 < b → ∃ ε > (0 : ℝ),
      ∃ᶠ (m : ℕ) in atTop, ∀ N : ℤ, ε ≤ |((b * m.factorial : ℕ) : ℝ) * π - N|) :
    Irrational (π + rexp 1) := by
  rintro ⟨r, hr⟩
  obtain ⟨ε, hε, hfreq⟩ := h r.den r.pos
  have hb : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * r.den / ε)
  have hev : ∀ᶠ m in atTop, M ≤ m := eventually_ge_atTop M
  obtain ⟨m, hm1, hm2⟩ := (hfreq.and_eventually hev).exists
  obtain ⟨Ne, hNe⟩ := factorial_mul_exp_one_near_int m
  have key := hm1 (r.num * m.factorial - r.den * Ne)
  have hden : (r.den : ℝ) * (r : ℝ) = r.num := by
    rw [Rat.cast_def]; field_simp
  have hπ : π = (r : ℝ) - rexp 1 := by rw [hr]; ring
  have hexpr : ((r.den * m.factorial : ℕ) : ℝ) * π - ((r.num * m.factorial - r.den * Ne : ℤ) : ℝ)
      = -((r.den : ℝ) * ((m.factorial : ℝ) * rexp 1 - Ne)) := by
    rw [hπ]; push_cast; linear_combination (m.factorial : ℝ) * hden
  rw [hexpr, abs_neg, abs_mul, abs_of_pos hb] at key
  have hm : (M : ℝ) ≤ m := by exact_mod_cast hm2
  have h1 : (r.den : ℝ) * |(m.factorial : ℝ) * rexp 1 - Ne| ≤
      r.den * ((m + 2) / ((m + 1) * (m + 1))) := by gcongr
  have h2 : ((m : ℝ) + 2) / ((m + 1) * (m + 1)) ≤ 2 / (m + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h3 : (r.den : ℝ) * (2 / (m + 1)) < ε := by
    have hM' : 2 * r.den / ε < m + 1 := by linarith
    rw [div_lt_iff₀ hε] at hM'
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
  have := mul_le_mul_of_nonneg_left h2 hb.le
  linarith

theorem irrational_pi_add_e_or_pi_sub_e : Irrational (π + rexp 1) ∨ Irrational (π - rexp 1) := by
  apply Irrational.add_cases
  have h2 : (π + rexp 1) + (π - rexp 1) = ((2 : ℕ) : ℝ) * π := by push_cast; ring
  rw [h2]
  exact irrational_pi.natCast_mul (by norm_num)
'''

def level20():
    a, b, c, d = bracket(Fr(314159265358979323846, 10**20) + Fr(363916618873, 133877442384) - Fr(1, 10**20),
                         Fr(314159265358979323847, 10**20) + Fr(363916618873, 133877442384) + Fr(1, 10**20))
    return f'''
/-- 20 digits (Mathlib's own bounds): any rational equal to π + e has denominator ≥ {b+d}. -/
theorem den_ge_d20 (p q : ℤ) (hq : 0 < q) (h : (p : ℝ) / q = π + rexp 1) : {b+d} ≤ q := by
  have he := exp_one_near_20
  rw [abs_le] at he
  have hp1 := pi_gt_d20
  have hp2 := pi_lt_d20
  have := farey_bound (p₁ := {a}) (q₁ := {b}) (p₂ := {c}) (q₂ := {d}) (by norm_num) (by norm_num) hq
    (by norm_num) (by rw [h]; push_cast; norm_num at hp1 hp2 he ⊢; linarith [he.1, he.2])
    (by rw [h]; push_cast; norm_num at hp1 hp2 he ⊢; linarith [he.1, he.2])
  omega
'''

def level(D, n):
    txt = open(f"wit_{D}.txt").read()
    low = re.search(r"^LOWER (.*)$", txt, re.M).group(1); upp = re.search(r"^UPPER (.*)$", txt, re.M).group(1)
    lo = [l for l in txt.splitlines() if l.startswith("LO ")][0].split(); hi = [l for l in txt.splitlines() if l.startswith("HI ")][0].split()
    plo, phi = Fr(int(lo[1]), int(lo[2])), Fr(int(hi[1]), int(hi[2]))
    S, err = ebounds(n)
    a, b, c, d = bracket(plo + S - err, phi + S + err)
    def expand(lst, kind):
        items = [x.strip() for x in lst.split(",")]
        if D < 200:
            return f"    pi_{kind}_bound [{lst}]"
        def val(x):
            return 2 - Fr(x[2:]) if x.startswith("2-") else Fr(x)
        step = "sqrtTwoAddSeries_step_up" if kind == "lower" else "sqrtTwoAddSeries_step_down"
        N = len(items); e2 = N + 1; e4 = N
        def split(base, e):
            k = -(-e // 250); parts = [e // k + (1 if i < e % k else 0) for i in range(k)]
            rhs = " * ".join(f"{base} ^ {p}" for p in parts)
            return f"(({base}:ℝ) ^ {e} = {rhs})", "simp only [← pow_add]"
        s2, t2 = split(2, e2); s4, t4 = split(4, e4)
        lines = [f"    have h2s : {s2[1:-1]} := by {t2}",
                 f"    have h4s : {s4[1:-1]} := by {t4}",
                 f"    apply pi_{kind}_bound_start {N}"]
        for x in items:
            v = val(x); lines.append(f"    apply {step} {v.numerator} {v.denominator}")
        lines += ["    · simp [sqrtTwoAddSeries]", "      try simp only [h2s, h4s]", "      norm_num",
                  "    all_goals (try simp only [h2s, h4s]) <;> norm_num"]
        return "\n".join(lines)
    lowtac = expand(low, "lower"); upptac = expand(upp, "upper")
    return f'''
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- {D} digits: any rational equal to π + e has denominator ≥ {b+d}. -/
theorem den_ge_d{D} (p q : ℤ) (hq : 0 < q) (h : (p : ℝ) / q = π + rexp 1) : {b+d} ≤ q := by
  have hp1 : {lit(plo)} < π := by
{lowtac}
  have hp2 : π < {lit(phi)} := by
{upptac}
  have he := Real.exp_bound (x := 1) (by norm_num) (n := {n}) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  rw [abs_le] at he
  have := farey_bound (p₁ := {a}) (q₁ := {b}) (p₂ := {c}) (q₂ := {d}) (by norm_num) (by norm_num) hq
    (by norm_num)
    (by rw [h]; push_cast; linarith [he.1, he.2])
    (by rw [h]; push_cast; linarith [he.1, he.2])
  omega
'''

if __name__ == "__main__":
    levels = sys.argv[1:] or ["20", "40", "60", "100"]
    nmap = {"40": 36, "60": 50, "100": 75, "200": 122, "500": 254}
    out = HEADER
    for L in levels:
        out += level20() if L == "20" else level(int(L), nmap[L])
    out += "\nend PiPlusE\n"
    open("PiPlusE.lean", "w").write(out)
    print("wrote PiPlusE.lean", len(out), "chars")
