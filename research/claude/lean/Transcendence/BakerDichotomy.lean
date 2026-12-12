/-
# Round 25: the dichotomy from Baker's theorem alone, for every algebraic exponent

Earlier rounds used Nesterenko's theorem to get "π + e rational ⇒ e^e transcendental".  The transcendence
statement needs much less.  Baker's theorem (1966) has the corollary

  `BakerExpPi` :  e^(α + β·π) is transcendental for algebraic α ≠ 0 and algebraic β

(it is e^{β₀}·(−1)^{β₁} with β₀ = α, β₁ = −iβ).  Mathlib does not contain it; it is a hypothesis here.
Machine-checked consequences:

* `transcendental_exp_mul_e` : a relation A·e + B·π = C with A, B, C nonzero integers makes e^(β·e)
  transcendental for EVERY nonzero algebraic β (β = 1: e^e; β = i: e^{ie}; β = √2: e^{√2·e}; …).
* `irrational_or_all_exp` : π + e is irrational, or e^(β·e) is transcendental for every nonzero algebraic β.
* `irrational_or_exp_exp` : π + e is irrational, or e^e is transcendental (real form).
* `not_both_rational` (from Baker for `1, π, log α`): π + e and e + log α are never both rational.

No `sorry`, no `native_decide`.
-/
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Algebraic.Integral

open Real

namespace BakerDichotomy

/-- Corollary of Baker's theorem: `e^(α + βπ)` is transcendental for algebraic `α ≠ 0`, `β`. -/
def BakerExpPi : Prop :=
  ∀ α β : ℂ, IsAlgebraic ℚ α → IsAlgebraic ℚ β → α ≠ 0 →
    Transcendental ℚ (Complex.exp (α + β * (π : ℂ)))

lemma isAlgebraic_ratCast (q : ℚ) : IsAlgebraic ℚ (q : ℂ) := by
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q

theorem transcendental_exp_mul_e (hBk : BakerExpPi) (A C : ℤ) (B : ℕ) (hA : A ≠ 0) (hC : C ≠ 0)
    (h : (A:ℝ) * rexp 1 + B * π = C) (β : ℂ) (hβ : IsAlgebraic ℚ β) (hβ0 : β ≠ 0) :
    Transcendental ℚ (Complex.exp (β * (rexp 1 : ℂ))) := by
  have hAr : (A:ℝ) ≠ 0 := by exact_mod_cast hA
  have hAc : (A:ℂ) ≠ 0 := by exact_mod_cast hA
  have hCc : (C:ℂ) ≠ 0 := by exact_mod_cast hC
  have he : rexp 1 = ((C:ℝ) - B * π) / A := by
    rw [eq_div_iff hAr]; linarith
  have hec : (rexp 1 : ℂ) = ((C:ℂ) - B * (π:ℂ)) / A := by
    rw [he]; push_cast; rfl
  have hkey : β * (rexp 1 : ℂ) = β * (((C:ℚ) / (A:ℚ) : ℚ) : ℂ) + (β * ((-(B:ℚ) / (A:ℚ) : ℚ) : ℂ)) * (π:ℂ) := by
    rw [hec]; push_cast; field_simp; ring
  rw [hkey]
  refine hBk _ _ (hβ.mul (isAlgebraic_ratCast _)) (hβ.mul (isAlgebraic_ratCast _)) ?_
  refine mul_ne_zero hβ0 ?_
  push_cast
  exact div_ne_zero hCc hAc

theorem irrational_or_all_exp (hBk : BakerExpPi) :
    Irrational (π + rexp 1) ∨
      ∀ β : ℂ, IsAlgebraic ℚ β → β ≠ 0 → Transcendental ℚ (Complex.exp (β * (rexp 1 : ℂ))) := by
  by_cases hI : Irrational (π + rexp 1)
  · exact Or.inl hI
  · right
    rw [Irrational, not_not] at hI
    obtain ⟨r, hr⟩ := hI
    have hpos : (0:ℝ) < π + rexp 1 := add_pos pi_pos (Real.exp_pos 1)
    have hr0 : r ≠ 0 := by
      rintro rfl; simp at hr; linarith
    have hrd : (r:ℝ) = (r.num:ℝ) / (r.den:ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
    have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
    have hrel : ((r.den : ℤ) : ℝ) * rexp 1 + (r.den : ℕ) * π = (r.num : ℤ) := by
      have : (r.den:ℝ) * (π + rexp 1) = r.num := by rw [← hr, hrd]; field_simp
      push_cast; linarith
    intro β hβ hβ0
    exact transcendental_exp_mul_e hBk r.den r.num r.den (by exact_mod_cast r.den_pos.ne')
      (Rat.num_ne_zero.2 hr0) hrel β hβ hβ0

theorem irrational_or_exp_exp (hBk : BakerExpPi) :
    Irrational (π + rexp 1) ∨ Transcendental ℚ (rexp (rexp 1)) := by
  rcases irrational_or_all_exp hBk with h | h
  · exact Or.inl h
  · right
    have h1 := h 1 isAlgebraic_one one_ne_zero
    rw [one_mul, ← Complex.ofReal_exp] at h1
    intro halg
    exact h1 (halg.algebraMap (A := ℂ))

/-- Baker's theorem for the two logarithms `log(-1) = iπ` and `log α`: `1, π, log α` are ℚ-linearly
independent when `α` is a positive algebraic number different from 1. -/
def BakerPiLog : Prop :=
  ∀ α : ℝ, IsAlgebraic ℚ α → 0 < α → α ≠ 1 → ∀ q₁ q₂ q₃ : ℚ,
    (q₁:ℝ) + q₂ * π + q₃ * Real.log α = 0 → q₁ = 0 ∧ q₂ = 0 ∧ q₃ = 0

/-- **Exclusivity.**  `π + e` and `e + log α` are never both rational (α positive algebraic, α ≠ 1):
for instance not both of `π + e`, `e + log 2`.  The number `e` has at most one "logarithmic partner". -/
theorem not_both_rational (hBk : BakerPiLog) (α : ℝ) (hα : IsAlgebraic ℚ α) (hpos : 0 < α) (h1 : α ≠ 1)
    (hπ : ¬ Irrational (π + rexp 1)) (hl : ¬ Irrational (rexp 1 + Real.log α)) : False := by
  rw [Irrational, not_not] at hπ hl
  obtain ⟨r, hr⟩ := hπ
  obtain ⟨s, hs⟩ := hl
  have hrel : ((s - r : ℚ) : ℝ) + ((1:ℚ):ℝ) * π + ((-1:ℚ):ℝ) * Real.log α = 0 := by
    push_cast; linarith
  have := (hBk α hα hpos h1 (s - r) 1 (-1) hrel).2.1
  exact one_ne_zero this

end BakerDichotomy
#print axioms BakerDichotomy.not_both_rational
#print axioms BakerDichotomy.transcendental_exp_mul_e
#print axioms BakerDichotomy.irrational_or_all_exp
#print axioms BakerDichotomy.irrational_or_exp_exp
