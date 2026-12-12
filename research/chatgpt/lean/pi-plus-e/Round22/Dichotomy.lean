/-
# Round 22: dichotomies between open problems, reduced in Lean to published theorems

The hypotheses `Gelfond` and `Nesterenko` below are THEOREMS of the literature that Mathlib does not contain:
* Gelfond (1929):      e^π is transcendental.
* Nesterenko (1996):   π and e^π are algebraically independent; stated here as
                       "e^π is transcendental over the field ℚ(π)".
Everything else is machine-checked.  Consequences (on paper, using those theorems):

* if π + e is rational (or 1, e, π are ℚ-linearly dependent in any way), then e^e is transcendental;
* if π / e is rational, then e^e is transcendental;      * if π · e is rational, then e^(1/e) is transcendental.

So at least one of "π + e is irrational" and "e^e is transcendental" holds.  Neither is proved here.
No `sorry`, no `native_decide`.
-/
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Integral

open Real IntermediateField

namespace Dichotomy

/-- Statement of Gelfond's theorem. -/
def Gelfond : Prop := Transcendental ℚ (rexp π)

/-- Statement of Nesterenko's theorem (algebraic independence of π and e^π). -/
def Nesterenko : Prop := Transcendental ℚ⟮π⟯ (rexp π)

/-- exp of an integer multiple of `x` is algebraic when exp of `x` is. -/
lemma isAlgebraic_exp_int_mul {K : Type*} [Field K] [Algebra K ℝ] (x : ℝ)
    (hx : IsAlgebraic K (rexp x)) (n : ℤ) : IsAlgebraic K (rexp (n * x)) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have : rexp ((m:ℤ) * x) = rexp x ^ m := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [this]; exact hx.pow m
  · have : rexp ((-(m:ℤ) : ℤ) * x) = (rexp x ^ m)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; push_cast; ring_nf
    rw [this]; exact (hx.pow m).inv

/-- General linear relation: `A·e + B·π = C` with integers, `B ≠ 0`, forces `e^e` to be transcendental
(given Nesterenko's theorem). -/
theorem transcendental_exp_exp_of_relation (hN : Nesterenko) (A C : ℤ) (B : ℕ) (hB : 0 < B)
    (h : (A:ℝ) * rexp 1 + B * π = C) : Transcendental ℚ (rexp (rexp 1)) := by
  intro hX
  apply hN
  have hπ : π ∈ ℚ⟮π⟯ := mem_adjoin_simple_self ℚ π
  have hXK : IsAlgebraic ℚ⟮π⟯ (rexp (rexp 1)) := hX.tower_top _
  by_cases hA : A = 0
  · exfalso
    subst hA
    have : (B:ℝ) * π = C := by simpa using h
    have hBr : (B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
    apply irrational_pi
    refine ⟨(C:ℚ) / B, ?_⟩
    push_cast
    rw [div_eq_iff hBr]; linarith
  · have hAr : (A:ℝ) ≠ 0 := by exact_mod_cast hA
    have he : rexp 1 = ((C:ℝ) - B * π) / A := by
      rw [eq_div_iff hAr]; linarith
    have heK : rexp 1 ∈ ℚ⟮π⟯ := by
      rw [he]
      exact div_mem (sub_mem (intCast_mem _ C) (mul_mem (_root_.natCast_mem _ B) hπ)) (intCast_mem _ A)
    have heA : IsAlgebraic ℚ⟮π⟯ (rexp 1) := by
      have := isAlgebraic_algebraMap (R := ℚ⟮π⟯) (A := ℝ) ⟨rexp 1, heK⟩
      simpa using this
    -- e^{Bπ} = e^{C·1} · e^{(-A)·e}
    have hkey : rexp π ^ B = rexp ((C:ℤ) * (1:ℝ)) * rexp (((-A : ℤ) : ℝ) * rexp 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast; linarith
    have hYB : IsAlgebraic ℚ⟮π⟯ (rexp π ^ B) := by
      rw [hkey]
      exact (isAlgebraic_exp_int_mul 1 heA C).mul (isAlgebraic_exp_int_mul (rexp 1) hXK (-A))
    exact hYB.of_pow hB

/-- **If π + e is rational then e^e is transcendental** (given Nesterenko's theorem). -/
theorem transcendental_exp_exp_of_sum_rational (hN : Nesterenko) (h : ¬ Irrational (π + rexp 1)) :
    Transcendental ℚ (rexp (rexp 1)) := by
  rw [Irrational, not_not] at h
  obtain ⟨r, hr⟩ := h
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hrd : (r:ℝ) = (r.num:ℝ) / (r.den:ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
  refine transcendental_exp_exp_of_relation hN r.den r.num r.den r.den_pos ?_
  have : (r.den:ℝ) * (π + rexp 1) = r.num := by
    rw [← hr, hrd]; field_simp
  push_cast; linarith

/-- The dichotomy: π + e is irrational, or e^e is transcendental (given Nesterenko's theorem). -/
theorem irrational_or_transcendental (hN : Nesterenko) :
    Irrational (π + rexp 1) ∨ Transcendental ℚ (rexp (rexp 1)) := by
  by_cases h : Irrational (π + rexp 1)
  · exact Or.inl h
  · exact Or.inr (transcendental_exp_exp_of_sum_rational hN h)

/-- **If π / e is rational then e^e is transcendental** (given Gelfond's theorem only). -/
theorem transcendental_exp_exp_of_ratio (hG : Gelfond) (a b : ℕ) (hb : 0 < b)
    (h : (b:ℝ) * π = a * rexp 1) : Transcendental ℚ (rexp (rexp 1)) := by
  intro hX
  apply hG
  have hkey : rexp π ^ b = rexp (rexp 1) ^ a := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, h]
  have : IsAlgebraic ℚ (rexp π ^ b) := by rw [hkey]; exact hX.pow a
  exact this.of_pow hb

/-- **If π · e is rational then e^(1/e) is transcendental** (given Gelfond's theorem only). -/
theorem transcendental_exp_inv_of_product (hG : Gelfond) (a b : ℕ) (hb : 0 < b)
    (h : (b:ℝ) * (π * rexp 1) = a) : Transcendental ℚ (rexp ((rexp 1)⁻¹)) := by
  intro hX
  apply hG
  have he : rexp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hkey : rexp π ^ b = rexp ((rexp 1)⁻¹) ^ a := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    field_simp
    linarith
  have : IsAlgebraic ℚ (rexp π ^ b) := by rw [hkey]; exact hX.pow a
  exact this.of_pow hb

end Dichotomy

#print axioms Dichotomy.transcendental_exp_exp_of_relation
#print axioms Dichotomy.irrational_or_transcendental
#print axioms Dichotomy.transcendental_exp_exp_of_ratio
#print axioms Dichotomy.transcendental_exp_inv_of_product
