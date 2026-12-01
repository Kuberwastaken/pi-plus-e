/-
# Round 23: the dichotomy upgraded to algebraic independence

`Nesterenko` (π and e^π algebraically independent, 1996) is a published theorem that Mathlib lacks; it is
a hypothesis here.  Machine-checked consequences of a ℚ-linear relation `A·e + B·π = C` (B ≠ 0):

* `transcendental_over_e` :  e^e is transcendental over the field ℚ(e).
  With Hermite's theorem (e transcendental) this says: **e and e^e are algebraically independent.**
* `transfer` : any real number `g` transcendental over ℚ(π, e^π) is transcendental over ℚ(e, e^e).
  With Nesterenko's full theorem (π, e^π, Γ(1/4) algebraically independent) and g = Γ(1/4):
  **e, e^e and Γ(1/4) are algebraically independent.**

So: π + e is irrational, or e and e^e are algebraically independent.  No `sorry`, no `native_decide`.
-/
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Algebraic.Integral

open Real IntermediateField Polynomial

namespace AlgIndep

/-- Statement of Nesterenko's theorem (algebraic independence of π and e^π). -/
def Nesterenko : Prop := Transcendental ℚ⟮π⟯ (rexp π)

/-- Algebraicity passes up along an inclusion of subfields of ℝ. -/
lemma isAlgebraic_mono {K L : IntermediateField ℚ ℝ} (hle : K ≤ L) {x : ℝ}
    (h : IsAlgebraic K x) : IsAlgebraic L x := by
  obtain ⟨p, hp0, hp⟩ := h
  refine ⟨p.map (inclusion hle).toRingHom, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (inclusion hle).toRingHom.injective).2 hp0
  · rw [aeval_def, eval₂_map]
    rw [aeval_def] at hp
    exact hp

lemma isAlgebraic_exp_int_mul {K : Type*} [Field K] [Algebra K ℝ] (x : ℝ)
    (hx : IsAlgebraic K (rexp x)) (n : ℤ) : IsAlgebraic K (rexp (n * x)) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have : rexp ((m:ℤ) * x) = rexp x ^ m := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [this]; exact hx.pow m
  · have : rexp ((-(m:ℤ) : ℤ) * x) = (rexp x ^ m)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; push_cast; ring_nf
    rw [this]; exact (hx.pow m).inv

lemma mem_alg {K : IntermediateField ℚ ℝ} {x : ℝ} (hx : x ∈ K) : IsAlgebraic K x := by
  have := isAlgebraic_algebraMap (R := K) (A := ℝ) ⟨x, hx⟩
  simpa using this

/-- A relation with `B ≠ 0` makes ℚ(e) a subfield of ℚ(π). -/
lemma e_field_le (A C : ℤ) (B : ℕ) (hB : 0 < B) (h : (A:ℝ) * rexp 1 + B * π = C) :
    ℚ⟮rexp 1⟯ ≤ ℚ⟮π⟯ := by
  have hπ : π ∈ ℚ⟮π⟯ := mem_adjoin_simple_self ℚ π
  rw [adjoin_simple_le_iff]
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
    rw [he]
    exact div_mem (sub_mem (intCast_mem _ C) (mul_mem (_root_.natCast_mem _ B) hπ)) (intCast_mem _ A)

/-- **A linear relation forces e^e to be transcendental over ℚ(e)** (given Nesterenko's theorem). -/
theorem transcendental_over_e (hN : Nesterenko) (A C : ℤ) (B : ℕ) (hB : 0 < B)
    (h : (A:ℝ) * rexp 1 + B * π = C) : Transcendental ℚ⟮rexp 1⟯ (rexp (rexp 1)) := by
  intro hX
  apply hN
  have hle := e_field_le A C B hB h
  have hXK : IsAlgebraic ℚ⟮π⟯ (rexp (rexp 1)) := isAlgebraic_mono hle hX
  have heA : IsAlgebraic ℚ⟮π⟯ (rexp 1) := mem_alg (hle (mem_adjoin_simple_self ℚ _))
  have hkey : rexp π ^ B = rexp ((C:ℤ) * (1:ℝ)) * rexp (((-A : ℤ) : ℝ) * rexp 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast; linarith
  have hYB : IsAlgebraic ℚ⟮π⟯ (rexp π ^ B) := by
    rw [hkey]
    exact (isAlgebraic_exp_int_mul 1 heA C).mul (isAlgebraic_exp_int_mul (rexp 1) hXK (-A))
  exact hYB.of_pow hB

/-- The dichotomy in its strong form. -/
theorem irrational_or_algIndep (hN : Nesterenko) :
    Irrational (π + rexp 1) ∨ Transcendental ℚ⟮rexp 1⟯ (rexp (rexp 1)) := by
  by_cases hI : Irrational (π + rexp 1)
  · exact Or.inl hI
  · right
    rw [Irrational, not_not] at hI
    obtain ⟨r, hr⟩ := hI
    have hrd : (r:ℝ) = (r.num:ℝ) / (r.den:ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
    have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
    refine transcendental_over_e hN r.den r.num r.den r.den_pos ?_
    have : (r.den:ℝ) * (π + rexp 1) = r.num := by
      rw [← hr, hrd]; field_simp
    push_cast; linarith

/-- **Transfer.**  Under a relation, anything transcendental over ℚ(π, e^π) is transcendental over
ℚ(e, e^e).  (Apply with `g = Γ(1/4)` and Nesterenko's three-number theorem.) -/
theorem transfer (A C : ℤ) (B : ℕ) (hB : 0 < B) (h : (A:ℝ) * rexp 1 + B * π = C) (g : ℝ)
    (hg : Transcendental (adjoin ℚ ({π, rexp π} : Set ℝ)) g) :
    Transcendental (adjoin ℚ ({rexp 1, rexp (rexp 1)} : Set ℝ)) g := by
  intro hX
  apply hg
  set F1 : IntermediateField ℚ ℝ := adjoin ℚ ({π, rexp π} : Set ℝ) with hF1
  have hπ : π ∈ F1 := subset_adjoin ℚ _ (by simp)
  have hY : rexp π ∈ F1 := subset_adjoin ℚ _ (by simp)
  have hπle : ℚ⟮π⟯ ≤ F1 := by rw [adjoin_simple_le_iff]; exact hπ
  have heF : rexp 1 ∈ F1 := hπle (e_field_le A C B hB h (mem_adjoin_simple_self ℚ _))
  have hA : A ≠ 0 := by
    rintro rfl
    have : (B:ℝ) * π = C := by simpa using h
    have hBr : (B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
    apply irrational_pi
    refine ⟨(C:ℚ) / B, ?_⟩
    push_cast
    rw [div_eq_iff hBr]; linarith
  -- (e^e)^|A| is, up to inversion, e^C · (e^π)^(-B): an element of F1
  have hpow : rexp ((A.natAbs : ℝ) * rexp 1) ∈ F1 := by
    have hz : rexp 1 ^ C = rexp (C:ℝ) := by rw [← Real.rpow_intCast, Real.exp_one_rpow]
    have h1 : rexp ((A:ℝ) * rexp 1) = rexp 1 ^ C * (rexp π ^ B)⁻¹ := by
      rw [hz, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
      congr 1
      linarith
    have h1m : rexp ((A:ℝ) * rexp 1) ∈ F1 := by
      rw [h1]; exact mul_mem (zpow_mem heF C) (inv_mem (pow_mem hY B))
    rcases Int.natAbs_eq A with hA' | hA'
    · have hc : (A:ℝ) = (A.natAbs : ℝ) := by
        have := congrArg (Int.cast : ℤ → ℝ) hA'
        rwa [Int.cast_natCast] at this
      rw [← hc]; exact h1m
    · have hc : (A:ℝ) = -(A.natAbs : ℝ) := by
        have := congrArg (Int.cast : ℤ → ℝ) hA'
        rwa [Int.cast_neg, Int.cast_natCast] at this
      have : (A.natAbs : ℝ) * rexp 1 = -((A:ℝ) * rexp 1) := by rw [hc]; ring
      rw [this, Real.exp_neg]; exact inv_mem h1m
  have hXa : IsAlgebraic F1 (rexp (rexp 1)) := by
    have hp : IsAlgebraic F1 (rexp (rexp 1) ^ A.natAbs) := by
      rw [← Real.exp_nat_mul]; exact mem_alg hpow
    exact hp.of_pow (Int.natAbs_pos.2 hA)
  -- the compositum L = F1(e^e) is algebraic over F1 and contains ℚ(e, e^e)
  let L : IntermediateField F1 ℝ := F1⟮rexp (rexp 1)⟯
  have : Algebra.IsAlgebraic F1 L := isAlgebraic_adjoin_simple hXa.isIntegral
  have hle : adjoin ℚ ({rexp 1, rexp (rexp 1)} : Set ℝ) ≤ L.restrictScalars ℚ := by
    rw [adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact L.algebraMap_mem ⟨_, heF⟩
    · exact mem_adjoin_simple_self F1 _
  have hgL : IsAlgebraic L g := by
    obtain ⟨q, hq0, hq⟩ := isAlgebraic_mono hle hX
    exact ⟨q, hq0, hq⟩
  exact hgL.restrictScalars F1

end AlgIndep
#print axioms AlgIndep.transcendental_over_e
#print axioms AlgIndep.irrational_or_algIndep
#print axioms AlgIndep.transfer
