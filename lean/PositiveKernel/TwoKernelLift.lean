/-
# Round 15: sharp lifting for the two-kernel family (the converse direction), machine-checked

Two-kernel family (coordinator's `TwoKernel.W`, copied in Part 0):
  W(t) = e^t·(q + H(t) + H'(t)) + 2q·t(1−t)²/(1+t²),   ∫₀¹ W = q(π+e−4) + e·H(1) − H(0).

Proved here (no `sorry`; axioms propext, Classical.choice, Quot.sound):

* (a) `TwoKernel.exists_int_poly_near` : a continuous f on [0,1] vanishing on [0,δ₀] ∪ [1−δ₀,1] is a
      uniform limit of integer-coefficient polynomials (Kakeya-type core lemma).
* (b) `TwoKernel.round_poly`, `TwoKernel.exists_int_poly_C1` : weighted C¹ version.  With w = t(1−t):
      every real polynomial P, and every ρ with continuous derivative σ on [0,1], has R ∈ ℤ[X] with
      w³|R − ρ| ≤ ε and w³|R' − σ| ≤ ε on [0,1].
      Route: Weierstrass (Mathlib) for σ, a polynomial antiderivative, then degree elevation by
      (X + (1−X))^M and rounding of the coefficients in the basis X^j (1−X)^(N−j); the rounding error is
      controlled by  t(1−t)^n ≤ 1/n  (Bernoulli), so the weight w³ replaces "vanishing near the ends".
* (d) `TwoKernel.exists_pos_small` : SHARP LIFTING.  For all integers q, m with δ = q(π+e−4) − m > 0 and
      all η > 0 there is H ∈ ℤ[X], H(0) = m, H(1) = 0, with 0 < W on (0,1) and W ≤ δ + η on [0,1].
      No divisibility condition on q is used (the brief's 4 ∣ q is not needed, nor is 2 ∣ q).
* (c) `TwoKernel.small_of_irrational_of_lifting` : lifting statement ⇒ (irrational ⇒ small positive
      members), via density of {kθ − j} (`AddSubgroup.dense_or_cyclic`).
* `TwoKernel.iff` : Irrational (π + e) ↔ ∀ ε > 0, ∃ q ∈ 4ℤ, H ∈ ℤ[X], H(1) = 0, 0 < W on (0,1), W ≤ ε.

This is an EQUIVALENCE.  It does NOT prove that π + e is irrational: the family carries exactly the
information "q(π+e−4) − m is small and positive" and nothing else.

Proof of (d), as formalised (differs from the informal sketch in steps 2–3):
 1. H0 ∈ ℤ[X] with jets H0(0)=m, H0'(0)=−q−m, H0''(0)=2c, H0(1)=0, H0'(1)=−q, H0''(1)=2d, where the
    integers c, d are chosen so that s0 = q−m+2c > 0, s1 = q−2d > 0.  Then W0(0)=W0(1)=0, W0'(0)=s0,
    W0'(1)=−s1·e, hence c0·min(t,1−t) ≤ W0 ≤ C0·min(t,1−t) near the end points.
 2. Target W* = θ·W0 + (1−θ)·λ with a continuous cut-off θ (=1 within a of the ends, =0 beyond 2a) and
    the constant λ fixed by ∫W* = δ.  So c = W* − W0 vanishes near the ends and has integral 0.
 3. Ψ = ∫₀ᵗ c vanishes near both ends, so ρ = Ψ/(e^t w⁵) is C¹ on ℝ and (e^t w⁵ ρ)' = c.
 4. R ∈ ℤ[X] from (b); H = H0 + w⁵R.  Then |W − W*| ≤ 21·ε₁·w, W* ≥ μ·w, W* ≤ δ + η/2.

Imports `Mathlib.Topology.ContinuousMap.Weierstrass`, which is not in the shared prebuilt tree; compile
with `r15/lift/leanl` (see NOTES.md), or after building that module.
-/
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Algebra.Order.Archimedean

open Real intervalIntegral Polynomial Set

/-! ## Part 0. Copied verbatim from the coordinator's `r15/mine/TwoKernel.lean` (easy direction).
Not redone here; delete this part when merging with that file. -/

namespace PosKernel
theorem irrational_of_pos_small_forms (θ : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ q n : ℤ, 0 < (q:ℝ) * θ + n ∧ (q:ℝ) * θ + n ≤ ε) : Irrational θ := by
  rintro ⟨r, rfl⟩
  have hb : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  obtain ⟨q, n, hpos, hle⟩ := h (1 / (2 * r.den)) (by positivity)
  have hr : (r.den : ℝ) * (r : ℝ) = r.num := by
    rw [Rat.cast_def]; field_simp
  have hint : (r.den : ℝ) * ((q:ℝ) * (r:ℝ) + n) = ((q * r.num + n * r.den : ℤ) : ℝ) := by
    push_cast; linear_combination (q:ℝ) * hr
  have h1 : (0:ℝ) < ((q * r.num + n * r.den : ℤ) : ℝ) := by rw [← hint]; positivity
  have h2 : ((q * r.num + n * r.den : ℤ) : ℝ) < 1 := by
    rw [← hint]
    calc (r.den : ℝ) * ((q:ℝ) * (r:ℝ) + n) ≤ (r.den : ℝ) * (1 / (2 * r.den)) :=
          mul_le_mul_of_nonneg_left hle hb.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have h1' : (0:ℤ) < q * r.num + n * r.den := by exact_mod_cast h1
  have h2' : q * r.num + n * r.den < 1 := by exact_mod_cast h2
  omega
end PosKernel

namespace TwoKernel

/-- The two-kernel integrand. -/
noncomputable def W (q : ℝ) (H : ℝ[X]) (t : ℝ) : ℝ :=
  rexp t * (q + H.eval t + (derivative H).eval t) + 2 * q * t * (1 - t) ^ 2 / (1 + t ^ 2)

theorem continuous_W (q : ℝ) (H : ℝ[X]) : Continuous (W q H) := by
  unfold W
  refine (Real.continuous_exp.mul ((continuous_const.add H.continuous).add
    (derivative H).continuous)).add ?_
  exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)

/-- Universal identity: no condition on `q`, `H`. -/
theorem integral_W (q : ℝ) (H : ℝ[X]) :
    (∫ t in (0:ℝ)..1, W q H t) = q * (π + rexp 1 - 4) + rexp 1 * H.eval 1 - H.eval 0 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun t : ℝ => rexp t * (q + H.eval t) + q * (t ^ 2 - 4 * t + 4 * Real.arctan t))
      (W q H t) t := by
    intro t _
    have h1 := (Real.hasDerivAt_exp t).fun_mul ((hasDerivAt_const t q).fun_add (H.hasDerivAt t))
    have h2 := ((((hasDerivAt_id t).fun_pow 2).fun_sub ((hasDerivAt_id t).const_mul 4)).fun_add
      ((Real.hasDerivAt_arctan t).const_mul 4)).const_mul q
    refine (h1.fun_add h2).congr_deriv ?_
    have hne : (1 + t ^ 2) ≠ 0 := by positivity
    simp only [W, id]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hd ((continuous_W q H).intervalIntegrable _ _)]
  simp [Real.arctan_one, Real.arctan_zero]
  ring

/-- **Two-kernel criterion** (the easy direction of ChatGPT's Round-15 equivalence). -/
theorem irrational_pi_add_e_of_two_kernel
    (h : ∀ ε : ℝ, 0 < ε → ∃ (q : ℤ) (H : ℤ[X]), H.eval 1 = 0 ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < W q (H.map (Int.castRingHom ℝ)) t) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, W q (H.map (Int.castRingHom ℝ)) t ≤ ε)) :
    Irrational (π + rexp 1) := by
  apply PosKernel.irrational_of_pos_small_forms
  intro ε hε
  obtain ⟨q, H, hH1, hpos, hle⟩ := h ε hε
  set Hr : ℝ[X] := H.map (Int.castRingHom ℝ) with hHr
  have hc := continuous_W (q:ℝ) Hr
  have hIpos : 0 < ∫ t in (0:ℝ)..1, W q Hr t :=
    intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _) hpos one_pos
  have hIle : (∫ t in (0:ℝ)..1, W q Hr t) ≤ ε := by
    have hmono := integral_mono_on (a := (0:ℝ)) (b := 1) zero_le_one (hc.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := MeasureTheory.volume)) (fun t ht => hle t ht)
    simpa using hmono
  have e1 : Hr.eval 1 = 0 := by
    have := Polynomial.eval_one_map (Int.castRingHom ℝ) H
    rw [hHr, this, hH1]; simp
  have e0 : Hr.eval 0 = ((H.eval 0 : ℤ) : ℝ) := by
    rw [hHr, Polynomial.eval_zero_map]; simp
  refine ⟨q, -(4 * q + H.eval 0), ?_⟩
  have hform : (q:ℝ) * (π + rexp 1) + ((-(4 * q + H.eval 0) : ℤ) : ℝ)
      = ∫ t in (0:ℝ)..1, W q Hr t := by
    rw [integral_W, e1, e0]; push_cast; ring
  rw [hform]
  exact ⟨hIpos, hIle⟩


/-! ## Part 1. Weighted integer approximation -/

lemma mul_one_sub_pow_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    t * (1 - t) ^ n ≤ 1 / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : 1 + (n:ℝ) * t ≤ (1 + t) ^ n := one_add_mul_le_pow (by linarith) n
  have h2 : (1 - t) ^ n * (1 + t) ^ n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : (0:ℝ) ≤ (1 - t) ^ n := pow_nonneg (by linarith) n
  have h4 := mul_le_mul_of_nonneg_right h1 h3
  have h3' : (1 - t) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [le_div_iff₀ hn']
  nlinarith

lemma term_bound_aux {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 - s) {n : ℕ} (hn : 1 ≤ n) {α β : ℕ}
    (h : 3 * n ≤ α + β) : (s * (1 - s)) ^ 3 * (s ^ α * (1 - s) ^ β) ≤ 1 / (n:ℝ) ^ 3 := by
  have hs1 : s ≤ 1 := by linarith
  have h1s : 0 ≤ 1 - s := by linarith
  have h1s' : 1 - s ≤ 1 := by linarith
  have hw : 0 ≤ s * (1 - s) := mul_nonneg hs0 h1s
  have hA : s ^ α * (1 - s) ^ β ≤ (1 - s) ^ (3 * n) := by
    calc s ^ α * (1 - s) ^ β ≤ (1 - s) ^ α * (1 - s) ^ β :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hs α) (pow_nonneg h1s β)
      _ = (1 - s) ^ (α + β) := (pow_add _ _ _).symm
      _ ≤ (1 - s) ^ (3 * n) := pow_le_pow_of_le_one h1s h1s' h
  have hB := mul_one_sub_pow_le hs0 hs1 hn
  have hB0 : 0 ≤ s * (1 - s) ^ n := mul_nonneg hs0 (pow_nonneg h1s n)
  calc (s * (1 - s)) ^ 3 * (s ^ α * (1 - s) ^ β)
      ≤ (s * (1 - s)) ^ 3 * (1 - s) ^ (3 * n) := mul_le_mul_of_nonneg_left hA (pow_nonneg hw 3)
    _ = (s * (1 - s) ^ n) ^ 3 * (1 - s) ^ 3 := by ring
    _ ≤ (1 / n) ^ 3 * 1 :=
        mul_le_mul (pow_le_pow_left₀ hB0 hB 3) (pow_le_one₀ h1s h1s') (pow_nonneg h1s 3) (by positivity)
    _ = 1 / (n:ℝ) ^ 3 := by ring

lemma term_bound {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {α β : ℕ}
    (h : 3 * n ≤ α + β) : (t * (1 - t)) ^ 3 * (t ^ α * (1 - t) ^ β) ≤ 1 / (n:ℝ) ^ 3 := by
  rcases le_total t (1 - t) with h' | h'
  · exact term_bound_aux ht.1 h' hn h
  · have := term_bound_aux (s := 1 - t) (by linarith [ht.2]) (by linarith) hn (α := β) (β := α)
      (by omega)
    have e : 1 - (1 - t) = t := by ring
    rw [e] at this
    calc (t * (1 - t)) ^ 3 * (t ^ α * (1 - t) ^ β) = ((1 - t) * t) ^ 3 * ((1 - t) ^ β * t ^ α) := by ring
      _ ≤ _ := this

lemma basis_val {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {a b : ℕ}
    (h : 3 * n ≤ a + b) :
    |(t * (1 - t)) ^ 3 * (X ^ a * (1 - X) ^ b : ℝ[X]).eval t| ≤ 1 / (n:ℝ) ^ 3 := by
  have e : (X ^ a * (1 - X) ^ b : ℝ[X]).eval t = t ^ a * (1 - t) ^ b := by simp
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  rw [e, abs_of_nonneg]
  · exact term_bound ht hn h
  · exact mul_nonneg (pow_nonneg (mul_nonneg ht.1 h1t) 3)
      (mul_nonneg (pow_nonneg ht.1 a) (pow_nonneg h1t b))

lemma basis_deriv {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {a b : ℕ}
    (h : 3 * n + 1 ≤ a + b) :
    |(t * (1 - t)) ^ 3 * (derivative (X ^ a * (1 - X) ^ b : ℝ[X])).eval t|
      ≤ ((a:ℝ) + b) / (n:ℝ) ^ 3 := by
  have hd : (derivative (X ^ a * (1 - X) ^ b : ℝ[X])).eval t
      = a * (t ^ (a - 1) * (1 - t) ^ b) - b * (t ^ a * (1 - t) ^ (b - 1)) := by
    simp [derivative_mul, derivative_pow]
    ring
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  have hw3 : 0 ≤ (t * (1 - t)) ^ 3 := pow_nonneg (mul_nonneg ht.1 h1t) 3
  have h1 := term_bound ht hn (α := a - 1) (β := b) (by omega)
  have h2 := term_bound ht hn (α := a) (β := b - 1) (by omega)
  have h1' : 0 ≤ (t * (1 - t)) ^ 3 * (t ^ (a - 1) * (1 - t) ^ b) :=
    mul_nonneg hw3 (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg h1t _))
  have h2' : 0 ≤ (t * (1 - t)) ^ 3 * (t ^ a * (1 - t) ^ (b - 1)) :=
    mul_nonneg hw3 (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg h1t _))
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have e : (t * (1 - t)) ^ 3 * (a * (t ^ (a - 1) * (1 - t) ^ b) - b * (t ^ a * (1 - t) ^ (b - 1)))
      = a * ((t * (1 - t)) ^ 3 * (t ^ (a - 1) * (1 - t) ^ b))
        - b * ((t * (1 - t)) ^ 3 * (t ^ a * (1 - t) ^ (b - 1))) := by ring
  have k1 := mul_le_mul_of_nonneg_left h1 ha
  have k2 := mul_le_mul_of_nonneg_left h2 hb
  have k1' := mul_nonneg ha h1'
  have k2' := mul_nonneg hb h2'
  have hn3 : (0:ℝ) < (n:ℝ) ^ 3 := by positivity
  rw [hd, e, add_div, abs_le]
  have q1 : (a:ℝ) * (1 / (n:ℝ) ^ 3) = a / (n:ℝ) ^ 3 := by ring
  have q2 : (b:ℝ) * (1 / (n:ℝ) ^ 3) = b / (n:ℝ) ^ 3 := by ring
  rw [q1] at k1; rw [q2] at k2
  have p1 : (0:ℝ) ≤ a / (n:ℝ) ^ 3 := by positivity
  have p2 : (0:ℝ) ≤ b / (n:ℝ) ^ 3 := by positivity
  constructor <;> linarith

lemma sum_bound (S : Finset ℕ) (e : ℕ → ℝ) (he : ∀ l, |e l| ≤ 1) (B : ℕ → ℝ[X]) (t x b : ℝ)
    (hb : ∀ l ∈ S, |x * (B l).eval t| ≤ b) :
    |x * (∑ l ∈ S, C (e l) * B l).eval t| ≤ S.card * b := by
  rw [eval_finsetSum, Finset.mul_sum]
  calc |∑ l ∈ S, x * (C (e l) * B l).eval t| ≤ ∑ l ∈ S, |x * (C (e l) * B l).eval t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ S, b := Finset.sum_le_sum (fun l hl => by
        rw [eval_mul, eval_C, mul_left_comm, abs_mul]
        calc |e l| * |x * (B l).eval t| ≤ 1 * b :=
              mul_le_mul (he l) (hb l hl) (abs_nonneg _) zero_le_one
          _ = b := one_mul b)
    _ = S.card * b := by simp [nsmul_eq_mul]

lemma round_monomial (c : ℝ) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℤ[X], ∀ t ∈ Icc (0:ℝ) 1,
      |(t * (1 - t)) ^ 3 * (R.map (Int.castRingHom ℝ) - C c * X ^ i).eval t| ≤ ε ∧
      |(t * (1 - t)) ^ 3 * (derivative (R.map (Int.castRingHom ℝ) - C c * X ^ i)).eval t| ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (5 * ((i:ℝ) + 4) / ε)
  have hn0 : (0:ℝ) < n := lt_trans (by positivity) hn
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hnε : 5 * ((i:ℝ) + 4) < ε * n := by rw [div_lt_iff₀ hε] at hn; linarith
  set M := 3 * n + 1 with hM
  let e : ℕ → ℝ := fun l => (⌊c * (M.choose l)⌋ : ℝ) - c * M.choose l
  have he : ∀ l, |e l| ≤ 1 := fun l => by
    have h1 := Int.floor_le (c * (M.choose l))
    have h2 := Int.lt_floor_add_one (c * (M.choose l))
    rw [abs_le]; constructor <;> simp only [e] <;> linarith
  let B : ℕ → ℝ[X] := fun l => X ^ (i + l) * (1 - X) ^ (M - l)
  refine ⟨∑ l ∈ Finset.range (M + 1), C ⌊c * (M.choose l)⌋ * (X ^ (i + l) * (1 - X) ^ (M - l)), ?_⟩
  have hE : (∑ l ∈ Finset.range (M + 1),
        C ⌊c * (M.choose l)⌋ * (X ^ (i + l) * (1 - X) ^ (M - l)) : ℤ[X]).map (Int.castRingHom ℝ)
        - C c * X ^ i = ∑ l ∈ Finset.range (M + 1), C (e l) * B l := by
    have h1 : (C c * X ^ i : ℝ[X]) = ∑ l ∈ Finset.range (M + 1), C (c * M.choose l) * B l := by
      have h0 : (1 : ℝ[X]) = (X + (1 - X)) ^ M := by simp
      calc (C c * X ^ i : ℝ[X]) = C c * X ^ i * (X + (1 - X)) ^ M := by rw [← h0, mul_one]
        _ = _ := by
          rw [add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [B, map_mul, map_natCast, pow_add]
          ring
    rw [h1, Polynomial.map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [e, B, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, map_sub, eq_intCast]
    simp [sub_mul]
  intro t ht
  rw [hE]
  have hn3 : (0:ℝ) < (n:ℝ) ^ 3 := by positivity
  have hcard : ((Finset.range (M + 1)).card : ℝ) = 3 * n + 2 := by
    simp [hM]; ring
  constructor
  · have := sum_bound (Finset.range (M + 1)) e he B t ((t * (1 - t)) ^ 3) (1 / (n:ℝ) ^ 3)
      (fun l hl => basis_val ht hn1 (by rw [Finset.mem_range] at hl; omega))
    refine this.trans ?_
    rw [hcard, mul_one_div, div_le_iff₀ hn3]
    nlinarith [mul_pos hn0 hn0, mul_pos (mul_pos hn0 hn0) hn0, Nat.cast_nonneg (α := ℝ) i]
  · rw [derivative_sum]
    simp only [derivative_C_mul]
    have := sum_bound (Finset.range (M + 1)) e he (fun l => derivative (B l)) t ((t * (1 - t)) ^ 3)
      (((i:ℝ) + M) / (n:ℝ) ^ 3)
      (fun l hl => by
        rw [Finset.mem_range] at hl
        refine (basis_deriv ht hn1 (a := i + l) (b := M - l) (by omega)).trans ?_
        have : ((i + l : ℕ) : ℝ) + ((M - l : ℕ) : ℝ) = (i:ℝ) + M := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [this])
    refine this.trans ?_
    rw [hcard, ← mul_div_assoc, div_le_iff₀ hn3]
    have hMr : (M:ℝ) = 3 * n + 1 := by simp [hM]
    rw [hMr]
    have h5 : (3 * (n:ℝ) + 2) ≤ 5 * n := by linarith
    have h6 : (i:ℝ) + (3 * n + 1) ≤ (i + 4) * n := by
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
    calc (3 * (n:ℝ) + 2) * ((i:ℝ) + (3 * n + 1)) ≤ (5 * n) * ((i + 4) * n) :=
          mul_le_mul h5 h6 (by positivity) (by positivity)
      _ = (5 * ((i:ℝ) + 4)) * n * n := by ring
      _ ≤ (ε * n) * n * n := by gcongr
      _ = ε * (n:ℝ) ^ 3 := by ring

/-- Weighted `C¹` rounding: every real polynomial is, in the weight `(t(1-t))³`, within `ε` of an
integer polynomial, simultaneously for values and first derivatives. -/
lemma round_poly (P : ℝ[X]) : ∀ ε : ℝ, 0 < ε → ∃ R : ℤ[X], ∀ t ∈ Icc (0:ℝ) 1,
      |(t * (1 - t)) ^ 3 * (R.map (Int.castRingHom ℝ) - P).eval t| ≤ ε ∧
      |(t * (1 - t)) ^ 3 * (derivative (R.map (Int.castRingHom ℝ) - P)).eval t| ≤ ε := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    intro ε hε
    obtain ⟨R1, h1⟩ := hp (ε / 2) (half_pos hε)
    obtain ⟨R2, h2⟩ := hq (ε / 2) (half_pos hε)
    refine ⟨R1 + R2, fun t ht => ?_⟩
    have e : (R1 + R2).map (Int.castRingHom ℝ) - (p + q)
        = (R1.map (Int.castRingHom ℝ) - p) + (R2.map (Int.castRingHom ℝ) - q) := by
      rw [Polynomial.map_add]; ring
    rw [e, derivative_add, eval_add, eval_add, mul_add, mul_add]
    exact ⟨(abs_add_le _ _).trans (by linarith [(h1 t ht).1, (h2 t ht).1]),
      (abs_add_le _ _).trans (by linarith [(h1 t ht).2, (h2 t ht).2])⟩
  | monomial n a =>
    intro ε hε
    rw [← C_mul_X_pow_eq_monomial]
    exact round_monomial a n hε

lemma exists_antideriv (Q : ℝ[X]) : ∃ P : ℝ[X], derivative P = Q ∧ P.eval 0 = 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P1, h1, h1'⟩ := hp
    obtain ⟨P2, h2, h2'⟩ := hq
    exact ⟨P1 + P2, by rw [derivative_add, h1, h2], by simp [h1', h2']⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_, by simp [eval_monomial]⟩
    rw [derivative_monomial]
    have : a / ((n:ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = a := by
      push_cast; field_simp
    rw [this, Nat.add_sub_cancel]

/-- **(b) Weighted `C¹` approximation by integer polynomials.**  If `ρ` has continuous derivative `σ`
on `[0,1]`, then some `R ∈ ℤ[X]` satisfies `w³|R - ρ| ≤ ε` and `w³|R' - σ| ≤ ε` on `[0,1]`, `w = t(1-t)`. -/
theorem exists_int_poly_C1 (ρ σ : ℝ → ℝ)
    (hρ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt ρ (σ t) (Icc 0 1) t)
    (hσ : ContinuousOn σ (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℤ[X], ∀ t ∈ Icc (0:ℝ) 1,
      |(t * (1 - t)) ^ 3 * ((R.map (Int.castRingHom ℝ)).eval t - ρ t)| ≤ ε ∧
      |(t * (1 - t)) ^ 3 * ((derivative (R.map (Int.castRingHom ℝ))).eval t - σ t)| ≤ ε := by
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 1 σ hσ (ε / 2) (half_pos hε)
  obtain ⟨P0, hP0, hP00⟩ := exists_antideriv Q
  set P := P0 + C (ρ 0) with hP
  have hPd : derivative P = Q := by simp [hP, hP0]
  have hP0' : P.eval 0 = ρ 0 := by simp [hP, hP00]
  have hg : ∀ t ∈ Icc (0:ℝ) 1, |P.eval t - ρ t| ≤ ε / 2 := by
    intro t ht
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => P.eval t - ρ t)
      (f' := fun t => Q.eval t - σ t) (C := ε / 2) (a := 0) (b := 1)
      (fun x hx => by
        have := (P.hasDerivWithinAt x (Icc 0 1)).fun_sub (hρ x hx)
        rwa [hPd] at this)
      (fun x hx => by rw [Real.norm_eq_abs]; exact (hQ x (Ico_subset_Icc_self hx)).le) t ht
    simp only [hP0', sub_self, sub_zero, Real.norm_eq_abs] at this
    calc _ ≤ ε / 2 * t := this
      _ ≤ ε / 2 := by nlinarith [ht.1, ht.2]
  obtain ⟨R, hR⟩ := round_poly P (ε / 2) (half_pos hε)
  refine ⟨R, fun t ht => ?_⟩
  have hw0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  have hw1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
  have hw3 : (t * (1 - t)) ^ 3 ≤ 1 := pow_le_one₀ hw0 hw1
  have hw30 : 0 ≤ (t * (1 - t)) ^ 3 := pow_nonneg hw0 3
  obtain ⟨hR1, hR2⟩ := hR t ht
  rw [derivative_sub, eval_sub, hPd] at hR2
  rw [eval_sub] at hR1
  constructor
  · have e : (t * (1 - t)) ^ 3 * ((R.map (Int.castRingHom ℝ)).eval t - ρ t)
        = (t * (1 - t)) ^ 3 * ((R.map (Int.castRingHom ℝ)).eval t - P.eval t)
          + (t * (1 - t)) ^ 3 * (P.eval t - ρ t) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : |(t * (1 - t)) ^ 3 * (P.eval t - ρ t)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_nonneg hw30]
      nlinarith [hg t ht, abs_nonneg (P.eval t - ρ t)]
    linarith
  · have e : (t * (1 - t)) ^ 3 * ((derivative (R.map (Int.castRingHom ℝ))).eval t - σ t)
        = (t * (1 - t)) ^ 3 * ((derivative (R.map (Int.castRingHom ℝ))).eval t - Q.eval t)
          + (t * (1 - t)) ^ 3 * (Q.eval t - σ t) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : |(t * (1 - t)) ^ 3 * (Q.eval t - σ t)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_nonneg hw30]
      nlinarith [(hQ t ht).le, abs_nonneg (Q.eval t - σ t)]
    linarith

/-- **(a) Kakeya-type core lemma.**  A continuous function on `[0,1]` vanishing on
`[0,δ₀] ∪ [1-δ₀,1]` is a uniform limit of integer-coefficient polynomials. -/
theorem exists_int_poly_near (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hf0 : ∀ t ∈ Icc (0:ℝ) 1, (t ≤ δ₀ ∨ 1 - δ₀ ≤ t) → f t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℤ[X], ∀ t ∈ Icc (0:ℝ) 1, |(R.map (Int.castRingHom ℝ)).eval t - f t| ≤ ε := by
  set m₀ := min δ₀ (1 / 2) with hm₀
  have hm0 : 0 < m₀ := lt_min hδ₀ (by norm_num)
  have hm1 : m₀ ≤ 1 / 2 := min_le_right _ _
  have hm2 : m₀ ≤ δ₀ := min_le_left _ _
  set μ₀ := m₀ * (1 - m₀) with hμ₀
  have hμ0 : 0 < μ₀ := mul_pos hm0 (by linarith)
  let g : ℝ → ℝ := fun t => f t / (max (t * (1 - t)) μ₀) ^ 3
  have hmax : ∀ t : ℝ, 0 < max (t * (1 - t)) μ₀ := fun t => lt_max_of_lt_right hμ0
  have hg : ContinuousOn g (Icc 0 1) :=
    hf.div (by fun_prop) (fun t _ => (pow_pos (hmax t) 3).ne')
  have hfg : ∀ t ∈ Icc (0:ℝ) 1, f t = (t * (1 - t)) ^ 3 * g t := by
    intro t ht
    by_cases h : μ₀ ≤ t * (1 - t)
    · simp only [g, max_eq_left h]
      have hne : (t * (1 - t)) ^ 3 ≠ 0 := (pow_pos (lt_of_lt_of_le hμ0 h) 3).ne'
      rw [mul_comm, div_mul_cancel₀ _ hne]
    · have hlt : t * (1 - t) < m₀ * (1 - m₀) := not_le.mp h
      have : t ≤ δ₀ ∨ 1 - δ₀ ≤ t := by
        by_contra hcon
        obtain ⟨h1, h2⟩ := not_or.mp hcon
        nlinarith [not_le.mp h1, not_le.mp h2]
      simp [g, hf0 t ht this]
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg (ε / 2) (half_pos hε)
  obtain ⟨R, hR⟩ := round_poly P (ε / 2) (half_pos hε)
  refine ⟨(X * (1 - X)) ^ 3 * R, fun t ht => ?_⟩
  have hw0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  have hw1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
  have hw3 : (t * (1 - t)) ^ 3 ≤ 1 := pow_le_one₀ hw0 hw1
  have hw30 : 0 ≤ (t * (1 - t)) ^ 3 := pow_nonneg hw0 3
  have h1 := (hR t ht).1
  rw [eval_sub] at h1
  have e : (((X * (1 - X)) ^ 3 * R : ℤ[X]).map (Int.castRingHom ℝ)).eval t - f t
      = (t * (1 - t)) ^ 3 * ((R.map (Int.castRingHom ℝ)).eval t - P.eval t)
        + (t * (1 - t)) ^ 3 * (P.eval t - g t) := by
    rw [hfg t ht]
    simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have : |(t * (1 - t)) ^ 3 * (P.eval t - g t)| ≤ ε / 2 := by
    rw [abs_mul, abs_of_nonneg hw30]
    nlinarith [(hP t ht).le, abs_nonneg (P.eval t - g t)]
  linarith

/-! ## Part 2. The lifting theorem -/

lemma hasDerivAt_W (q : ℝ) (H : ℝ[X]) (t : ℝ) :
    HasDerivAt (W q H)
      (rexp t * (q + H.eval t + 2 * (derivative H).eval t + (derivative (derivative H)).eval t)
        + q * (2 - 8 * t / (1 + t ^ 2) ^ 2)) t := by
  have hne : (1 + t ^ 2) ≠ 0 := by positivity
  have h1 := (Real.hasDerivAt_exp t).fun_mul
    (((hasDerivAt_const t q).fun_add (H.hasDerivAt t)).fun_add ((derivative H).hasDerivAt t))
  have hnum : HasDerivAt (fun t : ℝ => 2 * q * t * (1 - t) ^ 2)
      (2 * q * (1 - t) ^ 2 + 2 * q * t * (2 * (1 - t) * (-1))) t := by
    have := ((hasDerivAt_id' t).const_mul (2 * q)).fun_mul
      (((hasDerivAt_const t (1:ℝ)).fun_sub (hasDerivAt_id' t)).fun_pow 2)
    refine this.congr_deriv ?_
    simp
  have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    have := (hasDerivAt_const t (1:ℝ)).fun_add ((hasDerivAt_id' t).fun_pow 2)
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => 2 * q * t * (1 - t) ^ 2 / (1 + t ^ 2))
      (q * (2 - 8 * t / (1 + t ^ 2) ^ 2)) t := by
    refine (hnum.fun_div hden hne).congr_deriv ?_
    field_simp
    ring
  exact (h1.fun_add h2).congr_deriv (by ring)

/-- Integer Hermite interpolant with prescribed 2-jets at `0` and `1`. -/
noncomputable def H0 (q m c d : ℤ) : ℤ[X] :=
  (C m + C (-q - m) * X + C c * X ^ 2) * (1 - 10 * X ^ 3 + 15 * X ^ 4 - 6 * X ^ 5)
    + (C (-q) * (X - 1) + C d * (X - 1) ^ 2) * (10 * X ^ 3 - 15 * X ^ 4 + 6 * X ^ 5)

lemma H0_eval (q m c d : ℤ) : (H0 q m c d).eval 0 = m ∧ (H0 q m c d).eval 1 = 0 := by
  constructor <;> simp [H0]

lemma H0_jets (q m c d : ℤ) :
    ((H0 q m c d).map (Int.castRingHom ℝ)).eval 0 = m ∧
    ((H0 q m c d).map (Int.castRingHom ℝ)).eval 1 = 0 ∧
    (derivative ((H0 q m c d).map (Int.castRingHom ℝ))).eval 0 = -q - m ∧
    (derivative ((H0 q m c d).map (Int.castRingHom ℝ))).eval 1 = -q ∧
    (derivative (derivative ((H0 q m c d).map (Int.castRingHom ℝ)))).eval 0 = 2 * c ∧
    (derivative (derivative ((H0 q m c d).map (Int.castRingHom ℝ)))).eval 1 = 2 * d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [H0]
  · simp [H0]; norm_num
  · simp [H0, derivative_mul, derivative_pow]
  · simp [H0, derivative_mul, derivative_pow]; ring
  · simp [H0, derivative_mul, derivative_pow]; ring
  · simp [H0, derivative_mul, derivative_pow]; ring

lemma local_bounds_zero {f : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hf : HasDerivAt f s 0) (f0 : f 0 = 0) :
    ∃ r > 0, ∀ t, 0 ≤ t → t < r → s / 2 * t ≤ f t ∧ f t ≤ 2 * s * t := by
  have h := hasDerivAt_iff_isLittleO_nhds_zero.mp hf
  have h' := h.def (half_pos hs)
  rw [Metric.eventually_nhds_iff] at h'
  obtain ⟨r, hr, hr'⟩ := h'
  refine ⟨r, hr, fun t ht0 htr => ?_⟩
  have := hr' (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]; exact htr)
  simp only [zero_add, f0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg ht0] at this
  rw [abs_le] at this
  constructor <;> nlinarith [this.1, this.2]

lemma local_bounds_one {f : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hf : HasDerivAt f (-s) 1) (f1 : f 1 = 0) :
    ∃ r > 0, ∀ t, t ≤ 1 → 1 - t < r → s / 2 * (1 - t) ≤ f t ∧ f t ≤ 2 * s * (1 - t) := by
  have hg : HasDerivAt (fun u : ℝ => f (1 - u)) s 0 := by
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub (hasDerivAt_id' (0:ℝ))
    have hf' : HasDerivAt f (-s) (1 - 0) := by simpa using hf
    have := hf'.comp (0:ℝ) h1
    simpa [Function.comp_def] using this
  obtain ⟨r, hr, h⟩ := local_bounds_zero hs hg (by simpa using f1)
  refine ⟨r, hr, fun t ht htr => ?_⟩
  have := h (1 - t) (by linarith) htr
  simpa using this


/-- Real target: a continuous correction `c`, supported in `[a, 1-a]`, of integral zero, such that
`W0 + c` is squeezed between `μ·t(1-t)` and `δ + η/2`. -/
lemma exists_target (W0 : ℝ → ℝ) (hW0 : Continuous W0) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hint : ∫ t in (0:ℝ)..1, W0 t = δ) {r c0 C0 : ℝ} (hr : 0 < r) (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hloc : ∀ t ∈ Icc (0:ℝ) 1, min t (1 - t) < r →
      c0 * min t (1 - t) ≤ W0 t ∧ W0 t ≤ C0 * min t (1 - t)) :
    ∃ (c : ℝ → ℝ) (a μ : ℝ), Continuous c ∧ 0 < a ∧ 0 < μ ∧
      (∀ t, (t ≤ a ∨ 1 - a ≤ t) → c t = 0) ∧ (∫ t in (0:ℝ)..1, c t = 0) ∧
      ∀ t ∈ Icc (0:ℝ) 1, μ * (t * (1 - t)) ≤ W0 t + c t ∧ W0 t + c t ≤ δ + η / 2 := by
  set a := min (min (r / 4) (1 / 8)) (min (δ / (4 * C0)) (η / (8 * δ + 4 * η))) with ha
  have ha0 : 0 < a := by
    refine lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by positivity))
  have ha1 : a ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have ha2 : a ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have ha3 : a ≤ δ / (4 * C0) := (min_le_right _ _).trans (min_le_left _ _)
  have ha4 : a ≤ η / (8 * δ + 4 * η) := (min_le_right _ _).trans (min_le_right _ _)
  have ha3' : 2 * a * C0 ≤ δ / 2 := by
    rw [le_div_iff₀ (by positivity)] at ha3; linarith
  have ha4' : a * (8 * δ + 4 * η) ≤ η := by rwa [le_div_iff₀ (by positivity)] at ha4
  let d : ℝ → ℝ := fun t => min t (1 - t)
  let θ : ℝ → ℝ := fun t => max 0 (min 1 (2 - d t / a))
  have hθc : Continuous θ := by fun_prop
  have hθ0 : ∀ t, 0 ≤ θ t := fun t => le_max_left _ _
  have hθ1 : ∀ t, θ t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have hθa : ∀ t, d t ≤ a → θ t = 1 := by
    intro t h
    have h1 : d t / a ≤ 1 := by rw [div_le_one ha0]; exact h
    have h2 : (1:ℝ) ≤ 2 - d t / a := by linarith
    simp only [θ, min_eq_left h2]
    exact max_eq_right zero_le_one
  have hθb : ∀ t, 2 * a ≤ d t → θ t = 0 := by
    intro t h
    have h1 : 2 ≤ d t / a := by rw [le_div_iff₀ ha0]; exact h
    have h2 : 2 - d t / a ≤ 0 := by linarith
    simp only [θ]
    exact max_eq_left ((min_le_right _ _).trans h2)
  have hd0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ d t := fun t ht => le_min ht.1 (by linarith [ht.2])
  have hreg : ∀ t ∈ Icc (0:ℝ) 1, d t < 2 * a → c0 * d t ≤ W0 t ∧ W0 t ≤ δ / 2 := by
    intro t ht h
    obtain ⟨h1, h2⟩ := hloc t ht (by show d t < r; linarith)
    refine ⟨h1, h2.trans ?_⟩
    have : C0 * d t ≤ C0 * (2 * a) := mul_le_mul_of_nonneg_left h.le hC0.le
    show C0 * d t ≤ δ / 2
    linarith
  have hθW : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ θ t * W0 t ∧ θ t * W0 t ≤ δ / 2 := by
    intro t ht
    by_cases h : d t < 2 * a
    · obtain ⟨h1, h2⟩ := hreg t ht h
      have hW : 0 ≤ W0 t := le_trans (mul_nonneg hc0.le (hd0 t ht)) h1
      exact ⟨mul_nonneg (hθ0 t) hW, by nlinarith [hθ0 t, hθ1 t]⟩
    · rw [hθb t (not_lt.mp h)]
      simp only [zero_mul, le_refl, true_and]
      positivity
  set I1 := ∫ t in (0:ℝ)..1, θ t * W0 t with hI1
  set I2 := ∫ t in (0:ℝ)..1, (1 - θ t) with hI2
  have hI1a : 0 ≤ I1 := intervalIntegral.integral_nonneg zero_le_one (fun t ht => (hθW t ht).1)
  have hI1b : I1 ≤ δ / 2 := by
    have := intervalIntegral.integral_mono_on (a := (0:ℝ)) (b := 1) zero_le_one
      ((hθc.mul hW0).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := δ / 2))
      (fun t ht => (hθW t ht).2)
    simpa using this
  have hI2a : 1 - 4 * a ≤ I2 := by
    have h1 := intervalIntegral.integral_mono_interval (f := fun t => 1 - θ t)
      (μ := MeasureTheory.volume) (c := 0) (d := 1) (a := 2 * a) (b := 1 - 2 * a)
      (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun t => sub_nonneg.mpr (hθ1 t)))
      ((continuous_const.sub hθc).intervalIntegrable _ _)
    have h2 : ∫ t in (2 * a)..(1 - 2 * a), (1 - θ t) = 1 - 4 * a := by
      have : ∀ t ∈ uIcc (2 * a) (1 - 2 * a), (1 - θ t) = 1 := by
        intro t ht
        rw [uIcc_of_le (by linarith)] at ht
        rw [hθb t (le_min ht.1 (by linarith [ht.2])), sub_zero]
      rw [intervalIntegral.integral_congr this]
      simp
      ring
    linarith
  have hI2pos : 0 < I2 := by linarith
  set lam := (δ - I1) / I2 with hlam
  have hlam0 : 0 < lam := div_pos (by linarith) hI2pos
  have hlam1 : lam ≤ δ + η / 2 := by
    rw [hlam, div_le_iff₀ hI2pos]
    have h1 : δ ≤ (δ + η / 2) * (1 - 4 * a) := by nlinarith
    have h2 : (δ + η / 2) * (1 - 4 * a) ≤ (δ + η / 2) * I2 :=
      mul_le_mul_of_nonneg_left hI2a (by positivity)
    linarith
  refine ⟨fun t => (1 - θ t) * (lam - W0 t), a, min c0 lam, by fun_prop, ha0,
    lt_min hc0 hlam0, ?_, ?_, ?_⟩
  · intro t ht
    have : d t ≤ a := by
      rcases ht with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    simp [hθa t this]
  · have e : ∀ t, (1 - θ t) * (lam - W0 t) = lam * (1 - θ t) - W0 t + θ t * W0 t :=
      fun t => by ring
    simp only [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, hint, ← hI1, ← hI2, hlam]
    · field_simp
      ring
    · exact (continuous_const.mul (continuous_const.sub hθc)).intervalIntegrable _ _
    · exact hW0.intervalIntegrable _ _
    · exact ((continuous_const.mul (continuous_const.sub hθc)).sub hW0).intervalIntegrable _ _
    · exact (hθc.mul hW0).intervalIntegrable _ _
  · intro t ht
    have hw0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    have hwd : t * (1 - t) ≤ d t := by
      show t * (1 - t) ≤ min t (1 - t)
      rw [le_min_iff]; constructor <;> nlinarith [ht.1, ht.2]
    have hw1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
    have e : W0 t + (1 - θ t) * (lam - W0 t) = θ t * W0 t + (1 - θ t) * lam := by ring
    have hμ1 : min c0 lam ≤ c0 := min_le_left _ _
    have hμ2 : min c0 lam ≤ lam := min_le_right _ _
    have hμ0 : 0 < min c0 lam := lt_min hc0 hlam0
    have hB : min c0 lam * (t * (1 - t)) ≤ lam := by nlinarith
    show min c0 lam * (t * (1 - t)) ≤ W0 t + (1 - θ t) * (lam - W0 t) ∧
      W0 t + (1 - θ t) * (lam - W0 t) ≤ δ + η / 2
    rw [e]
    by_cases h : d t < 2 * a
    · obtain ⟨h1, h2⟩ := hreg t ht h
      have hA : min c0 lam * (t * (1 - t)) ≤ W0 t :=
        (mul_le_mul hμ1 hwd hw0 hc0.le).trans h1
      constructor
      · nlinarith [hθ0 t, hθ1 t]
      · nlinarith [hθ0 t, hθ1 t]
    · rw [hθb t (not_lt.mp h)]
      simp only [zero_mul, sub_zero, one_mul, zero_add]
      exact ⟨hB, hlam1⟩

/-- From the correction `c` to a `C¹` function `ρ` with `(eᵗ w⁵ ρ)' = c`, `w = t(1-t)`. -/
lemma exists_rho_sigma (c : ℝ → ℝ) (hc : Continuous c) {a : ℝ} (ha0 : 0 < a)
    (hc0 : ∀ t, (t ≤ a ∨ 1 - a ≤ t) → c t = 0) (hint : ∫ t in (0:ℝ)..1, c t = 0) :
    ∃ ρ σ : ℝ → ℝ, (∀ t, HasDerivAt ρ (σ t) t) ∧ Continuous σ ∧
      ∀ t, rexp t * (t * (1 - t)) ^ 4 *
        (t * (1 - t) * σ t + (t * (1 - t) + 5 * (1 - 2 * t)) * ρ t) = c t := by
  let Ψ : ℝ → ℝ := fun t => ∫ x in (0:ℝ)..t, c x
  have hΨd : ∀ t, HasDerivAt Ψ (c t) t := fun t => (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.mpr fun t => (hΨd t).continuousAt
  have hΨ0 : ∀ t, t ≤ a → Ψ t = 0 := by
    intro t ht
    have : ∀ x ∈ uIcc 0 t, c x = 0 := fun x hx =>
      hc0 x (Or.inl (hx.2.trans (max_le ha0.le ht)))
    show ∫ x in (0:ℝ)..t, c x = 0
    rw [intervalIntegral.integral_congr this]; simp
  have hΨ1 : ∀ t, 1 - a ≤ t → Ψ t = 0 := by
    intro t ht
    have h1 : Ψ t = (∫ x in (0:ℝ)..1, c x) + ∫ x in (1:ℝ)..t, c x :=
      (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)).symm
    have : ∀ x ∈ uIcc 1 t, c x = 0 := fun x hx =>
      hc0 x (Or.inr ((le_min (by linarith) ht).trans hx.1))
    rw [h1, hint, intervalIntegral.integral_congr this]; simp
  let D : ℝ → ℝ := fun t => rexp t * (t * (1 - t)) ^ 5
  let D' : ℝ → ℝ := fun t =>
    rexp t * (t * (1 - t)) ^ 5 + rexp t * (5 * (t * (1 - t)) ^ 4 * (1 - 2 * t))
  have hD : ∀ t, HasDerivAt D (D' t) t := by
    intro t
    have hw : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * t) t := by
      have := (hasDerivAt_id' t).fun_mul ((hasDerivAt_const t (1:ℝ)).fun_sub (hasDerivAt_id' t))
      refine this.congr_deriv ?_
      ring
    exact (Real.hasDerivAt_exp t).fun_mul (hw.fun_pow 5)
  have hDc : Continuous D := by fun_prop
  have hD'c : Continuous D' := by fun_prop
  let ρ : ℝ → ℝ := fun t => Ψ t / D t
  let σ : ℝ → ℝ := fun t => (c t * D t - Ψ t * D' t) / (D t) ^ 2
  have hloc0 : ∀ t, t * (1 - t) = 0 → ∀ᶠ x in nhds t, c x = 0 ∧ Ψ x = 0 := by
    intro t ht
    rcases mul_eq_zero.mp ht with h | h
    · have : Iio a ∈ nhds t := Iio_mem_nhds (by rw [h]; exact ha0)
      filter_upwards [this] with x hx
      exact ⟨hc0 x (Or.inl (le_of_lt hx)), hΨ0 x (le_of_lt hx)⟩
    · have : Ioi (1 - a) ∈ nhds t := Ioi_mem_nhds (by linarith)
      filter_upwards [this] with x hx
      exact ⟨hc0 x (Or.inr (le_of_lt hx)), hΨ1 x (le_of_lt hx)⟩
  refine ⟨ρ, σ, ?_, ?_, ?_⟩
  · intro t
    by_cases hw : t * (1 - t) = 0
    · have hσ : σ t = 0 := by simp [σ, D, hw]
      rw [hσ]
      have : ρ =ᶠ[nhds t] fun _ => (0:ℝ) := by
        filter_upwards [hloc0 t hw] with x hx
        simp [ρ, hx.2]
      exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq this
    · have hDne : D t ≠ 0 := mul_ne_zero (exp_pos t).ne' (pow_ne_zero 5 hw)
      exact (hΨd t).fun_div (hD t) hDne
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases hw : t * (1 - t) = 0
    · have : σ =ᶠ[nhds t] fun _ => (0:ℝ) := by
        filter_upwards [hloc0 t hw] with x hx
        simp [σ, hx.1, hx.2]
      exact (continuousAt_const.congr this.symm)
    · have hDne : D t ≠ 0 := mul_ne_zero (exp_pos t).ne' (pow_ne_zero 5 hw)
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 hDne)
  · intro t
    by_cases hw : t * (1 - t) = 0
    · have : c t = 0 := (hloc0 t hw).self_of_nhds.1
      simp [hw, this]
    · have he : rexp t ≠ 0 := (exp_pos t).ne'
      have ht0 : t ≠ 0 := left_ne_zero_of_mul hw
      have ht1 : 1 - t ≠ 0 := right_ne_zero_of_mul hw
      simp only [ρ, σ, D, D']
      field_simp
      ring

lemma W_add (q : ℝ) (H R : ℝ[X]) (t : ℝ) :
    W q (H + (X * (1 - X)) ^ 5 * R) t = W q H t + rexp t * (t * (1 - t)) ^ 4 *
      (t * (1 - t) * (derivative R).eval t + (t * (1 - t) + 5 * (1 - 2 * t)) * R.eval t) := by
  simp [W, derivative_mul, derivative_pow]
  ring

/-- **(d) Sharp lifting theorem.**  For integers `q, m` with `δ = q(π+e-4) - m > 0` and every `η > 0`
there is `H ∈ ℤ[X]` with `H(0) = m`, `H(1) = 0`, `0 < W` on `(0,1)` and `W ≤ δ + η` on `[0,1]`.
(No divisibility condition on `q` is needed.) -/
theorem exists_pos_small (q m : ℤ) (hδ : 0 < (q:ℝ) * (π + rexp 1 - 4) - m) {η : ℝ} (hη : 0 < η) :
    ∃ H : ℤ[X], H.eval 0 = m ∧ H.eval 1 = 0 ∧
      (∀ t ∈ Ioo (0:ℝ) 1, 0 < W q (H.map (Int.castRingHom ℝ)) t) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        W q (H.map (Int.castRingHom ℝ)) t ≤ (q:ℝ) * (π + rexp 1 - 4) - m + η) := by
  -- Step 1: integer Hermite interpolant with positive endpoint slopes
  obtain ⟨cc, hcc⟩ : ∃ cc : ℤ, cc = |m| + |q| + 1 := ⟨_, rfl⟩
  obtain ⟨dd, hdd⟩ : ∃ dd : ℤ, dd = -|q| - 1 := ⟨_, rfl⟩
  have hs0z : (0:ℤ) < q - m + 2 * cc := by
    linarith [le_abs_self m, neg_abs_le q, abs_nonneg m, abs_nonneg q]
  have hs1z : (0:ℤ) < q - 2 * dd := by
    linarith [neg_abs_le q, abs_nonneg q]
  have hs0 : (0:ℝ) < q - m + 2 * cc := by exact_mod_cast hs0z
  have hs1 : (0:ℝ) < q - 2 * dd := by exact_mod_cast hs1z
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := H0_jets q m cc dd
  obtain ⟨H0r, hH0r⟩ : ∃ H0r : ℝ[X], H0r = (H0 q m cc dd).map (Int.castRingHom ℝ) := ⟨_, rfl⟩
  rw [← hH0r] at j1 j2 j3 j4 j5 j6
  have hW0c : Continuous (W (q:ℝ) H0r) := continuous_W _ _
  have hW00 : W (q:ℝ) H0r 0 = 0 := by simp [W, j1, j3]
  have hW01 : W (q:ℝ) H0r 1 = 0 := by simp [W, j2, j4]
  have hd0 : HasDerivAt (W (q:ℝ) H0r) ((q:ℝ) - m + 2 * cc) 0 :=
    (hasDerivAt_W q H0r 0).congr_deriv (by simp [j1, j3, j5]; ring)
  have hd1 : HasDerivAt (W (q:ℝ) H0r) (-(((q:ℝ) - 2 * dd) * rexp 1)) 1 :=
    (hasDerivAt_W q H0r 1).congr_deriv (by simp [j2, j4, j6]; ring)
  have hint0 : ∫ t in (0:ℝ)..1, W (q:ℝ) H0r t = (q:ℝ) * (π + rexp 1 - 4) - m := by
    rw [integral_W, j1, j2]; ring
  -- Step 2: local two-sided bounds at the endpoints
  have hs1e : 0 < ((q:ℝ) - 2 * dd) * rexp 1 := mul_pos hs1 (exp_pos 1)
  obtain ⟨r0, hr0, hl0⟩ := local_bounds_zero hs0 hd0 hW00
  obtain ⟨r1, hr1, hl1⟩ := local_bounds_one hs1e hd1 hW01
  have hloc : ∀ t ∈ Icc (0:ℝ) 1, min t (1 - t) < min r0 r1 →
      min (((q:ℝ) - m + 2 * cc) / 2) (((q:ℝ) - 2 * dd) * rexp 1 / 2) * min t (1 - t)
        ≤ W (q:ℝ) H0r t ∧
      W (q:ℝ) H0r t ≤ (2 * ((q:ℝ) - m + 2 * cc) + 2 * (((q:ℝ) - 2 * dd) * rexp 1))
        * min t (1 - t) := by
    intro t ht h
    rcases le_total t (1 - t) with h' | h'
    · rw [min_eq_left h'] at h ⊢
      obtain ⟨u1, u2⟩ := hl0 t ht.1 (lt_of_lt_of_le h (min_le_left _ _))
      exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.1) u1,
        u2.trans (by nlinarith [ht.1])⟩
    · rw [min_eq_right h'] at h ⊢
      have h1t : 0 ≤ 1 - t := by linarith [ht.2]
      obtain ⟨u1, u2⟩ := hl1 t ht.2 (lt_of_lt_of_le h (min_le_right _ _))
      exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h1t) u1,
        u2.trans (by nlinarith [h1t])⟩
  -- Step 3: real target and its `C¹` potential
  obtain ⟨c, a, μ, hcc', ha0, hμ, hc0, hcint, hbd⟩ :=
    exists_target (W (q:ℝ) H0r) hW0c hδ hη hint0 (lt_min hr0 hr1)
      (lt_min (half_pos hs0) (half_pos hs1e)) (by positivity) hloc
  obtain ⟨ρ, σ, hρ, hσ, hid⟩ := exists_rho_sigma c hcc' ha0 hc0 hcint
  -- Step 4: weighted `C¹` integer approximation
  have hε1 : 0 < min (μ / 42) (η / 42) := lt_min (by positivity) (by positivity)
  obtain ⟨R, hR⟩ := exists_int_poly_C1 ρ σ (fun t _ => (hρ t).hasDerivWithinAt) hσ.continuousOn hε1
  have hε1μ : 21 * min (μ / 42) (η / 42) ≤ μ / 2 := by
    have := min_le_left (μ / 42) (η / 42); linarith
  have hε1η : 21 * min (μ / 42) (η / 42) ≤ η / 2 := by
    have := min_le_right (μ / 42) (η / 42); linarith
  refine ⟨H0 q m cc dd + (X * (1 - X)) ^ 5 * R, by simp [H0], by simp [H0], ?_⟩
  have hmap : (H0 q m cc dd + (X * (1 - X)) ^ 5 * R).map (Int.castRingHom ℝ)
      = H0r + (X * (1 - X)) ^ 5 * R.map (Int.castRingHom ℝ) := by
    rw [hH0r]; simp
  rw [hmap]
  have key : ∀ t ∈ Icc (0:ℝ) 1,
      |W (q:ℝ) (H0r + (X * (1 - X)) ^ 5 * R.map (Int.castRingHom ℝ)) t - (W (q:ℝ) H0r t + c t)|
        ≤ 21 * min (μ / 42) (η / 42) * (t * (1 - t)) := by
    intro t ht
    obtain ⟨hR1, hR2⟩ := hR t ht
    have hw0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    have hw1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
    have e : W (q:ℝ) (H0r + (X * (1 - X)) ^ 5 * R.map (Int.castRingHom ℝ)) t
          - (W (q:ℝ) H0r t + c t)
        = rexp t * (t * (1 - t)) * ((t * (1 - t)) * ((t * (1 - t)) ^ 3 *
            ((derivative (R.map (Int.castRingHom ℝ))).eval t - σ t))
          + (t * (1 - t) + 5 * (1 - 2 * t)) * ((t * (1 - t)) ^ 3 *
            ((R.map (Int.castRingHom ℝ)).eval t - ρ t))) := by
      rw [W_add]; linear_combination hid t
    have he3 : rexp t ≤ 3 :=
      (exp_le_exp.mpr ht.2).trans (by linarith [Real.exp_one_lt_d9])
    have h6 : |t * (1 - t) + 5 * (1 - 2 * t)| ≤ 6 := by
      rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2]
    have hin : |(t * (1 - t)) * ((t * (1 - t)) ^ 3 *
            ((derivative (R.map (Int.castRingHom ℝ))).eval t - σ t))
          + (t * (1 - t) + 5 * (1 - 2 * t)) * ((t * (1 - t)) ^ 3 *
            ((R.map (Int.castRingHom ℝ)).eval t - ρ t))| ≤ 7 * min (μ / 42) (η / 42) := by
      refine (abs_add_le _ _).trans ?_
      have k1 : |(t * (1 - t)) * ((t * (1 - t)) ^ 3 *
            ((derivative (R.map (Int.castRingHom ℝ))).eval t - σ t))|
          ≤ 1 * min (μ / 42) (η / 42) := by
        rw [abs_mul (t * (1 - t)), abs_of_nonneg hw0]
        exact mul_le_mul hw1 hR2 (abs_nonneg _) zero_le_one
      have k2 : |(t * (1 - t) + 5 * (1 - 2 * t)) * ((t * (1 - t)) ^ 3 *
            ((R.map (Int.castRingHom ℝ)).eval t - ρ t))| ≤ 6 * min (μ / 42) (η / 42) := by
        rw [abs_mul (t * (1 - t) + 5 * (1 - 2 * t))]
        exact mul_le_mul h6 hR1 (abs_nonneg _) (by norm_num)
      linarith
    have hew : 0 ≤ rexp t * (t * (1 - t)) := mul_nonneg (exp_pos t).le hw0
    rw [e, abs_mul (rexp t * (t * (1 - t))), abs_of_nonneg hew]
    have k3 : rexp t * (t * (1 - t)) ≤ 3 * (t * (1 - t)) := mul_le_mul_of_nonneg_right he3 hw0
    have k4 := mul_le_mul k3 hin (abs_nonneg _) (by positivity : (0:ℝ) ≤ 3 * (t * (1 - t)))
    linarith
  constructor
  · intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self ht
    have hw : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    have h1 := mul_le_mul_of_nonneg_right hε1μ hw.le
    have h2 := mul_pos (half_pos hμ) hw
    have hk := (abs_le.mp (key t ht')).1
    have hb := (hbd t ht').1
    linarith only [hk, hb, h1, h2]
  · intro t ht
    have hw0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have hw1 : t * (1 - t) ≤ 1 := by nlinarith only [ht.1, ht.2]
    have h21 : 0 ≤ 21 * min (μ / 42) (η / 42) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hw1 h21
    have hk := (abs_le.mp (key t ht)).2
    have hb := (hbd t ht).2
    linarith only [hk, hb, h1, hε1η]

/-- Kronecker in one variable: an irrational `θ` has arbitrarily small positive forms `kθ - j`. -/
lemma exists_small_pos_form {θ : ℝ} (h : Irrational θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k j : ℤ, 0 < (k:ℝ) * θ - j ∧ (k:ℝ) * θ - j < ε := by
  rcases AddSubgroup.dense_or_cyclic (AddSubgroup.closure {θ, (1:ℝ)}) with hd | ⟨a, ha⟩
  · obtain ⟨x, hxS, hx⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hε)
    rw [SetLike.mem_coe, AddSubgroup.mem_closure_pair] at hxS
    obtain ⟨k, j, hkj⟩ := hxS
    refine ⟨k, -j, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hkj
    push_cast
    rw [sub_neg_eq_add, hkj]
    exact hx
  · exfalso
    have h1 : (1:ℝ) ∈ AddSubgroup.closure {θ, (1:ℝ)} := AddSubgroup.subset_closure (by simp)
    have hθ : θ ∈ AddSubgroup.closure {θ, (1:ℝ)} := AddSubgroup.subset_closure (by simp)
    rw [ha, AddSubgroup.mem_closure_singleton] at h1 hθ
    obtain ⟨k, hk⟩ := h1
    obtain ⟨n, hn⟩ := hθ
    simp only [zsmul_eq_mul] at hk hn
    have hk0 : (k:ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hk
      exact zero_ne_one hk
    apply h
    refine ⟨(n:ℚ) / k, ?_⟩
    push_cast
    rw [← hn, div_eq_iff hk0]
    linear_combination (-(n:ℝ)) * hk

/-- The lifting statement, as a proposition (so that the logical skeleton of the equivalence can be
checked independently of its proof). -/
def LiftingStatement : Prop :=
  ∀ q m : ℤ, 0 < (q:ℝ) * (π + rexp 1 - 4) - m → ∀ η : ℝ, 0 < η →
    ∃ H : ℤ[X], H.eval 0 = m ∧ H.eval 1 = 0 ∧
      (∀ t ∈ Ioo (0:ℝ) 1, 0 < W q (H.map (Int.castRingHom ℝ)) t) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        W q (H.map (Int.castRingHom ℝ)) t ≤ (q:ℝ) * (π + rexp 1 - 4) - m + η)

/-- **(c)** Lifting statement ⇒ (irrationality ⇒ small positive two-kernel members). -/
theorem small_of_irrational_of_lifting (hlift : LiftingStatement)
    (h : Irrational (π + rexp 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ (q : ℤ) (H : ℤ[X]), (4:ℤ) ∣ q ∧ H.eval 1 = 0 ∧
      (∀ t ∈ Ioo (0:ℝ) 1, 0 < W q (H.map (Int.castRingHom ℝ)) t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, W q (H.map (Int.castRingHom ℝ)) t ≤ ε) := by
  intro ε hε
  obtain ⟨k, j, hpos, hlt⟩ := exists_small_pos_form h (ε := ε / 8) (by positivity)
  have hδ : ((4 * k : ℤ) : ℝ) * (π + rexp 1 - 4) - ((4 * j - 16 * k : ℤ) : ℝ)
      = 4 * ((k:ℝ) * (π + rexp 1) - j) := by push_cast; ring
  obtain ⟨H, _, hH1, hHpos, hHle⟩ :=
    hlift (4 * k) (4 * j - 16 * k) (by rw [hδ]; positivity) (ε / 2) (half_pos hε)
  refine ⟨4 * k, H, dvd_mul_right 4 k, hH1, hHpos, fun t ht => (hHle t ht).trans ?_⟩
  rw [hδ]; linarith

theorem liftingStatement : LiftingStatement := fun q m hδ _ hη => exists_pos_small q m hδ hη

/-- **Corollary.**  `π + e` is irrational iff the two-kernel family has arbitrarily small positive
members.  This is an equivalence: it does NOT prove that `π + e` is irrational. -/
theorem iff : Irrational (π + rexp 1) ↔
    ∀ ε : ℝ, 0 < ε → ∃ (q : ℤ) (H : ℤ[X]), (4:ℤ) ∣ q ∧ H.eval 1 = 0 ∧
      (∀ t ∈ Ioo (0:ℝ) 1, 0 < W q (H.map (Int.castRingHom ℝ)) t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, W q (H.map (Int.castRingHom ℝ)) t ≤ ε) := by
  refine ⟨small_of_irrational_of_lifting liftingStatement, fun h => ?_⟩
  refine irrational_pi_add_e_of_two_kernel (fun ε hε => ?_)
  obtain ⟨q, H, _, h1, h2, h3⟩ := h ε hε
  exact ⟨q, H, h1, h2, h3⟩

end TwoKernel

#print axioms TwoKernel.exists_int_poly_near
#print axioms TwoKernel.exists_int_poly_C1
#print axioms TwoKernel.small_of_irrational_of_lifting
#print axioms TwoKernel.exists_pos_small
#print axioms TwoKernel.iff
