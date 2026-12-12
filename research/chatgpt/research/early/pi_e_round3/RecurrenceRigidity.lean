import Mathlib

/-! Algebraic core of the recurrence rigidity criterion. This is a draft,
not a kernel verification log. No unfinished declarations are included.
The real-limit proof is given in RESEARCH.md. -/
namespace PiPlusE.Round3

/-- A nonzero integer cannot have absolute value strictly below one. -/
theorem int_zero_of_small (z : ℤ) (h : |(z : ℝ)| < 1) : z = 0 := by
  have h' := abs_lt.mp h
  have hl : (-1 : ℤ) < z := by exact_mod_cast h'.1
  have hu : z < (1 : ℤ) := by exact_mod_cast h'.2
  omega

/-- The forcing term in a rounded recurrence is an integer. This exact
identity is the bridge between the analytic error and the arithmetic gate. -/
theorem rounding_residual (x : ℝ) (a b d p q r c : ℤ)
    (hb : d = c*b+a) :
    ((r-c*q-p : ℤ) : ℝ) =
      (c : ℝ) * ((b : ℝ)*x-(q : ℝ)) +
      ((a : ℝ)*x-(p : ℝ)) - ((d : ℝ)*x-(r : ℝ)) := by
  rw [hb]
  push_cast
  ring

/-- The local rounding gate. If the three weighted errors have total
absolute value less than one, the rounded integers obey the recurrence. -/
theorem rounding_gate (x : ℝ) (a b d p q r c : ℤ)
    (hb : d = c*b+a)
    (h : |(c : ℝ) * ((b : ℝ)*x-(q : ℝ))| +
        |(a : ℝ)*x-(p : ℝ)| + |(d : ℝ)*x-(r : ℝ)| < 1) :
    r = c*q+p := by
  have hz : |((r-c*q-p : ℤ) : ℝ)| < 1 := by
    rw [rounding_residual x a b d p q r c hb]
    calc
      _ = |(c : ℝ) * ((b : ℝ)*x-(q : ℝ)) +
          ((a : ℝ)*x-(p : ℝ)) + (-((d : ℝ)*x-(r : ℝ)))| := by
            ring
      _ ≤ |(c : ℝ) * ((b : ℝ)*x-(q : ℝ)) +
          ((a : ℝ)*x-(p : ℝ))| + |-((d : ℝ)*x-(r : ℝ))| := abs_add_le _ _
      _ ≤ |(c : ℝ) * ((b : ℝ)*x-(q : ℝ))| +
          |(a : ℝ)*x-(p : ℝ)| + |(d : ℝ)*x-(r : ℝ)| := by
            rw [abs_neg]
            exact add_le_add_right (abs_add_le _ _) _
      _ < 1 := h
  have hzero := int_zero_of_small _ hz
  omega

/-- Cramer's rule with determinant ±2: two adjacent integer data fix
half-integral coefficients in the two-dimensional solution space. -/
theorem cramer_doubled (A B a b C d : ℤ)
    (hdet : A*b-B*a=2 ∨ A*b-B*a = -2) :
    ∃ u v : ℤ, 2*C=u*B+v*A ∧ 2*d=u*b+v*a := by
  rcases hdet with h | h
  · refine ⟨A*d-a*C, b*C-B*d, ?_, ?_⟩
    · linear_combination (-C)*h
    · linear_combination (-d)*h
  · refine ⟨-(A*d-a*C), -(b*C-B*d), ?_, ?_⟩
    · linear_combination C*h
    · linear_combination d*h

/-- If the adjacent Padé entries are odd, the two coefficients have
matching parity. This identifies the half-integral lattice exactly. -/
theorem cramer_parity (A B C u v s t : ℤ)
    (hA : A=2*s+1) (hB : B=2*t+1)
    (h : 2*C=u*B+v*A) : 2 ∣ u+v := by
  refine ⟨C-u*t-v*s, ?_⟩
  rw [hA, hB] at h
  linear_combination (-1)*h

/-- Pair data propagate forever under a common second-order recurrence. -/
theorem propagate_pair (A B C k : ℕ → ℤ) (N : ℕ) (u v : ℤ)
    (hA : ∀ n, A (n+2)=k n*A (n+1)+A n)
    (hB : ∀ n, B (n+2)=k n*B (n+1)+B n)
    (hC : ∀ n, C (N+n+2)=k (N+n)*C (N+n+1)+C (N+n))
    (h0 : 2*C N=u*B N+v*A N)
    (h1 : 2*C (N+1)=u*B (N+1)+v*A (N+1)) :
    ∀ n : ℕ, 2*C (N+n)=u*B (N+n)+v*A (N+n) := by
  have hp : ∀ n : ℕ, (2*C (N+n)=u*B (N+n)+v*A (N+n)) ∧
      (2*C (N+n+1)=u*B (N+n+1)+v*A (N+n+1)) := by
    intro n
    induction n with
    | zero => simpa using And.intro h0 h1
    | succ n ih =>
      constructor
      · simpa only [Nat.add_assoc] using ih.2
      · change 2*C (N+(n+1)+1)=u*B (N+(n+1)+1)+v*A (N+(n+1)+1)
        rw [show N+(n+1)+1=N+n+2 by omega, hC n, hB (N+n), hA (N+n)]
        linear_combination (k (N+n))*ih.2 + ih.1
  intro n
  exact (hp n).1

/-- The determinant of adjacent recurrence vectors changes sign. -/
theorem det_flip (A B a b c : ℤ) :
    (c*A+a)*B-(c*B+b)*A = -(A*b-B*a) := by ring

/-- Inhomogeneous numerator recurrence: exact change of the cross-product
with the denominator solution. Used in the sharpness construction. -/
theorem forced_det (C D B E c m : ℤ) :
    (c*C+D+m)*B-C*(c*B+E)= -(C*E-D*B)+m*B := by ring

#print axioms int_zero_of_small
#print axioms rounding_residual
#print axioms rounding_gate
#print axioms cramer_doubled
#print axioms cramer_parity
#print axioms propagate_pair
#print axioms det_flip
#print axioms forced_det

end PiPlusE.Round3
