# Round 4 (1 Dec 2026): two more kill-tests, nothing live

**Branch 1: enlarge to ⟨1, e, π, eπ⟩, then collapse into powers of e (`typeI.py`).**
- The idea is sound as a criterion. Under π + e = r, a form in (1, e, π, eπ) becomes a form in (1, e, e²), where Hermite-type lower bounds of about H^(−2−ε) hold. So explicit integer forms with |L| < H^(−2−η) would give a contradiction; the generic optimum is H^(−3). For (1, e, π) the threshold is exponent 1, with generic optimum 2.
- Measured exponent η = −log|L|/log H for type-I Hermite–Padé forms at z = 1:
  - control (1, e, e²): η ≈ +1.87
  - control (1, e, e², e³): η ≈ +1.8 and rising
  - mixed (1, e, π/4): η = −0.63 → −0.90 (n = 4..20)
  - mixed (1, e, π/4, eπ/4): η = −0.58 → −0.87 (n = 4..16)
- The mixed forms are not small at all; log H grows like 3.8·n². Adding eπ changes nothing.
- The natural single integrals that contain both constants (Fourier/residue kernels) give only products π·(form in powers of 1/e), whose exponent never exceeds that of the factors.

**ChatGPT's iterated exponential F(z) = exp(ib(eᶻ−1) + i(b−a)z) (`fcheck.py`).**
- Confirmed: F(1) = exp(i(be − a)), and the congruence A_{n+p} ≡ A_{n+1} + ib·A_n (mod p) for p ≡ 1 mod 4 (tested for 3 pairs (a,b), 11 primes, n < 40).
- Decoy: let c_n be the factorial-base digits of a/b − π (integers, 0 ≤ c_n < n) and g(z) = Σ c_n zⁿ/n!. Then g is entire with integer derivatives at 0, |g(z)| ≤ |z|e^|z|, and g(1) = a/b − π exactly, so exp(i(b·g(1) − a)) = (−1)^b (checked to 280 digits).
- The proposed architecture (Constraint A, Constraint B, Schwarz bound S) uses only integrality of Taylor coefficients and growth, which g shares with eᶻ. For g its conclusion is false. So "S > 0 with C_N ≠ 0" cannot follow from those ingredients.
- The zero estimate is hidden in C_N ≠ 0: Siegel's lemma does give small solutions with S > 0, but for the decoy (and under the hypothesis) every such solution has C_N = 0.
- The congruence gives no lever: under the hypothesis the integer tails N!·(F(1) − partial sum) exist by an explicit formula, so no integrality condition is violated.
