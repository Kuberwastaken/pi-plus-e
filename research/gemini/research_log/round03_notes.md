# Round 3 (1 Dec 2026): inline kill-tests, nothing live

**Checks on the e-side theory (numerical only, not yet in Lean)**
- Closed form for the extremal witness of `gap_quarter`: x* = (e√π/4)·erf(1) − (e−1)/2 = ½∫₀¹ eᵗ(e^{t(1−t)} − 1) dt. Agrees with the recurrence value to 120 digits (`t1.py`).
- Spectrum: limsup n‖B_n·(m·x*)‖ ≈ m/4 for m = 1..6, consistent with the claim that finite values are multiples of 1/4.
- Digit dictionary: for integer "digits" r_n, the recurrence k_{n+1} = (4n+2)k_n + k_{n−1} + r_n gives lim k_n/B_n = ½ Σ r_n J_n/n!, with J_n = ∫₀¹ (t(1−t))ⁿ eᵗ dt. Checked to 76 digits on random digits.

**Mixed-determinant experiment (`mixdet.py`)**, modelled on the determinant method of OpenAI's "Catalan's constant is irrational" preprint (24 Sept 2026).
- Kernels: eʸ dy and dy/(2√y(1+y)) on [0,1]. Rows are integer polynomials of degree < 2n chosen so every entry lies in ℚ + ℚ(e+π).
- By duality the n×n mixed determinant is the 2n×2n determinant det[ D_{k+j} − κ | κθ − (k+j)! − 4κ s_{k+j} ], linear in θ = e + π (D = derangement numbers, s = Leibniz partial sums).
- δ is defined by |θ − P/Q| = Q^(−1−δ) for the primitive integer form Qθ − P; a proof needs δ > 0.
- Controls: log(1+1/a) gives δ = +0.4 to +0.7; π/4 alone is marginal (δ ≈ 0); π + log 2 with the plain Hankel matrix gives δ ≈ −0.9.
- Mixed e + π: δ falls from −0.92 (n = 4) to −0.967 (n = 16), and log|Q|/n² keeps growing (4.1 → 5.8).
- Reading: the e-rows put heights on the n²·log n scale while the Vandermonde saving is on the n² scale. This is a mismatch of scales, not of constants.

**PSLQ probe.** At 400 digits, e and π+e against 12 G-values gave only candidates with ~24-digit coefficients, the size at which chance relations appear. Not re-checked at higher precision.
