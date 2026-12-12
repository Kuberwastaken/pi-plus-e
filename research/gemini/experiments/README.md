# Computational Experiments & Logged Outputs

All Python scripts and raw outputs from Rounds 1–10, organised by mathematical approach:

- `denominator_ladder/`: Farey approximation scripts (`farey.py`, `piwitness.py`, `gen_lean.py`) and certified witness files (`wit_40.txt` … `wit_500.txt`) backing `PiPlusE/Basic.lean`.
- `pade_and_determinants/`: Rounds 3–6 tests of mixed $E/G$ Hermite–Padé, $1+i\pi$ Padé vs $i\pi$ control, unbalanced degrees, interior evaluation at $z=1/2$, and quadratic slack grids.
- `pattern_mining/`: Round 7 LLL computation of 441 best integer forms $a + b e + c \pi$ up to 330-digit coefficients.
- `e_function_and_lifts/`: Rounds 8–10 searches for Beukers-liftable $E$-function relations (52 independent values, linear & quadratic in $\pi$) and $\operatorname{Ein}$ limit checks.
- `padic_and_artin_hasse/`: Rounds 9–10 verification of the 3-adic counterexample $\cos(G(z))+1$ and Artin–Hasse exponential denominator/error measurements.
- `group_counts_and_audits/`: Round 8 independent audit scripts and Round 10 parameter-count calculations for $\mathbb{G}_a \times \mathbb{G}_m \times E^\natural$ (CM elliptic curve) and Tate curve configurations.
