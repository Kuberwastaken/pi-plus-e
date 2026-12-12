# Round 10 — the directions that Round 9 closed by argument, now computed

No proof. Every direction from the two outside write-ups has now been taken to its first quantitative test.

| Direction (source) | Test run | Result | Needed |
|---|---|---|---|
| Higher-rank group with CM curve (Neon 1) | `count.py`: interpolation / zero-estimate parameter count, 5 configurations | deficit +1.00 (G_a×G_m), +1.75 (CM factor, 1 parameter), +4.00 (CM, 2 parameters), +2.00 (Tate curve q = 1/e) | deficit < 0 |
| Artin–Hasse / Dwork exponentials (ChatGPT 2) | `ah.py`: AH_3 coefficients, partial sums at z = 1 | 3-integral as promised, but full denominator unchanged (418 digits at order 243) and error only 10^-1.6 (plain exp: below 10^-400) | smaller denominator at equal error |
| Anisotropic forms, degree 0 in e (ChatGPT 3) | `aniso.py`: the explicit integral family W = Σ(−1)^k A_k ρ^(k)/k! with LLL-reduced simultaneous approximations (optimality not proven) | |W(e+π)| = 10^+2.8 (m=4) … 10^+11 (m=12), growing | < 10^(−250·m) |
| E-function identity, wider (Neon 3) | `elift2.py`: A + πB + π²C = 0 over 34 independent values incl. Gaussian points and order-3 systems | shortest vector 10^16.1 vs 10^15.9 by chance: none; control detected | a relation |
| Real zero ⇒ 3-adic zero (ChatGPT 1) | Round9 `padic.py` | false in the same system (cos(G(z))+1: 0 over R, 2 over Q_3) | a comparison theorem |
| Generating function of ⌈m!π⌉ (Neon 2) | nothing to run | the predicted identity only starts beyond degree b > 10^250 | — |

Notes on `count.py`: it is the standard heuristic count (exponents of the box size, logs dropped), not a theorem.
The elliptic factor makes the count worse because each derivative costs one degree in the period ω.
The Tate curve with nome 1/e is the natural curve here (its period lattice is exactly Z + 2πiZ), but its invariants
E_4(1/e), E_6(1/e) enlarge the field, which costs more than the extra functions gain.


> Corrections (Round 11): `aniso.py` uses the first LLL-reduced vector, not a proven optimum; a top coefficient 2B meets the leading-coefficient criterion only if b does not divide 2B; a value below 10^(−250·m) is necessary for the stated bound on b, not sufficient.
