# Experiments

Scripts and their saved outputs, grouped by kind of attack. Each sub-folder is named after the round that
produced it. `../ATTEMPTS.md` says what each one tested and what came out; `../notes/RoundNN.md` has the
reasoning written at the time.

| Folder | Contents |
|---|---|
| `01-denominator-frontiers/` | witness generators for the Lean ladder; Arb/LLL frontiers for linear and polynomial relations |
| `02-mixed-pade-and-determinants/` | mixed Hermite–Padé forms, π-only controls, explicit families, the interpolation-determinant audit, Catalan-type determinants |
| `03-positive-kernel-certificates/` | the certificate programme of Rounds 11–15 (`Round11` … `Round14` keep their names because the scripts import each other by relative path) |
| `04-criteria-and-pattern-hunts/` | pattern mining, the Round 8 audit scripts, limit-point families, Padé numerics |
| `05-e-function-identities/` | identity searches among E-function values, checks of the Fischler–Rivoal and Gaussian-lifting proposals, relation lattices |
| `06-p-adic/` | the 3-adic certificate and Artin–Hasse tests |
| `07-recurrence-and-continued-fraction-searches/` | the three large searches (C programs, run scripts, hit lists, logs) |
| `08-dynamics-and-continued-fraction-of-pi/` | Hurwitz structure of rational translates of e |

Running them: Python 3 with `mpmath`, `sympy` and `python-flint`; C programs with `gcc -O3 -march=native`.
The scripts are kept as they were run. A few carry absolute paths from the project machine
(`/home/claude/...`) or mention the old round-based layout; `../docs/PATHS.md` resolves those. Saved outputs
(`*_out.txt`, `*_output.txt`, `hits*.txt`, `log*.txt`) are the actual runs quoted in the notes.
