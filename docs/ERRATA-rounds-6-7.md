# Round 8 — independent review: errata to Rounds 6-7

An independent reviewer audited the repository. No proof; no real crack found (best: 0.5/10).
Corrections to earlier notes (all confirmed by re-running the reviewer's scripts and compiling `R8.lean`):

1. **Round6 §2 is wrong.** "Trivial baseline η = 1 at every fixed total degree" is false. Pure-e Hermite-Padé forms
   P(e) are admissible for the fixed-degree criterion and reach η → d (`audit1.py`: d=2: 1.89; d=3: 2.14; d=4: 2.33
   at n=80, still rising). The gap between bar and baseline at fixed degree is H^{o(1)}, not H^{d-1}.
2. **"η > d suffices" is ill-posed at finite height.** The usable bar is Mahler's d + c·d²·log(d+1)/log log H.
   The "needed" columns in Round5/Round6 understate it. At d = 1 pure-e convergents show η = 1.005-1.07 and prove nothing.
3. **Round7 §2:** "Dirichlet forces B·ε ≥ …" has the direction wrong (Dirichlet is an upper bound; the lower bound is the
   Hermite-Mahler simultaneous measure, up to ε). Conclusion unchanged.
4. **Round7 §5:** the stated reason ("only direct sums") is not an obstruction: 1 and e are a direct sum and still have
   small forms. What survives is the one-dimensional residue/exactness dichotomy. Two-dimensional integrals produce
   every form in (1, e, π, eπ): no no-go there, only no gain (argued, not run).
5. **`irrational_pi_add_e_of_factorial` (Basic.lean) is needlessly weak.** b = 1 with threshold (m+2)/(m+1)² suffices:
   `R8.irrational_pi_add_e_of_factorial_sharp`.
6. Catalan's constant should be treated as claimed, not settled (Round 7 already says so).

No-gos that survived the attack: E-world cap (parameter count gives 5/3 < 2), μ(π)=2 machinery (needs ν > 2 strictly;
H is the rational-subspace exceptional case of any subspace-type extension), lattice/zero-slack restatements.
Killed this round: Stirling/Binet, Stokes line, Humbert/confluent families, Nesterenko at q = 1/e, multi-exponential
theorems, Beukers lifting (LLL on 20 E-values and their π-multiples: no relation), and the E-function limit
π = 6·Im Ein(m·e^{iπ/6}) + O(e^{-0.87m}) (`elimit.py`: identity verified to 32 digits; evaluation cost at the point m
grows like exp(c·m·log m), error only e^{-0.87m}).

New Lean (`R8.lean`, standard axioms): `irrational_of_tendsto_irrational`, `irrational_pi_add_e_of_shift`,
`irrational_pi_add_e_of_factorial_sharp`.
