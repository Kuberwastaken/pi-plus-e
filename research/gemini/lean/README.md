# Standalone Verified Lean 4 Modules

Every `.lean` file in this directory compiles with **no `sorry`**, **no `native_decide`**, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) against Lean 4.33.1 and Mathlib `0df444a`.

- `rigidity/`: The sharp $1/4$ rigidity theorem for $e$ (`M5_GapQuarter.lean`), its optimality witness $x^*$, and Wronskian/recurrence infrastructure (`M2_SeqDet.lean`, `R3_Rigidity.lean`).
- `reductions/`: Exact equivalence via factorial-base digits of $\pi$ (`Digits.lean`), leading-coefficient polynomial criterion (`LeadCoeff.lean`), sharp factorial & shift criteria (`R8.lean`), plus rough-denominator and same-sign reductions (`R1_HermitePade.lean`, `R4_SameSign.lean`).
- `classical/`: Irrationality and non-quadraticity of $e$, and dichotomy theorems (`π + e` or `π · e` irrational, etc.) in `R5_Liouville.lean`.
- `obstructions/`: Helper inequalities (`R2_Determinant.lean`) and the formally checked but mathematically circular `SignSym` reflection lemma (`M3_Reflection.lean`).
