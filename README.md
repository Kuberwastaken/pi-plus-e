# π + e: a Lean layer

Whether π + e is irrational is open. This repo does **not** prove it.

It contains:
- a ladder of Lean-checked results that rule out ever-larger denominators,
- two reduction theorems that isolate exactly what a proof would need,
- an analysis of why every currently available tool falls short.

Everything in `PiPlusE/Basic.lean` compiles against Lean 4.33.1 and Mathlib `0df444a` (the revision DeepMind's formal-conjectures pins), with no `sorry` and no `native_decide`.
`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for every theorem.

## What is proved

| Theorem | Statement |
|---|---|
| `den_ge_d20` … `den_ge_d500` | If π + e = p/q with q > 0, then q ≥ N, where N has 10 / 21 / 31 / 51 / 101 / 251 digits at 20 / 40 / 60 / 100 / 200 / 500 certified digits of π and e |
| `farey_bound` | A rational strictly between Farey neighbours p₁/q₁ < p₂/q₂ has denominator ≥ q₁ + q₂ |
| `irrational_of_dominance` | If one integer sequence qₙ makes qₙx and qₙy tend to integers, and the two errors fail to cancel infinitely often, then x + y is irrational |
| `factorial_mul_exp_one_near_int` | m!·e lies within (m+2)/(m+1)² of an integer |
| `irrational_pi_add_e_of_factorial` | If, for every b > 0, the numbers b·m!·π stay ε away from the integers infinitely often, then π + e is irrational |
| `irrational_pi_add_e_or_pi_sub_e` | At least one of π + e and π − e is irrational |

### How the denominator ladder works

- **π bounds.** `scripts/piwitness.py` ports Mathlib's own Mathematica witness generator. It reproduces Mathlib's 20-digit lists exactly, re-checks every witness in exact rational arithmetic, and extends them to 500 digits.
- **e bounds.** These come from `Real.exp_bound`, the Taylor remainder for exp, using up to 254 terms.
- **Farey bracket.** `scripts/farey.py` finds the deepest Farey pair around the certified interval for π + e, and Lean checks the bracket.
- **One workaround.** Mathlib's `norm_num` refuses powers with exponents above 256. The 200- and 500-digit rungs therefore split 2⁸³⁷ and similar powers into products before evaluating.

Each extra digit raises the bound, but no finite precision can reach irrationality. That is the hard limit of this kind of search: an irrationality proof has no finite certificate.

## Why it isn't finished: the barrier

Suppose π + e = s, a rational. Then π = s − e. Any proof must therefore use a property that π has and s − e lacks.

**Everything currently proved about π also holds for s − e:**

- irrationality and transcendence (Lindemann);
- the irrationality measure μ(π) ≤ 7.1 (s − e has μ = 2);
- Mahler-type transcendence measures (e's are stronger);
- Nesterenko's algebraic independence of π and e^π. Under the hypothesis this only yields "e and e^e are algebraically independent", which is believed true, so there is no contradiction (my derivation, not from the literature).

**Generic arguments cannot work either.** Pigeonhole and Dirichlet apply to s − e just as well as to π. The dominance criterion is in fact an equivalence: non-cancelling sequences exist exactly when π + e is irrational.

**What rationality would force on π:**

1. **Factorial behaviour.** b·m!·π would approach the integers like b/m, mirroring m!·e (`irrational_pi_add_e_of_factorial`).
2. **A Hurwitzian continued fraction.** π would be a Möbius image of e, so it would have a quasi-periodic continued fraction with linearly growing partial quotients.

Proving either of the following would therefore finish the problem:
- π's partial quotients are bounded, or grow more slowly than e's pattern;
- π has, infinitely often, approximations better than e-type ones.

Both are open. Even "π has unbounded partial quotients" is open.

**Structural explanation.** e is a value of an E-function (exp), while π is a value of a G-function (arctan at 1). No known Hermite–Padé or Apéry-type construction mixes the two classes with controlled arithmetic, which is why crossed constructions fail to synchronise (compare arXiv:2606.17303).

A proof therefore needs a genuinely new theorem about π's Diophantine approximation, or a new mixed E/G-function construction. Adding precision or search time won't get there.

## Build

```bash
lake update && lake build      # compiles Mathlib's dependency cone from source if no cache is available (about 1 hour on 2 cores)
cd scripts && python3 gen_lean.py 20 40 60 100 200 500 && mv PiPlusE.lean ../PiPlusE/Basic.lean   # regenerate from the witnesses
```

Credits: Kuber Mehta, with Claude (Anthropic), 30 Nov 2026.
