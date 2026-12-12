# Post-mortem: what settled π + e, and how far this repository was from it

Written 13 Dec 2026, the day after OpenAI's release. θ = π + e; H is the hypothesis that θ is rational.

## 1. What was released

On 12 Dec 2026 the public repository `openai/math` (commit `2c4c41bc`) added a family of eight manuscripts,
"Arithmetic tensor geometry, periods and transcendence", including a preprint titled *Schanuel's conjecture*
(11 Dec edition) and Lean 4 sources. The Lean statements relevant here are:

| Lean name (namespace `OAI.NumberTheory.Transcendence`) | Statement |
|---|---|
| `schanuel` | For Q-linearly independent z₁,…,zₙ ∈ ℂ, the field Q(z, exp z) has transcendence degree ≥ n |
| `Exponential.algebraicIndependent_e_pi` | `AlgebraicIndependent ℚ ![e, π]` |
| `Exponential.algebraicIndependent_e_add_pi_e_mul_pi` | e + π and e·π are algebraically independent over the algebraic numbers |
| `Exponential.exp_exp_transcendental` | e^e is transcendental |

The second line gives the target of this repository in a few lines of Lean. That step is checked here:
`lean/Bridge/FromAlgebraicIndependence.lean` proves `Irrational (π + e)`, `Irrational (π · e)` and
`Irrational (π − e)` **from the hypothesis** `AlgebraicIndependent ℚ ![e, π]`.

## 2. What I did and did not verify

* Read: the challenge statements, the top-level solution modules, and the preprint's abstract, introduction and
  proof outline. Not read: the body of the proof or the three papers it depends on.
* Text scan of their `Transcendence` Lean tree (11,724 files, 2.42 million lines; the `Schanuel` subtree is 880
  files, 176 thousand lines): no `sorry`, no `axiom` declaration, no `native_decide`. The challenge files permit
  only `propext`, `Quot.sound`, `Classical.choice`.
* **Not done: building it.** It needs Lean 4.34.1, their Mathlib revision and a multi-million-line build; this
  project's machine has two cores. A text scan cannot replace the kernel.
* I found no report of an independent build or of expert review as of 13 Dec. The repository's own README says
  its results are at different stages of verification, and its history records three withdrawn manuscripts
  (7 Oct 2026). The same release also claims the abc conjecture and the extended Riemann hypothesis.

So: the claim exists, with a formal artefact that looks complete on its surface. Whether it stands is for
independent builds and referees. Everything below is conditional on it standing.

## 3. How their proof goes (from the outline only)

1. Every number in Schanuel's statement is treated as a period: z = ∫ du/u along a path from 1 to e^z, and 2πi
   is the integral around the loop. For the case at hand the tuple is (1, iπ), with exponentials (e, −1).
2. The statement is reduced to a differential one about derivations on the graph of exp, in the style of Ax.
3. When the endpoints e^{z_j} are algebraic, a Galois group acts on the 2-adic homology of these paths (it
   rescales the loop and shifts each path by multiples of the loop). A result from the companion paper on periods
   says a polynomial relation among the integrals must hold on the whole orbit of that action, and the orbit is
   large enough that no relation survives.
4. When an endpoint is transcendental (as e is), the point is deformed along an algebraic variety and
   approximated by algebraic points. Two estimates for the average order of vanishing of polynomials on a group
   are compared: a geometric lower bound that grows with a free parameter, and an arithmetic upper bound that does
   not. The contradiction forces an algebraic subgroup into the picture, and a residue computation finishes.
5. The arithmetic upper bound comes from a new theory ("arithmetic tensor geometry") built in three earlier
   papers of the same family, which grew out of work on tensors and matrix multiplication.

In classical language this is a lower bound for the transcendence degree of a period matrix by the dimension of
its monodromy group, a case of what Grothendieck's period conjecture predicts, proved for the objects that carry
logarithms and exponentials.

## 5. What the diagnosis got right

| Written here before the release | Where | What happened |
|---|---|---|
| Independence of e and π is Schanuel's conjecture at (1, iπ); neighbours are settled, this is the mixed exp/log case | original README, 30 Nov | settled by proving Schanuel itself |
| No approximation theorem can separate H from its negation; the argument must use that π is a period and e an exponential value | `docs/SYNTHESIS.md` §3, test 5 | their proof uses no approximations to e or π and is built on periods |
| Under H, e is a linear form in logarithms: e = r + i·Log(−1) | `notes/Round24.md`, `notes/Round25.md` | their first step puts every z on the logarithm side as ∫ du/u |
| The classical auxiliary-function count is short by a logarithm, and tuning does not remove it | `notes/Round25.md` §4, `notes/Round26.md` | they keep an order-of-vanishing count but replace the classical arithmetic input by a Galois-orbit estimate |
| Every dichotomy we formalised ("π + e irrational, or e^e transcendental", …) | `lean/Transcendence/` | both sides are now claimed true |

## 6. What it got wrong

* **The ranked "cracks" (A–F in `docs/SYNTHESIS.md`) were all approximation statements** about digits, continued
  fractions, recurrences or E-values. None is used. The closing line of Round 26, that a proof needs "a family for
  π with the factorial arithmetic of e, or a transcendence criterion that beats that logarithm", named two things
  and the answer was a third.
* **p-adic methods were written off** after a 3-adic certificate and Artin–Hasse/Dwork series failed (Rounds
  9–10). Their proof is 2-adic at its core, in a different sense: a Galois representation on homology, not p-adic
  evaluation of power series.
* **The scale of the search effort was misallocated.** About 1.2·10⁹ recurrences and continued fractions were
  scanned for a certificate that, on this evidence, was never needed.

## 7. What this repository is worth now

* **Superseded in strength, still correct:** the denominator ladder (b > 10^250 in Lean), the height bound for
  relations among 1, e, π (10^163 in Lean), the Arb frontiers, Hermite's and Liouville's theorems in Lean, the
  disjunctions.
* **Turned into corollaries:** the machine-checked equivalences convert the new theorem into concrete statements.
  Given that 1, e, π are Q-linearly independent, `Pade.linIndep_iff_far` (`lean/Pade/ZeroOne.lean`) says that for
  every B ≥ 1 the number B·Q_n·π stays at least 1/(8n+8) from the integers for infinitely many n (Q_n the Padé
  denominators of e). Given that π + e is irrational, `TwoKernel.iff` (`lean/PositiveKernel/TwoKernelLift.lean`)
  says arbitrarily small positive two-kernel certificates exist. Neither file imports the other project's proof;
  each takes the fact as a hypothesis.
* **Still useful as a record:** a catalogue of about sixty attacks with the number each one reached and the
  control that calibrated it (`ATTEMPTS.md`). The measured failures of mixed Hermite–Padé and Catalan-type
  determinants at the factorial/geometric divide are not affected by the release.
* **Not established by our Lean:** "π + e irrational ⇒ infinitely many factorial digits of π differ from n − 2".
  `lean/Criteria/Digits.lean` proves the other direction only (the full equivalence is R. Yu, arXiv:2606.17303).
