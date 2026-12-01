# Common brief (Round 15 agents)

Target: Lean 4 + Mathlib proof of `Irrational (Real.pi + Real.exp 1)`. It is an open problem; 15 rounds have not
proved it. Read first: /home/claude/pi-plus-e/Round8/HANDOFF.md (what is proved, the table of ~28 tested-and-failed
routes, ground rules) and /home/claude/pi-plus-e/Round14/NOTES.md. Do not resubmit a failed route without a new ingredient.

Notation: θ = π + e. H: θ = a/b in lowest terms (Lean-proved: H ⇒ b > 10^250).
Moments on [0,1]: ∫ t^k e^t = α_k e + β_k (α,β integers), ∫ 4t^k/(1+t²) = σ_k π + τ_k·2ln2 + ρ_k (σ,τ ∈ {0,±1}, ρ rational).
For a polynomial P: α(P) = ∫_{-∞}^1 P(t)e^{t-1}dt, σ(P) = Re P(i), τ(P) = Im P(i).

Facts established (Rounds 13–15):
* Positive-polynomial certificates against e^t + 4/(1+t²) are EQUIVALENT to simultaneous approximation of (e, π). Closed.
* ChatGPT's "two-kernel" family: q ∈ 4Z, H ∈ Z[t], H(0)=m, H(1)=0, W = e^t(q+H+H') + 2q·t(1−t)²/(1+t²);
  ∫₀¹ W = q(θ−4) − m. W = F' with F = e^t(q+H) + q(t²−4t+4·arctan t). Existence of small positive W is EQUIVALENT to
  irrationality of θ (a completeness theorem, no arithmetic content): the pair (q,m) is the only information.
* So every certificate framework so far is a restatement. What is missing is an arithmetic mechanism.

Tools: Lean 4.33.1 + Mathlib. Compile with `/home/claude/hunch/leanc file.lean` (serialised by a lock; it may wait).
Acceptance test for a full proof: `/home/claude/hunch/check.sh file.lean` must print PASS for
`theorem PiPlusE_main : Irrational (Real.pi + Real.exp 1)`. No `sorry`, no `native_decide`, no new axioms.
Lean templates: /home/claude/pi-plus-e/Round13/PositiveKernel.lean, /home/claude/pi-plus-e/Round14/Cone.lean.
Python 3 with mpmath, sympy, python-flint (fmpz_mat LLL), numpy, scipy. Machine: 2 cores, 7 GB. Keep jobs under ~20 min.

Rules:
* Work only inside your own directory (given in your task). Do not spawn subagents. Do not touch /home/claude/pi-plus-e.
* Run every idea to a number or a compiled Lean statement. Do not close a direction by argument alone.
* Brutal honesty. Finite numerics never prove the target. If you did not prove it, say so in the first line.
* Final message: at most 350 words: (1) first line PROVED / NOT PROVED; (2) what you built, with file paths;
  (3) key numbers; (4) the single most promising unexplored lead, or "none". Write details to NOTES.md in your directory.
