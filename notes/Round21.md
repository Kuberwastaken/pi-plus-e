# Round 21 — ChatGPT's logarithmic Flint Hills target; Padé inheritance in Lean; two corrections to my synthesis

No proof of `Irrational (π + e)`.

## 1. Corrections ChatGPT was right about
* **μ(π).** docs/SYNTHESIS.md treated 7.103 as the frontier. An OpenAI preprint of 24 Sep 2026 claims μ(π) = 2
  (read directly from the public repository: Theorem 1.1, "for every ν > 2 there is Q(ν) with |π − p/q| ≥ q^(−ν)
  for q ≥ Q(ν)"; the threshold is stated to be ineffective; Corollary: Σ 1/(n^a |sin n|^b) converges iff
  a > max(1, b)). I had listed this paper in Round 7 and then ignored it. I have not verified the proof or its
  formalisation. If it stands, "H ⇒ μ(π) = 2" is no longer a prediction that distinguishes anything, and
  "show μ(π) > 2" is not a route. docs/SYNTHESIS.md is corrected.
* **frontier.py.** The decimal exponent was computed from the bit length, which can overstate by one. Fixed
  with an exact comparison and rerun at 200,000 digits: the bound is still b ≥ 10^100014.

## 2. ChatGPT's theorems, audited
* Block lemma (L_s(x) < ∞ ⟺ Σ (q_{k+1}/q_k)²/(log q_k)^s < ∞): read line by line, correct.
* Transfer under rational translation and reciprocal: correct.
* H ⇒ [Σ 1/(n²(log n)^s sin² n) converges ⟺ s ≥ 3], and Σ_{n≤X} 1/(n² sin² n) ≍ (log X / log log X)³: correct.
* Finite spectrum {2g²/b²}: confirmed by my own Round 20 data. For 41/7 − e the growing slots increase by
  4, 196, 9604 per quasi-period of 98 blocks, i.e. by 2/49, 2, 98 per block = 2g²/49 for g = 1, 7, 49.

## 3. What the target really asks for
In continued-fraction terms the sufficient statements are, from strongest hypothesis to weakest:
  (P)  q²·|π − p/q|·(log q / log log q) → ∞            (pointwise);
  (F2) Σ_{k≤K} a_{k+1}(π)² = o((log q_K / log log q_K)³) along some sequence of K   (ChatGPT's partial-sum form);
  (G)  the continued fraction of π is not Hurwitzian.
All are statements about π alone and all are expected to be true.
The claimed μ(π) = 2 theorem gives |π − p/q| ≥ q^(−2−ε) for each fixed ε with no rate. (P) and (F2) need
ε(q) of size log log q / log q, i.e. an irrationality measure at the LOGARITHMIC scale, and moreover one that is
strictly better than e's own. Every number for which a log-scale measure is known has an explicit continued
fraction (e, tanh, Bessel ratios) — exactly the Hurwitzian class the target must separate π from. No period has
one. So the target is the first log-scale irrationality measure for a period; the new interpolation-determinant
method, as described in its own introduction, fixes the exponent before the scale and does not supply a rate.

## 4. New Lean (lean/Pade/Pade.lean; standard axioms, no sorry)
* `Pade.exp_one_approx`: |Q_n·e − P_n| ≤ 3/(4^n·n!) with explicit integers Q_n, P_n (Hermite–Padé, built from
  Mathlib's sum of iterated derivatives of X^n(X−1)^n). Q_n = 1, 7, 71, 1001, 18089, 398959, …
* `Pade.pi_inherits`: if π + e = a/b then for every n some integer p has |b·Q_n·π − p| ≤ 3b/(4^n·n!).
  This is the formal core of both of ChatGPT's last two consequences.
* `Pade.irrational_pi_add_e_of_pade`: if for every B ≥ 1 there is ONE n with dist(B·Q_n·π, Z) > 3B/(4^n·n!),
  then π + e is irrational.
The bound is within a factor about 2√n of the sharp one (measured: |Q_n e − P_n|·4^n·n! = 1.13, 0.90, 0.76,
0.68, 0.61, 0.57 for n = 1..6); the sharp form needs the Beta integral and would give the full cubic growth
in the Flint Hills corollary instead of quadratic.

Numerical check of the criterion's hypothesis (pade_num.py): for every B ≤ 100,000 a suitable n ≤ 8 exists
(B = 1 needs n = 3, because n = 2 gives Q = 7 and 7π is within 0.009 of 22). The open part is, as always,
the quantifier over all B.

## 5. Score for ChatGPT's round: 5/10
Its best round. Correct theorems, a target about π alone on the boundary of a live method, and two valid
corrections to my work. −3 the target needs a log-scale measure for π, beyond every known method including the
new one; −1 the spectrum theorem is the Hurwitz structure of Round 20 in other words; −1 "established
techniques" overstates what those techniques deliver at the logarithmic boundary.
