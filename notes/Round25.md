# Round 25 — crack A tested at scale, the dichotomy from Baker alone, the function-field analogue, and where the classical auxiliary-function method stops

**Status: no proof of `Irrational (π + e)`.**

## 1. Crack A, tested directly: does π ever appear with the arithmetic of e?

Round 24 isolated the one structural change that would let a determinant cross from the exponential world to
the period world: a family *linear in π* with factorial-type arithmetic. The simplest such object is a polynomial
continued fraction with super-geometric convergence (deg b ≤ 2·deg a − 1), the regime in which every known limit
is built from E-function values.

`pcf2.c`: 795,576,954 such fractions (deg a ≤ 3, deg b ≤ 5; boxes in `runall.sh`), each limit matched to 18 digits
against 862,400 Möbius images (|coefficients| ≤ 6) of 58 "news" constants (π, π², √π, π ± e, π·e, π/e, 2π + e, …,
π + log 2, π·I₀(1), π·J₀(1), π·tan 1, π·erf(1), e^π, Γ-quotients, Gompertz, …) and 12 controls.

* Hits on news constants: **0**.
* Hits on controls: 1,339, all E-world: Bessel ratios (738), e and e² (317), tan 1 (132), tanh ½, √e, e^{1/3},
  ₁F₁(1; ⅓; 1), and √π·erf(1), √π·erfi(1) (3).

So the factorial regime reaches π only as √π multiplied by an error-function value (a connection constant times an
E-value), never linearly, in 8·10⁸ tries. Round 22's smaller search shows the same split (re-read: all 58 hits on π
there are in the geometric regime, deg b = 2·deg a). Evidence, not proof.

## 2. The dichotomy needs only Baker (lean/Transcendence/BakerDichotomy.lean, compiled, standard axioms)

Rounds 22–23 used Nesterenko's theorem. For the transcendence statement Baker's 1966 theorem is enough, and it
gives every algebraic exponent at once. Hypothesis `BakerExpPi`: e^(α + βπ) is transcendental for algebraic α ≠ 0, β.

* `transcendental_exp_mul_e`: a relation A·e + B·π = C with A, C ≠ 0 makes **e^(β·e) transcendental for every
  nonzero algebraic β** (one line: β·e = βC/A − (βB/A)·π).
* `irrational_or_all_exp`, `irrational_or_exp_exp`: π + e is irrational, or all of e^e, e^{ie}, e^{√2·e}, … are
  transcendental.
* `not_both_rational` (hypothesis: Baker for 1, π, log α): **π + e and e + log α are never both rational**, for
  instance not both of π + e and e + log 2.

The last statement is one case of a general exclusivity that follows from Baker: e is congruent modulo Q̄ to at
most one Q̄-linear form in logarithms. Symmetrically (Siegel–Shidlovskii/Beukers), π is congruent modulo Q̄ to at
most one class of E-function values. The "bad pairs" form a partial matching; nothing forces it to be empty.

Placement of the target: H says e = r + i·Log(−1), i.e. *the exponential of an algebraic number is an
inhomogeneous linear form in logarithms*. The sister statement e = Log α is "e^e algebraic". Both are open and
are instances of Schanuel's conjecture for (1, 2πi) and (1, e).

## 3. The analogue is a theorem in positive characteristic

For the Carlitz module over F_q(θ), Denis proved that the period π̃ and ẽ = exp_C(1) are algebraically independent
for q ≥ 3 (cited as Denis, Cor. 2(a), in Pellarin, arXiv:1610.04048). The tools are Mahler's method and
differentiation with respect to θ: in characteristic p both numbers are values at one point of functions with a
Frobenius-difference equation, and θ is at once a scalar and a variable one can differentiate in. Characteristic
zero has neither structure for e and π. This is the cleanest statement of what is missing.

## 4. Where the classical auxiliary-function method stops (back-of-envelope, not a theorem)

Under H (or any algebraic relation between e and π) the three algebraically independent functions
z, e^z, e^{2πiz} and all their derivatives take values in K = Q(i, π) at every integer: e^n ∈ K by H, e^{2πin} = 1,
and d/dz e^{2πiz} = 2πi·e^{2πiz} keeps the ring over K closed. This is the natural Schneider–Lang configuration
over a field of transcendence degree 1.

Count (Gelfond–Lang scheme, N integer points, multiplicity T, degrees r₀, r₁, r₂ in z, e^z, e^{2πiz}):
* zeros N·T, so the first non-vanishing derivative γ satisfies log|γ| ≲ −c·N·T;
* γ is a polynomial in π of degree ≳ T + r₁N (powers of 2πi from derivatives, e^{bn} = (r − π)^{bn}) and
  log-height ≳ T·log T + N;
* a lower bound for a non-zero polynomial value at π can be at best exp(−degree × log-height).

With T ≍ N (forced, since degree × height ≥ N²) the comparison is N² against N²·log N: **one logarithm short even
with a conjecturally optimal transcendence measure**, two or three logarithms short with the measures actually
known for π and e, and with constants that are also unfavourable (my rough optimisation loses a factor ~10³).
The logarithm comes from derivatives of order ≍ N of exponentials with frequencies up to ≍ N. Interpolation
determinants are worse here (degree N³). So H sits exactly on the boundary of Lang's criterion (three functions,
transcendence type 2), which is why Schanuel's conjecture for (1, 2πi) is "just" out of reach of this method.

## 5. Other things checked this round

* Under H, sin e = −sin r and cos e = −cos r: the content of H in the exponential world is "e^{ie} equals an
  E-value at a rational point". Taylor or Padé expansions of e^{iz} at z = e give polynomials in e of growing
  degree; simultaneous Hermite–Padé denominators for e, …, eⁿ are far too large to turn them into an integer.
* {n!·π} = {−E(n!)} with E the Gauss circle error: an identity with no content (the lattice-point count is an
  integer).
* Generating functions: Σ(B_n·e − A_n)tⁿ/n! = 2√e·sinh(√(1−4t)/2)/√(1−4t) is entire while ΣA_n tⁿ/n! and
  ΣB_n tⁿ/n! have radius ¼. H is equivalent to "π·bB(t) − p(t) is entire for an integer solution p of the same
  recurrence", which is H again. Combining with a G-function pair for π needs explicit approximants to π of
  continued-fraction quality, as in every earlier attempt.
* Pila–Wilkie: the rational points H creates lie on functions like sin(se)/sin(sr), which are not definable in an
  o-minimal structure (unrestricted sine).
* Exponential periods: e^z/z = (e^z − 1)/z + 1/z splits every path integral into an E-part and a multiple of iπ.
  π·e is a genuine rank-one exponential period (a residue of e^z/(z − 1)); π + e is a direct sum. Even
  "π/e is irrational" (the rank-one comparison) is open.
