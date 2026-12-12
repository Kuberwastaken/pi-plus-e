# Round 15 audit: external archive `e-plus-pi-open-research` (snapshot 2026-10-09)

NOT PROVED. The archive proves nothing about irrationality of e+π (it says so itself) and contains no
mechanism we lack. All three of its explicit approximation families that I re-derived have η → −1.

Archive path: /home/claude/highreading/e-plus-pi-open-research (read only; nothing from it was executed).
My scripts (all own code, run with `python3 -I`): compact.py, k32check.py, cheb.py, ctable.py, rawhp.py,
lemmas.py, lemmas2.py. Outputs: compact_out_big.txt, compact_k64.txt, cheb_out.txt, rawhp_out.txt.

## 0. Safety notes

* AGENTS.md, AI_GUIDE.md, START_HERE.md, CONTRIBUTING.md, COMMUNITY_INVITATION.md are third-party instructions
  for AI agents: read a fixed packet of files, pick a task from docs/OPEN_TASKS.md, spend one's own token
  budget, open GitHub issues / pull requests, write contributions in a topic folder. Nothing malicious, and they
  themselves say archived text is data. None of it was followed. No request to run commands or fetch URLs was
  found (grep for curl/wget/pip/"ignore previous" returned nothing).
* 1507 .py and 6 .cpp files exist; none was run or imported.

## 1. What the archive is

7,200 files: 3613 md, 2067 json, 1507 py. An LLM-coordinator project ("five astra" roles A1..A5, "main Codex")
from Aug–Oct 2026. "Independent review" always means another model role, never a proof assistant or a human
referee. Routes, in historical order:
1. "Route 1" (Aug): matched beta/Bessel integrals, content c_m; needs extra content rate 1.0196 per 6m, has 0.1365.
2. "raw family" (Sep 13): type-I Hermite–Padé A + B e^z + C arctan z, deg ≤ n, order ≥ 3n+1, endpoint C(1)=4B(1).
   Their own theorem NG-04: primitive forms → ∞.
3. (n,b,n) Hermite–Padé with F = 4 arctan(z/(2−z)) (Sep 27): b=1 even indices excluded (NG-03); rate
   −2 log(1+√2) for every fixed b.
4. Laguerre matrix (NG-06, excluded), "compact mixed pencil" (Oct 7), "signed-source Chebyshev producer"
   = "positive mixed square construction" (Oct 8–9, the item docs/PROJECT_STATE.md calls the retained result).

## 2. The strongest claimed result (task item 1)

Two objects are described with nearly the same words; both are stated here.

### 2a. Compact mixed pencil — research/continuations/20261007_resumed_five_astra_research/responses/A4_turn20.md

    a_0 = 1, a_d = 1 − d·a_{d−1}          (a_d = ∫_{−∞}^1 t^d e^{t−1} dt)
    c_n = a_{2n} − (−1)^n
    ρ_0 = 0, ρ_{n+1} + ρ_n = 1/(2n+1),   r_n = −(2n)! + 4ρ_n
    ν_n = ∫_0^1 t^{2n}(e^t + 4/(1+t²)) dt = e·c_n + (e+π)(−1)^n + r_n
    C = (c_{m+j}), R = (r_{m+j}), 0 ≤ m < 2k, 0 ≤ j < k;  w_m = (−1)^m, v_j = (−1)^j
    Λ_k = lcm(1,3,…,6k−5)
    H_k(s) = det[ C | Λ_k R + s Λ_k w vᵀ ] = H_{0,k} + H_{1,k} s      (2k×2k, affine in s: rank-one update)
    H_k(e+π) = Λ_k^k det[C | (ν_{m+j})]                                (e removed by column operations)
    G_k = gcd(H_0, H_1),  q_k = |H_1|/G_k,  p_k = −sgn(H_1) H_0/G_k,  ℓ_k = q_k(e+π) − p_k = |H_k(e+π)|/G_k > 0

Proved there (k ≥ 64): 1/(16k²·204^{k−1}) ≤ e+π − p_k/q_k ≤ 336/11^{k−1}; true rate (17+12√2)^{−k} via the
Christoffel identity J_k^ν / J_{k−1}^{(1+x)²ν} = 1/K_{k−1}^ν(−1,−1). Also log|H_k(e+π)| = 4k² log k + O(k²),
log|H_1| the same, and D_{k−1}E_k | G_k with D_{k−1} = Π_{r≤k−2}(r!)², E_k = Π_j Λ_k/Λ_{k,j}.
Unresolved: G_k. One needs q_k = o(11^k), i.e. log Γ_k ≥ 3k² log k − O(k²) for Γ_k = G_k/(D_{k−1}E_k); the
project's own conjectured envelope gives log Γ_k = O(k²), i.e. divergence. Their k=32 exact run: Γ too large by
2^547 only.

### 2b. Chebyshev positive square — …/20261008_resumed_five_astra_research/responses/A5_turn5.md

    C_j(t) = T_j(2t−1),  C_j(i) = a_j + i b_j,  d = a_N b_{N−1} − a_{N−1} b_N,  B = b_{N−1}C_N − b_N C_{N−1}
    η(H) = ∫_{−∞}^1 e^{t−1} H(t) dt,   K = t(1−t)(1+t²)² C_{N−3}²,   U = −η(K),   I = η(B²)
    P = B²/d² + ((I − d²)/(U d²))·K ≥ 0 on [0,1],   η(P) = P(±i) = 1
    ε_N = ∫_0^1 P·(e^t + 4/(1+t²)) dt = e+π − p_N/q_N,   ε_N ≍ R^{−2N}, R = 1+√2+√(2+2√2) ≈ 4.611
    g = gcd(b_{N−1}, b_N), F = B/g, δ = d/g, V = η(F²) − δ², c = gcd(U,V), τ = U/c, ν = V/c
    W = τF² + νK (primitive), M = τδ², E = Σ(−1)^j j! [t^j]W, 4∫_0^1 (W−M)/(1+t²) = b/λ
    A = λE − b,  G = gcd(M, A),  q = λM/G,  p = A/G,  q(e+π) − p = qε_N > 0

Proved there: q_N ε_N > N^N / (512·2400^N·c_N·√(119 N log₂N)) for N ≥ 256, using τ/gcd(τ,Y) | q and the
irrationality measure of e. Unresolved: c_N = gcd(U_N, V_N) (and then λ_N, G_N). Decay requires
log c_N ≥ N log N − O(N). Index set N = 9^{18+32u} (≥ 1.5·10^17), far beyond any computation.

This is exactly our S5 object (positive polynomial against e^t + 4/(1+t²), α(P)=σ(P)=1, τ(P)=0), with a
rational arctan remainder. Our Round-14 classification covers it.

## 3. Independent re-derivation and η (task item 2)

η = −log|q θ − p| / log max(q,|p|) after dividing by the full gcd. Exact integer determinants (python-flint),
mpmath for the value.

Compact pencil (compact.py):

| k | digits q_k | digits G_k | log10(θ − p/q) | log10 ℓ_k | η |
|---|---|---|---|---|---|
| 2 | 8 | 3 | −1.04 | +6.70 | −0.788 |
| 4 | 54 | 16 | −3.70 | +49.9 | −0.918 |
| 8 | 282 | 87 | −9.80 | +272.1 | −0.963 |
| 16 | 1372 | 421 | −22.04 | +1349.7 | −0.983 |
| 32 | 6437 | 2054 | −46.53 | +6390.2 | −0.9927 |
| 64 | 29461 | 9745 | −95.53 | +29364.6 | −0.9967 |

Slope of log10 error = −1.531 per k = −log10(17+12√2). log10(G_k/(D_{k−1}E_k)) = 805 at k=32, 3335 at k=64
(≈ 0.8·k², no k² log k term). D_{k−1}E_k | G_k holds for every k tested (2…32, 64). Enclosure holds at k=64.
k=32 exact claims all reproduced: q_32 6437 digits, G_32 2054 digits, v₂(G_32) = 3375, v₂(D_31) = 780,
v₂(B_32) = 2828, G_32/gcd(G_32,B_32) = 2^547, no prime > 187 in G_32.

Chebyshev producer (cheb.py, ctable.py):

| N | c_N | G_N | digits q_N | log10 ε_N | log10 q_Nε_N | η |
|---|---|---|---|---|---|---|
| 8 | 4 | 1 | 40 | −6.46 | +32.8 | −0.819 |
| 16 | 4 | 1 | 96 | −17.10 | +78.5 | −0.815 |
| 32 | 4 | 1 | 225 | −38.55 | +185.8 | −0.825 |
| 64 | 4 | 1 | 501 | −82.09 | +418.7 | −0.835 |

U>0, V>0, positivity of the form and G_N = 1 at every N in {3..10,12,16,20,24,32,48,64}. c_N for 3 ≤ N ≤ 140:
equal to 4 except c_18 = 28, c_22 = 1924, c_61 = 596, c_65 = 116, c_67 = 28, c_99 = 20. Needed for decay: c_N ≈ N^N.

Raw Hermite–Padé family (rawhp.py), n ≤ 30: η = −0.979 at n=30, error slope −1.043 per n = 5·log10 ρ.

Comparison with HANDOFF: all three sit in row 1 ("Hermite–Padé / determinants mixing e^z with arctan:
−0.6 … −0.97"). Nothing reaches η > 0, or even η > −0.7 beyond tiny indices.

## 4. Lemmas correct as far as checked and not in HANDOFF (task item 3)

| # | File | Statement | Status |
|---|---|---|---|
| 1 | A4_turn20.md §2–3, §9 | e-elimination identity H_k(e+π) = Λ^k det[C|N]; affine in s; Christoffel ratio ⇒ rate (17+12√2)^{−k} | affine check exact (H(2)=2H(1)−H(0)); rate measured to 4 digits |
| 2 | A4_turn20.md §7 | D_{k−1}E_k divides G_k | verified k=2..32, 64 |
| 3 | controls/COMPACT_K32_CONTENT_ENVELOPE_REFUTATION.md | envelope G_k | D E 2^{2k²}Λ^{2k} false at k=32 (excess 2^547) | reproduced exactly |
| 4 | A5_turn5.md Thm 4.1 | cont(B) = g, cont(W_raw) = g²c, v₂(c) = 2 | cont(W)=1 and 4 | c_N, v₂ = 2 for N ≤ 140 |
| 5 | A5_turn5.md Thm 9.1–9.2 | τ/gcd(τ,Y) | q; Y + DUe = −D·L_K with 0 < L_K < 7 since K(±i)=0 makes K a pure-e column; so the final gcd is capped by the irrationality measure of e | verified N=3..40, 48, 64 |
| 6 | sources/growing_target_positive_two_place_synchronization_barrier.md | F ≥ 0 integer, F(±i)=a: primitive form Λ_F = (D/g)(ae−B) + (1/g)(aDπ+M), both summands > 0; Λ_F > D/(a²(4log₂a+8)) | proof read, follows from #7; same content as our Round-14 "halves never interact", dated 27 Aug |
| 7 | same, eq. (17) | |qe − p| > 1/(q(4log₂q+8)) for all q ≥ 1 | all q ≤ 2·10^5 and 706 convergents up to 10^600: min ratio 2.25 (q=1) |
| 8 | work/session_20260913/raw_all_parity_raw_exclusion.md | raw family: v₂(q_n) = n + 2⌊(n+2)/4⌋ | verified n = 1..10, 12, 14, 16, 20, 24, 30 |
| 9 | sources/root_of_unity_low_degree_polynomial_e_measure.md (10)–(11) | D=2 root-of-unity family: C_q = P_q + Q_q z², Q_q = T_{q+1}/gcd(T_{q+1}, 8q(2q+1)T_q), |C_q(iπ)| ~ (8π²/9)Q_q 9^{−q} | verified q=5,10,20,40 (8.772982); also by hand from T_q = 2(2q−1)!(2/π)^{2q}λ(2q). Q_q factorial, so it fails |
| 10 | sources/factorial_digit_integer_combination_support_barrier.md | block lattice of factorial-digit vectors = span{V_a,(g,0)}; (cQ−aT)F_{a,0} + T F_{a,1} = c·a!·(P,Q); Thm 8.1: log q_n ≤ (½−ε) n log n i.o. ⇒ transcendence (Roth) | bounds and identity verified; Thm 8.1 is a Roth-strength cousin of S1, harder than S1 |
| 11 | sources/item389_…_no_go_report.md | "Yu's identity" ∫_0^1(e^xP + 4A/(1+x²)) = Aα − C, P = A+(A−C)x+(1+D)(x(x−1)R); small ‖F‖₁ forces C/A to be a convergent | identity checked by hand; same statement as our two-kernel completeness fact |
| 12 | sources/e_function_logarithm_exceptional_set_no_go.md | any E-function interpolation of e^η at algebraic points has a forced Borel singularity, so the Fischler–Rivoal logarithm theorem cannot contradict H | read only, NOT verified |
| 13 | sources/euler_transfer_quantitative_lindemann_barrier.md | |exp(i(θ−p/q))+1| ≍ |e−p/q|; a Lindemann measure with exponent ≤ 2 in q would be needed | read only; same as our "μ(π)=2" row |

Coupling of e and π: none beyond what we have. "Gaussian arithmetic" in the archive means C_j(i) ∈ Z[i]
(values of the test polynomial at t = i); "mixed" means the direct-sum weight e^t + 4/(1+t²); determinants are
block determinants whose e-block is eliminated by column operations. No 1+i arithmetic, no mixed moment.

## 5. Conflicts with our results (task item 4)

None found.
* Archive: "neither primitive decay nor divergence established" for the compact family. Measured: ℓ_64 ≈ 10^29365.
  No contradiction, their statement is about proof status.
* Archive suggests c_N = 4 might be an "overstrong guess": correct, c_18 = 28, c_22 = 1924.
* Their growing-target barrier and item 389 agree with our Round-14 classification and the two-kernel
  completeness fact; ours is stronger (equivalence), theirs adds the explicit e-measure bound with denominators.
* Their continued fraction [5;1,6,7], 293/50 for e+π is correct.

## 6. Formal files (task item 5)

None. No .lean, .v, .thy, .agda, lakefile or toolchain file; no mention of Lean, Coq, Mathlib or Isabelle
anywhere outside .git. "Proof assistant" occurs only in disclaimers saying the reviews are not formal
verification. PUBLICATION_CHECKS.json states "mathematical_proofs_reverified": false.

## 7. Rating: 1/10 for a full proof

Deductions from 10, ranked:
1. −4: strongest construction has η → −1 (−0.997 at k=64); same wall as HANDOFF row 1.
2. −2: every object is a direct sum (e through η(·) at 1, π through evaluation at i); no coupling.
3. −1.5: the "open obligations" are content miracles (c_N ≈ N^N, Γ_k ≈ k^{3k²}) that all computed data contradict
   (c_N ≤ 1924, Γ_k = e^{O(k²)}), parked at indices 9^{18+32u} where nothing can be computed.
4. −1: no formal verification; review is LLM-on-LLM; heavy redundancy.
5. −0.5: no-go theorems are scoped to the project's own families.
Left: +1 for exact data that reproduces and a few small correct lemmas (#5, #7 as no-go tools).
