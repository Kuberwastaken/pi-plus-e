"""Margin of the Catalan preprint, recomputed from the constants printed in its text (not a verification of the proof)."""
import mpmath as mp
mp.mp.dps = 30
lower = -mp.mpf(8609) / 4608 - (mp.mpf(1) / 2 + mp.mpf(505) / 4608) * mp.log(2)
upper = mp.mpf('-2.290939875')
print("finite-place lower bound  liminf (log|Delta_N|/n^2 - (1/2)log 2) >=", mp.nstr(lower, 12))
print("real-place upper bound    limsup                                  <=", upper)
print("gap (lower - upper), in units of n^2 :", mp.nstr(lower - upper, 6))
print("relative gap                         :", mp.nstr((lower - upper) / abs(lower), 6))
print("in the R-metric of this report  R = (-log|Delta|)/(log denominators) ~ 1 +", mp.nstr((lower - upper) / abs(lower), 3))
print("odd-prime part 8609/4608 =", mp.nstr(mp.mpf(8609) / 4608, 10), "; 2-adic part (505/4608) log 2 =", mp.nstr(mp.mpf(505) / 4608 * mp.log(2), 10))
