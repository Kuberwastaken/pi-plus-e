# Rounds 16-17 (ChatGPT): numbers behind the Gaussian limit and the "sharp lower bound" target.
import mpmath as mp
mp.mp.dps=120
th=mp.pi+mp.e
print("n    pi-P_n            ratio to 2*sqrt(pi)e^-n/sqrt(n)   xi_n(c) - (theta-c) + (pi-P_n)  [identity, any c]")
for n in (1,2,5,10,20,40,80):
    I=mp.quad(lambda t: mp.e**(-n*t*t),mp.linspace(0,1,21))
    P=4*n*I*I; gap=mp.pi-P
    c=mp.mpf(586)/100
    xi=P+mp.e-c
    print(f"{n:3d}  {mp.nstr(gap,8):>14}  {mp.nstr(gap/(2*mp.sqrt(mp.pi)*mp.e**(-n)/mp.sqrt(n)),8):>12}      {mp.nstr(xi-(th-c)+gap,3)}")
print()
print("xi_n = (theta - c) - (pi - P_n) exactly.  So  |xi_n| >= C(c) e^-n for large n   <=>   theta != c.")
print()
print("What an algebraic-independence measure would have to deliver (polynomial identity form):")
print("  R_n(X,Y) = Y*(c - 4nX^2)^n - 1 at X=I_n, Y=e^-n;  degree 2n+1, log-height ~ n*log(4nc)")
print("  under theta=c:  |R_n| ~ n*|xi_n|/e ~ e^-n * n^(1/2);   needed: lower bound e^(-n(1+o(1)))")
print("  n    deg   log10 height   log10 needed lower bound   log10 of a (deg^2 * log height)-type measure")
for n in (10,100,1000):
    d=2*n+1; lh=n*mp.log10(4*n*5.86)
    print(f"{n:5d} {d:6d} {float(lh):12.1f} {float(-n*mp.log10(mp.e)):18.1f} {float(-d*d*lh):28.3g}")
