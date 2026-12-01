# Numbers behind Pade.lean: Q_n, and the hypothesis of the Pade criterion for B = 1..N.
import mpmath as mp, math, sympy as sp, sys
X=sp.symbols('X')
def QP(n):
    f=sp.expand(X**n*(X-1)**n); S=sum(sp.diff(f,X,k) for k in range(2*n+1))
    return int(S.subs(X,0))//math.factorial(n), int(S.subs(X,1))//math.factorial(n)
Qs=[QP(n) for n in range(0,26)]
print("n: Q_n, P_n, |Q e - P|*4^n*n!  (must be <= 3)")
mp.mp.dps=120
for n in range(1,7):
    q,p=Qs[n]; print(n,q,p, mp.nstr(abs(q*mp.e-p)*4**n*math.factorial(n),5))
N=int(sys.argv[1]); worst=(0,0); hist={}
for B in range(1,N+1):
    for n in range(1,26):
        q=Qs[n][0]; x=B*q*mp.pi; d=abs(x-mp.nint(x))
        if d>mp.mpf(3*B)/(4**n*math.factorial(n)):
            hist[n]=hist.get(n,0)+1
            if n>worst[0]: worst=(n,B)
            break
    else:
        print("NO n <= 25 for B =",B)
print(f"B = 1..{N}: least n satisfying the criterion, histogram {dict(sorted(hist.items()))}; largest needed n = {worst[0]} (first at B = {worst[1]})")
print("thresholds 3B/(4^n n!) for B=N:", [mp.nstr(mp.mpf(3*N)/(4**n*math.factorial(n)),3) for n in (6,8,10,12)])
