# Independent audit of ChatGPT "Round 22" section 1 and section 6/6a (no code shared with its check.py).
import math, sys
from fractions import Fraction
# --- (1) congruence  U_{n+2M} = U_n (mod M) for both solutions of U_{n+2}=(4n+6)U_{n+1}+U_n
N=1400
A=[1,3]; B=[1,1]
for n in range(N): A.append((4*n+6)*A[-1]+A[-2]); B.append((4*n+6)*B[-1]+B[-2])
bad=0; cnt=0; minper={}
for M in range(1,301):
    a=[x%M for x in A]; b=[x%M for x in B]
    for n in range(0,N-2*M):
        cnt+=1
        if a[n+2*M]!=a[n] or b[n+2*M]!=b[n]: bad+=1
    # is the period actually smaller (M itself)?
    perM=all(a[n+M]==a[n] and b[n+M]==b[n] for n in range(0,N-M))
    minper[M]=perM
print("congruence checks:",cnt,"failures:",bad)
print("M<=300 for which period M already works:",[M for M in minper if minper[M]][:40])
# transfer matrix over one residue period: is T^2 = I mod M and what is T?
def T(M):
    a,b,c,d=1,0,0,1
    for n in range(M):
        k=(4*n+6)%M
        # state (U_{n+1},U_n) -> (k U_{n+1}+U_n, U_{n+1}) ; left-multiply
        a,b,c,d=(k*a+c)%M,(k*b+d)%M,a,b
    return (a,b,c,d)
print("T(M) for M=3..12:",{M:T(M) for M in range(3,13)})
# --- (2) 7-adic density of v_7(B_n)>=r
for r in (1,2,3):
    m=7**r; c=sum(1 for n in range(2*m*7) if B[n]%m==0) if 2*m*7<N else None
    print("7^%d | B_n: count in [0,%d) ="%(r,2*m*7),c,"expected",2*2*7 if c is not None else None)
# (3) supply count: see supply.py
bad2=0
for M in range(1,301):
    for n in range(0,N-M):
        if (A[n+M]-A[n])%M or (B[n+M]-(-1)**M*B[n])%M: bad2+=1
print("sharpened form A_{n+M}=A_n, B_{n+M}=(-1)^M B_n (mod M): failures:",bad2)
