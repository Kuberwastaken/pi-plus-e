# Independent exact check of one control hit of rec3 (no shared code): exact rational arithmetic + 300-digit evaluation.
# Recurrence (n-1) u_{n+1} = -u_n + (n-1) u_{n-1} + u_{n-2}, n >= 2.  Claimed: minimal solution has initial vector
# (u0,u1,u2) proportional to (1+e^2, 1-e^2, (1-e)^2), so  r_n . lambda  -> 0  gives forms A_n + B_n e + C_n e^2 -> 0.
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps=300
def step(n,u1,u2,u3):  # u_n,u_{n-1},u_{n-2} -> u_{n+1}
    return (-u1+(n-1)*u2+u3)/Fr(n-1)
sol=[[Fr(1),Fr(0),Fr(0)],[Fr(0),Fr(1),Fr(0)],[Fr(0),Fr(0),Fr(1)]]   # three fundamental solutions, values u_0,u_1,u_2
for n in range(2,121):
    for s in sol: s.append(step(n,s[n],s[n-1],s[n-2]))
e=mp.e; lam=[1+e**2,1-e**2,(1-e)**2]
print(" n   log10|max fundamental solution|   log10|u1_n*lam0+u2_n*lam1+u3_n*lam2|")
for n in (10,20,40,60,80,100,120):
    r=[mp.mpf(s[n].numerator)/s[n].denominator for s in sol]
    form=r[0]*lam[0]+r[1]*lam[1]+r[2]*lam[2]
    print("%3d   %8.2f   %10.2f"%(n,float(mp.log10(max(abs(x) for x in r))),float(mp.log10(abs(form)))))
# expand the form as A + B e + C e^2 with exact rationals at n = 20
n=20; r=[s[n] for s in sol]
A=r[0]+r[1]+r[2]; B=-2*r[2]; C=r[0]-r[1]+r[2]
print("n=20:  A + B e + C e^2 with A,B,C =",A,B,C)
