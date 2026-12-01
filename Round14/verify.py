# Round 14: independent check of ChatGPT's operator T, the three sample polynomials, det 384,
# using MY recurrences (alpha,beta,sigma,tau,rho from PositiveKernel.lean), not theirs.
import sympy as sp
from fractions import Fraction as Q
t=sp.symbols('t')
def seqs(n):
    al=[1];be=[-1]
    for k in range(n): al.append(1-(k+1)*al[k]); be.append(-(k+1)*be[k])
    sg=[1,0];ta=[0,1];rh=[Q(0),Q(0)]
    for k in range(n): sg.append(-sg[k]);ta.append(-ta[k]);rh.append(Q(4,k+1)-rh[k])
    return al,be,sg,ta,rh
al,be,sg,ta,rh=seqs(60)
def coords(P):
    c=[int(x) for x in reversed(sp.Poly(sp.expand(P),t).all_coeffs())]
    a=sum(c[k]*al[k] for k in range(len(c))); b=sum(c[k]*be[k] for k in range(len(c)))
    s=sum(c[k]*sg[k] for k in range(len(c))); u=sum(c[k]*ta[k] for k in range(len(c)))
    r=sum(c[k]*rh[k] for k in range(len(c)))
    return a,b,s,u,r
def T(Qp): return sp.expand((1+t**2)*((t+1)*sp.diff(Qp,t,2)+(t+5)*sp.diff(Qp,t)+Qp))
Qf=sp.Function('Q')(t)
TQ=(1+t**2)*((t+1)*Qf.diff(t,2)+(t+5)*Qf.diff(t)+Qf)
A=(t+1)*(1+t**2)*Qf.diff(t)+(t**2-2*t+3)*Qf
B=(t+1)*Qf.diff(t)+(t+4)*Qf
print("T = A'+A      :", sp.simplify(sp.expand(TQ-(A.diff(t)+A)))==0)
print("T = (1+t^2)B' :", sp.simplify(sp.expand(TQ-(1+t**2)*B.diff(t)))==0)
a=(t+1)*(1+t**2); b=-(t-1)*(t**2-3); c=-2*(t**2+2*t-1)
adj=sp.expand((a*Qf).diff(t,2)-(b*Qf).diff(t)+c*Qf)
print("T = adjoint(L):", sp.simplify(adj-sp.expand(TQ))==0)
for g,name in ((sp.exp(t),'e^t'),(4/(1+t**2),'4/(1+t^2)')):
    print(f"L({name}) = 0 :", sp.simplify(a*g.diff(t,2)+b*g.diff(t)+c*g)==0)
print("d/dt[e^t(1+t^2)/4] =", sp.factor(sp.diff(sp.exp(t)*(1+t**2)/4,t)))
w=t*(1-t)
# trivial certificates: all five coordinates vanish for T(w^k R), k>=2 (random integer R)
import random
random.seed(1); bad=0; n=0
for k in (2,3,4):
    for _ in range(40):
        R=sum(random.randint(-9,9)*t**i for i in range(random.randint(0,7)))
        cs=coords(T(w**k*R)); n+=1
        if any(x!=0 for x in cs): bad+=1
print(f"T(w^k R) has (alpha,beta,sigma,tau,rho)=0 : {n-bad}/{n}")
r0,r1=sp.symbols('r0 r1'); R=r0+(r1-r0)*t
h=sp.cancel(T(w**3*R)/w); print("T(w^3R)/w at 0,1 :", sp.expand(h.subs(t,0)), sp.expand(h.subs(t,1)))
h=sp.cancel(T(w**4*R)/w); print("T(w^4R)/w at 0,1 :", sp.expand(h.subs(t,0)), sp.expand(h.subs(t,1)))
Ps=[-3*t**4-3*t**3+9*t**2-3*t, -3*t**5+3*t**4+25*t**3-53*t**2+28*t, -15*t**6+15*t**5-770*t**3+1555*t**2-785*t]
rows=[]
for P in Ps:
    a_,b_,s_,u_,r_=coords(P)
    ok=(u_==0 and a_==s_ and r_.denominator==1 and P.subs(t,0)==0 and P.subs(t,1)==0)
    rows.append([s_,b_,int(r_)]); print("in Gamma_0:",ok," (q,m,n) =",(s_,b_,int(r_)))
print("det =", sp.Matrix(rows).det())
