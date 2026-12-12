import sympy as s
t=s.symbols('t');q,m,n=s.symbols('q m n');u=s.Function('u')(t)
w=t*(1-t); L=lambda U:(5*t-1)*U+(t*t-1)*s.diff(U,t)
G=lambda U:(1+t*t)**2*(t-1)*L(U)
M=lambda U:(1+t)**3*(t-1)**2*U
A=lambda U:s.expand(G(U)+s.diff(G(U),t))
assert s.simplify(s.diff(M(u),t)-(1+t)**2/(1+t*t)**2*G(u))==0
assert s.simplify(A(u).subs(t,0)-(-5*u.subs(t,0)+s.diff(u,t).subs(t,0)+s.diff(u,t,2).subs(t,0)))==0
assert s.simplify(A(u).subs(t,1)-16*u.subs(t,1))==0
p=A(t**3*(1-t)*u)
assert s.simplify(p.subs(t,0))==s.simplify(p.subs(t,1))==0
assert s.simplify(s.diff(p,t).subs(t,0)-6*u.subs(t,0))==0
assert s.simplify(-s.diff(p,t).subs(t,1)-48*u.subs(t,1))==0
u0=q+m-n/4;u1=-2*q-2*m+n/4
assert s.expand(-q-u0-u1-m)==0
assert s.expand(-8*u0-4*u1-n)==0
b=q*t*(1-t)**2/2
assert s.simplify(s.diff(q*t*t-4*q*t+4*q*s.atan(t),t)-4*b/(1+t*t))==0
print('M derivative factorization: OK')
print('free family endpoint values and slope corrections (6,48): OK')
print('arithmetic coordinates: OK')
print('two-kernel rational antiderivative: OK')
